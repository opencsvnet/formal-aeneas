import Aeneas
import OpencsvKernel
import Spec3

open Aeneas Aeneas.Std Result

-- Index-validity side conditions are arithmetic; discharge them with grind.
local macro_rules
| `(tactic| get_elem_tactic) => `(tactic| grind)

set_option maxRecDepth 65536

/-!
# T4 — translated `supply` ≡ the §4.9 audit equation

The supply audit (paper §4.9: `Σ mints − Σ redeems` per asset, with mints
deduplicated by `mint_commit`). Boundary hypothesis: the opaque
`I128.Insts.CoreConvertFromU64.from` conversion (u64 → i128), pinned by
`hfrom`. The i128→u64 cast back is proved from the aeneas library
(`IScalar.hcast_val_eq`), so it is NOT a hypothesis.
-/

namespace opencsv_kernel

/-- Membership spec (the `∈` notation conflicts with the `⦃ ⦄` postcondition
grammar, so posts use this named form instead). -/
def specMem (x : Array Std.U8 24#usize) (l : List (Array Std.U8 24#usize)) : Prop := x ∈ l

instance (x : Array Std.U8 24#usize) (l : List (Array Std.U8 24#usize)) :
    Decidable (specMem x l) :=
  inferInstanceAs (Decidable (x ∈ l))

/-- **Spec of `seen_contains`**: membership in the seen list (mirrors the
linear dedupe scan in `audit::supply`). -/
theorem seen_contains_loop_spec (seen : Slice (Array Std.U8 24#usize))
    (commit : Array Std.U8 24#usize) (i : Std.Usize)
    (hi : i.val ≤ seen.length) :
    audit.seen_contains_loop seen commit i ⦃ res =>
      res = decide (specMem commit (seen.val.drop i.val)) ⦄ := by
  unfold audit.seen_contains_loop loop audit.seen_contains_loop.body
  dsimp only []
  by_cases h : i < Slice.len seen
  · rw [if_pos h]
    have hlt : i.val < seen.length := by grind
    have hidx : Slice.index_usize seen i = ok seen.val[i.val] := by
      have hspec := Slice.index_usize_spec seen i (by grind)
      cases hres : Slice.index_usize seen i with
      | ok x => simp_all [Aeneas.Std.WP.spec_ok]
      | fail e => simp_all
      | div => simp_all
    rw [hidx]
    simp
    have heq : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 seen.val[i.val] commit
        = ok (decide (seen.val[i.val] = commit)) :=
      array_eq_decide_spec seen.val[i.val] commit
    rw [heq]
    simp
    by_cases hb : seen.val[i.val] = commit
    · rw [if_pos (by simp_all)]
      show (ok true) ⦃ res => res = decide (specMem commit (seen.val.drop i.val)) ⦄
      rw [Aeneas.Std.WP.spec_ok]
      have hdrop : seen.val.drop i.val = seen.val[i.val] :: seen.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt]
      rw [hdrop]
      show true = decide (specMem commit (seen.val[i.val] :: seen.val.drop (i.val + 1)))
      symm
      rw [decide_eq_true_eq]
      exact List.mem_cons.mpr (Or.inl hb.symm)
    · rw [if_neg (by simp_all)]
      have hadd : ∃ z : Std.Usize, i + 1#usize = ok z ∧ z.val = i.val + 1 := by
        have hspec := Aeneas.Std.Usize.add_spec (x := i) (y := 1#usize) (by grind)
        cases hres : i + 1#usize with
        | ok z => simp_all [Aeneas.Std.WP.spec_ok]
        | fail e => simp_all
        | div => simp_all
      obtain ⟨z, hz, hzval⟩ := hadd
      rw [hz]
      simp
      have hdrop : seen.val.drop i.val = seen.val[i.val] :: seen.val.drop z.val := by
        rw [List.drop_eq_getElem_cons hlt, hzval]
      rw [hdrop]
      apply spec_transport (seen_contains_loop_spec seen commit z (by grind))
      intro res hres
      rw [hres]
      simp only [show specMem commit (seen.val.drop z.val) ↔
        specMem commit (seen.val[i.val] :: seen.val.drop z.val) from
        ⟨fun hm => List.mem_cons_of_mem _ hm,
         fun hm => by
           have hm' := List.mem_cons.mp hm
           cases hm' with
           | inl h' => exact (hb h'.symm).elim
           | inr h' => exact h'⟩]
  · rw [if_neg h]
    show (ok false) ⦃ res => res = decide (specMem commit (seen.val.drop i.val)) ⦄
    rw [Aeneas.Std.WP.spec_ok]
    have hnil : seen.val.drop i.val = [] := by
      rw [List.drop_eq_nil_iff]
      grind
    simp [specMem, hnil]
termination_by seen.length - i.val
decreasing_by scalar_decr_tac

/-- **Translated `seen_contains` = list membership.** -/
theorem seen_contains_spec (seen : Slice (Array Std.U8 24#usize))
    (commit : Array Std.U8 24#usize) :
    audit.seen_contains seen commit ⦃ res => res = decide (specMem commit seen.val) ⦄ := by
  unfold audit.seen_contains
  show audit.seen_contains_loop seen commit 0#usize ⦃ res => res = decide (specMem commit seen.val) ⦄
  have h := seen_contains_loop_spec seen commit 0#usize (by grind)
  have hz : (0#usize : Std.Usize).val = 0 := by grind
  rw [hz, List.drop_zero] at h
  exact h

/-- **One step of the supply fold** (mirrors the loop body's match arm for
arm, with snoc-accumulated seen list). -/
def specSupplyStep (asset_id : Array Std.U8 24#usize) (height : Std.U64)
    (acc : List (Array Std.U8 24#usize) × Int) (x : types.Location × record.Record) :
    List (Array Std.U8 24#usize) × Int :=
  let (seen, total) := acc
  if x.1.height.val ≤ height.val then
    match x.2 with
    | record.Record.Mint a v mc =>
      if decide (a = asset_id) ∧ ¬ (mc ∈ seen) then (seen ++ [mc], total + (v.val : Int))
      else (seen, total)
    | record.Record.Redeem a v _ =>
      if decide (a = asset_id) then (seen, total - (v.val : Int)) else (seen, total)
    | _ => (seen, total)
  else (seen, total)

/-- **The supply spec** (paper §4.9): fold of the steps over the anchor list
with an empty seen list and zero total. -/
def specSupply (asset_id : Array Std.U8 24#usize) (height : Std.U64)
    (anchors : List (types.Location × record.Record)) : Int :=
  (List.foldl (specSupplyStep asset_id height) ([], (0 : Int)) anchors).2

/-- **The supply-loop invariant** (state = seen-mints vector, running total,
loop index): the fold over the remaining anchors from the current state
equals the whole supply, the running total is bounded per step (so every
checked i128 add/sub is overflow-free), and the seen vector stays far below
the usize ceiling. -/
def supplyInv (asset_id : Array Std.U8 24#usize) (height : Std.U64)
    (anchors : Slice (types.Location × record.Record))
    (x : alloc.vec.Vec (Array Std.U8 24#usize) × Std.I128 × Std.Usize) : Prop :=
  match x with
  | (s, t, j) =>
    j.val ≤ anchors.length ∧
    (List.foldl (specSupplyStep asset_id height) (s.val, t.val)
      (anchors.val.drop j.val)).2 = specSupply asset_id height anchors.val ∧
    (-((j.val : Int) * 2^64) ≤ t.val ∧ t.val ≤ (j.val : Int) * 2^64) ∧
    s.val.length + (anchors.length - j.val) < Usize.max

/-- **The supply loop refines the fold spec** (via the library loop
induction principle `loop.spec_decr_nat`; the measure is the number of
anchors left). The boundary hypothesis `hfrom` pins the opaque u64 → i128
conversion; `hlen` is the formal content of "supply fits in an i128". -/
theorem supply_loop_spec (asset_id : Array Std.U8 24#usize) (height : Std.U64)
    (hfrom : ∀ v : Std.U64, I128.Insts.CoreConvertFromU64.from v ⦃ x => x.val = (v.val : Int) ⦄)
    (anchors : Slice (types.Location × record.Record))
    (seen : alloc.vec.Vec (Array Std.U8 24#usize)) (total : Std.I128) (i : Std.Usize)
    (hInv : supplyInv asset_id height anchors (seen, total, i))
    (hlen : ((anchors.length : Int) + 1) * 2^64 ≤ I128.max) :
    audit.supply_loop anchors asset_id height seen total i ⦃ res =>
      res.val = specSupply asset_id height anchors.val ⦄ := by
  unfold audit.supply_loop
  refine loop.spec_decr_nat
    (fun x : alloc.vec.Vec (Array Std.U8 24#usize) × Std.I128 × Std.Usize =>
      anchors.length - x.2.2.val)
    (supplyInv asset_id height anchors)
    (fun res => res.val = specSupply asset_id height anchors.val)
    (fun (s, t, j) => audit.supply_loop.body anchors asset_id height s t j)
    (seen, total, i) ?_ hInv
  · rintro ⟨s, t, j⟩ ⟨hj, hfold, hbj, hsln⟩
    dsimp only
    unfold audit.supply_loop.body
    simp
    by_cases h : j.val < anchors.length
    · rw [if_pos h]
      -- Index the slice.
      have hidx : Slice.index_usize anchors j = ok (anchors.val[j.val]) := by
        have hspec := Slice.index_usize_spec anchors j (by grind)
        cases hres : Slice.index_usize anchors j with
        | ok x => simp_all [Aeneas.Std.WP.spec_ok]
        | fail e => simp_all
        | div => simp_all
      rw [hidx]
      generalize hX : (anchors.val[j.val]) = x
      obtain ⟨location, record1⟩ := x
      simp
      -- The height guard, related to the spec's `.val` form.
      by_cases hh : location.height.val ≤ height.val
      · rw [if_pos hh]
        -- The match on the record, arm by arm.
        cases hrec : record1 with
        | Mint a v mc =>
          simp
          -- The asset-equality test decides `a = asset_id`.
          have heq : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a asset_id
              = ok (decide (a = asset_id)) := array_eq_decide_spec a asset_id
          rw [heq]
          simp
          by_cases hba : a = asset_id
          · rw [if_pos (by simp_all)]
            -- The dedupe membership test.
            have hsc : audit.seen_contains (alloc.vec.Vec.deref s) mc
                = ok (decide (specMem mc s.val)) := by
              have hspec := seen_contains_spec (alloc.vec.Vec.deref s) mc
              cases hcall : audit.seen_contains (alloc.vec.Vec.deref s) mc with
              | ok b1 =>
                rw [hcall] at hspec
                rw [Aeneas.Std.WP.spec_ok] at hspec
                subst hspec
                rfl
              | fail e => simp_all
              | div => simp_all
            rw [hsc]
            simp
            by_cases hmem : specMem mc s.val
            · rw [if_pos (by simp_all)]
              -- Mint already seen: state unchanged.
              simp
              have hadd : ∃ z : Std.Usize, j + 1#usize = ok z ∧ z.val = j.val + 1 := by
                have hspec := Aeneas.Std.Usize.add_spec (x := j) (y := 1#usize) (by grind)
                cases hres : j + 1#usize with
                | ok z => simp_all [Aeneas.Std.WP.spec_ok]
                | fail e => simp_all
                | div => simp_all
              obtain ⟨z, hz, hzval⟩ := hadd
              have hdrop : anchors.val.drop j.val
                  = (location, record.Record.Mint a v mc) :: anchors.val.drop z.val := by
                rw [List.drop_eq_getElem_cons h, hX, hrec, hzval]
              have hstep : specSupplyStep asset_id height (s.val, t.val)
                  (location, record.Record.Mint a v mc) = (s.val, t.val) := by
                simp only [specSupplyStep]
                rw [if_pos hh,
                  if_neg (show ¬ (decide (a = asset_id) ∧ ¬ (mc ∈ s.val)) from
                    fun hmem' => hmem'.2 hmem)]
              rw [hdrop, List.foldl_cons, hstep] at hfold
              rw [hz]
              simp
              refine ⟨⟨by omega, hfold, by omega, by omega⟩, by have hSlen : anchors.val.length = anchors.length := rfl; omega⟩
            · rw [if_neg (by simp_all)]
              -- A fresh mint: push to seen, add the value.
              have hpush : alloc.vec.Vec.push s mc ⦃ v1 => v1.val = s.val ++ [mc] ⦄ := by
                apply alloc.vec.Vec.push_spec
                grind
              have hadd : ∃ z : Std.Usize, j + 1#usize = ok z ∧ z.val = j.val + 1 := by
                have hspec := Aeneas.Std.Usize.add_spec (x := j) (y := 1#usize) (by grind)
                cases hres : j + 1#usize with
                | ok z => simp_all [Aeneas.Std.WP.spec_ok]
                | fail e => simp_all
                | div => simp_all
              obtain ⟨z, hz, hzval⟩ := hadd
              have hfromv : ∃ i2 : Std.I128, I128.Insts.CoreConvertFromU64.from v = ok i2 ∧
                  i2.val = (v.val : Int) := by
                have hf := hfrom v
                cases hcall : I128.Insts.CoreConvertFromU64.from v with
                | ok i2 =>
                  rw [hcall] at hf
                  rw [Aeneas.Std.WP.spec_ok] at hf
                  exact ⟨i2, rfl, hf⟩
                | fail e => simp_all
                | div => simp_all
              obtain ⟨i2, hfromeq, hfromval⟩ := hfromv
              have hI128max : I128.max = 2^127 - 1 := by
                simp [I128.max, IScalar.max, I128.numBits, UScalarTy.numBits]
              have hsum : ∃ t2 : Std.I128, t + i2 = ok t2 ∧ t2.val = t.val + i2.val := by
                have hspec := IScalar.add_spec (x := t) (y := i2) (by grind) (by grind)
                cases hcall : t + i2 with
                | ok t2 =>
                  rw [hcall] at hspec
                  rw [Aeneas.Std.WP.spec_ok] at hspec
                  exact ⟨t2, rfl, hspec⟩
                | fail e => simp_all
                | div => simp_all
              obtain ⟨t2, hsumeq, hsumval⟩ := hsum
              cases hpushres : alloc.vec.Vec.push s mc with
              | ok s2 =>
                rw [hpushres] at hpush
                rw [Aeneas.Std.WP.spec_ok] at hpush
                rw [hfromeq]
                simp
                rw [hsumeq]
                simp
                have hdrop : anchors.val.drop j.val
                    = (location, record.Record.Mint a v mc) :: anchors.val.drop z.val := by
                  rw [List.drop_eq_getElem_cons h, hX, hrec, hzval]
                have hstep : specSupplyStep asset_id height (s.val, t.val)
                    (location, record.Record.Mint a v mc)
                    = (s.val ++ [mc], t.val + (v.val : Int)) := by
                  simp only [specSupplyStep]
                  rw [if_pos hh, if_pos (by simp_all [specMem])]
                have htuple : (s2.val, t2.val) = (s.val ++ [mc], t.val + (v.val : Int)) := by
                  rw [hpush, hsumval, hfromval]
                rw [hdrop, List.foldl_cons, hstep, ← htuple] at hfold
                have hbz : -(z.val * 2^64) ≤ t2.val ∧ t2.val ≤ z.val * 2^64 := by
                  have hv : (v.val : Int) < 2^64 := by grind
                  rw [hzval, hsumval, hfromval]
                  constructor <;> omega
                have hslz : s2.val.length + (anchors.length - z.val) < Usize.max := by
                  have h2 : (s2.val).length = (s.val).length + 1 := by rw [hpush]; simp
                  rw [h2, hzval]
                  omega
                rw [hz]
                simp
                refine ⟨⟨by omega, hfold, by omega, by omega⟩, by have hSlen : anchors.val.length = anchors.length := rfl; omega⟩
              | fail e => simp_all
              | div => simp_all
          · rw [if_neg (by simp_all)]
            simp
            have hadd : ∃ z : Std.Usize, j + 1#usize = ok z ∧ z.val = j.val + 1 := by
              have hspec := Aeneas.Std.Usize.add_spec (x := j) (y := 1#usize) (by grind)
              cases hres : j + 1#usize with
              | ok z => simp_all [Aeneas.Std.WP.spec_ok]
              | fail e => simp_all
              | div => simp_all
            obtain ⟨z, hz, hzval⟩ := hadd
            have hdrop : anchors.val.drop j.val
                = (location, record.Record.Mint a v mc) :: anchors.val.drop z.val := by
              rw [List.drop_eq_getElem_cons h, hX, hrec, hzval]
            have hstep : specSupplyStep asset_id height (s.val, t.val)
                (location, record.Record.Mint a v mc) = (s.val, t.val) := by
              simp only [specSupplyStep]
              rw [if_pos hh, if_neg (by simp_all)]
            rw [hdrop, List.foldl_cons, hstep] at hfold
            rw [hz]
            simp
            refine ⟨⟨by omega, hfold, by omega, by omega⟩, by have hSlen : anchors.val.length = anchors.length := rfl; omega⟩
        | Xfer ps =>
          simp
          have hadd : ∃ z : Std.Usize, j + 1#usize = ok z ∧ z.val = j.val + 1 := by
            have hspec := Aeneas.Std.Usize.add_spec (x := j) (y := 1#usize) (by grind)
            cases hres : j + 1#usize with
            | ok z => simp_all [Aeneas.Std.WP.spec_ok]
            | fail e => simp_all
            | div => simp_all
          obtain ⟨z, hz, hzval⟩ := hadd
          have hdrop : anchors.val.drop j.val
              = (location, record.Record.Xfer ps) :: anchors.val.drop z.val := by
            rw [List.drop_eq_getElem_cons h, hX, hrec, hzval]
          have hstep : specSupplyStep asset_id height (s.val, t.val)
              (location, record.Record.Xfer ps) = (s.val, t.val) := by
            simp only [specSupplyStep]
            rw [if_pos hh]
          rw [hdrop, List.foldl_cons, hstep] at hfold
          rw [hz]
          simp
          refine ⟨⟨by omega, hfold, by omega, by omega⟩, by have hSlen : anchors.val.length = anchors.length := rfl; omega⟩
        | XferCompressed p =>
          simp
          have hadd : ∃ z : Std.Usize, j + 1#usize = ok z ∧ z.val = j.val + 1 := by
            have hspec := Aeneas.Std.Usize.add_spec (x := j) (y := 1#usize) (by grind)
            cases hres : j + 1#usize with
            | ok z => simp_all [Aeneas.Std.WP.spec_ok]
            | fail e => simp_all
            | div => simp_all
          obtain ⟨z, hz, hzval⟩ := hadd
          have hdrop : anchors.val.drop j.val
              = (location, record.Record.XferCompressed p) :: anchors.val.drop z.val := by
            rw [List.drop_eq_getElem_cons h, hX, hrec, hzval]
          have hstep : specSupplyStep asset_id height (s.val, t.val)
              (location, record.Record.XferCompressed p) = (s.val, t.val) := by
            simp only [specSupplyStep]
            rw [if_pos hh]
          rw [hdrop, List.foldl_cons, hstep] at hfold
          rw [hz]
          simp
          refine ⟨⟨by omega, hfold, by omega, by omega⟩, by have hSlen : anchors.val.length = anchors.length := rfl; omega⟩
        | BatchHeader c bc =>
          simp
          have hadd : ∃ z : Std.Usize, j + 1#usize = ok z ∧ z.val = j.val + 1 := by
            have hspec := Aeneas.Std.Usize.add_spec (x := j) (y := 1#usize) (by grind)
            cases hres : j + 1#usize with
            | ok z => simp_all [Aeneas.Std.WP.spec_ok]
            | fail e => simp_all
            | div => simp_all
          obtain ⟨z, hz, hzval⟩ := hadd
          have hdrop : anchors.val.drop j.val
              = (location, record.Record.BatchHeader c bc) :: anchors.val.drop z.val := by
            rw [List.drop_eq_getElem_cons h, hX, hrec, hzval]
          have hstep : specSupplyStep asset_id height (s.val, t.val)
              (location, record.Record.BatchHeader c bc) = (s.val, t.val) := by
            simp only [specSupplyStep]
            rw [if_pos hh]
          rw [hdrop, List.foldl_cons, hstep] at hfold
          rw [hz]
          simp
          refine ⟨⟨by omega, hfold, by omega, by omega⟩, by have hSlen : anchors.val.length = anchors.length := rfl; omega⟩
        | Redeem a v p =>
          simp
          -- The asset-equality test decides `a = asset_id`.
          have heq : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a asset_id
              = ok (decide (a = asset_id)) := array_eq_decide_spec a asset_id
          rw [heq]
          simp
          by_cases hba : a = asset_id
          · rw [if_pos (by simp_all)]
            -- A matching redeem: subtract the value.
            have hadd : ∃ z : Std.Usize, j + 1#usize = ok z ∧ z.val = j.val + 1 := by
              have hspec := Aeneas.Std.Usize.add_spec (x := j) (y := 1#usize) (by grind)
              cases hres : j + 1#usize with
              | ok z => simp_all [Aeneas.Std.WP.spec_ok]
              | fail e => simp_all
              | div => simp_all
            obtain ⟨z, hz, hzval⟩ := hadd
            have hfromv : ∃ i3 : Std.I128, I128.Insts.CoreConvertFromU64.from v = ok i3 ∧
                i3.val = (v.val : Int) := by
              have hf := hfrom v
              cases hcall : I128.Insts.CoreConvertFromU64.from v with
              | ok i3 =>
                rw [hcall] at hf
                rw [Aeneas.Std.WP.spec_ok] at hf
                exact ⟨i3, rfl, hf⟩
              | fail e => simp_all
              | div => simp_all
            obtain ⟨i3, hfromeq, hfromval⟩ := hfromv
            have hI128max : I128.max = 2^127 - 1 := by
              simp [I128.max, IScalar.max, I128.numBits, UScalarTy.numBits]
            have hI128min : I128.min = -(2^127) := by
              simp [I128.min, IScalar.min, I128.numBits, UScalarTy.numBits]
            have hsub : ∃ t2 : Std.I128, t - i3 = ok t2 ∧ t2.val = t.val - i3.val := by
              have hspec := IScalar.sub_spec (x := t) (y := i3) (by grind) (by grind)
              cases hcall : t - i3 with
              | ok t2 =>
                rw [hcall] at hspec
                rw [Aeneas.Std.WP.spec_ok] at hspec
                exact ⟨t2, rfl, hspec⟩
              | fail e => simp_all
              | div => simp_all
            obtain ⟨t2, hsubeq, hsubval⟩ := hsub
            rw [hfromeq]
            simp
            rw [hsubeq]
            simp
            have hdrop : anchors.val.drop j.val
                = (location, record.Record.Redeem a v p) :: anchors.val.drop z.val := by
              rw [List.drop_eq_getElem_cons h, hX, hrec, hzval]
            have hstep : specSupplyStep asset_id height (s.val, t.val)
                (location, record.Record.Redeem a v p)
                = (s.val, t.val - (v.val : Int)) := by
              simp only [specSupplyStep]
              rw [if_pos hh, if_pos (by simp_all)]
            have htuple : (s.val, t2.val) = (s.val, t.val - (v.val : Int)) := by
              rw [hsubval, hfromval]
            rw [hdrop, List.foldl_cons, hstep, ← htuple] at hfold
            have hbz : -(z.val * 2^64) ≤ t2.val ∧ t2.val ≤ z.val * 2^64 := by
              have hv : (v.val : Int) < 2^64 := by grind
              rw [hzval, hsubval, hfromval]
              constructor <;> omega
            rw [hz]
            simp
            refine ⟨⟨by omega, hfold, by omega, by omega⟩, by have hSlen : anchors.val.length = anchors.length := rfl; omega⟩
          · rw [if_neg (by simp_all)]
            simp
            have hadd : ∃ z : Std.Usize, j + 1#usize = ok z ∧ z.val = j.val + 1 := by
              have hspec := Aeneas.Std.Usize.add_spec (x := j) (y := 1#usize) (by grind)
              cases hres : j + 1#usize with
              | ok z => simp_all [Aeneas.Std.WP.spec_ok]
              | fail e => simp_all
              | div => simp_all
            obtain ⟨z, hz, hzval⟩ := hadd
            have hdrop : anchors.val.drop j.val
                = (location, record.Record.Redeem a v p) :: anchors.val.drop z.val := by
              rw [List.drop_eq_getElem_cons h, hX, hrec, hzval]
            have hstep : specSupplyStep asset_id height (s.val, t.val)
                (location, record.Record.Redeem a v p) = (s.val, t.val) := by
              simp only [specSupplyStep]
              rw [if_pos hh, if_neg (by simp_all)]
            rw [hdrop, List.foldl_cons, hstep] at hfold
            rw [hz]
            simp
            refine ⟨⟨by omega, hfold, by omega, by omega⟩, by have hSlen : anchors.val.length = anchors.length := rfl; omega⟩
      · rw [if_neg hh]
        -- Below the height guard the record is skipped: state unchanged.
        simp
        have hadd : ∃ z : Std.Usize, j + 1#usize = ok z ∧ z.val = j.val + 1 := by
          have hspec := Aeneas.Std.Usize.add_spec (x := j) (y := 1#usize) (by grind)
          cases hres : j + 1#usize with
          | ok z => simp_all [Aeneas.Std.WP.spec_ok]
          | fail e => simp_all
          | div => simp_all
        obtain ⟨z, hz, hzval⟩ := hadd
        have hdrop : anchors.val.drop j.val
            = (location, record1) :: anchors.val.drop z.val := by
          rw [List.drop_eq_getElem_cons h, hX, hzval]
        have hstep : specSupplyStep asset_id height (s.val, t.val) (location, record1)
            = (s.val, t.val) := by
          simp only [specSupplyStep]
          rw [if_neg hh]
        rw [hdrop, List.foldl_cons, hstep] at hfold
        rw [hz]
        simp
        refine ⟨⟨by omega, hfold, by omega, by omega⟩, by have hSlen : anchors.val.length = anchors.length := rfl; omega⟩
    · rw [if_neg h]
      -- Loop exit: no anchors left, the fold is the running total.
      rw [Aeneas.Std.WP.spec_ok]
      have hnil : anchors.val.drop j.val = [] := by
        rw [List.drop_eq_nil_iff]
        have hSlen : anchors.val.length = anchors.length := rfl
        omega
      rw [hnil, List.foldl_nil] at hfold
      exact hfold


/-- **T4 — translated `supply` refines the §4.9 audit equation.** The running
total computed by the loop equals `specSupply` (via `supply_loop_spec`); the
u64 cast back is proved from the aeneas library (`IScalar.hcast_val_eq`), so
the only boundary hypotheses are the opaque u64 → i128 conversions: `hfrom`
for mint/redeem values, `hmax` for the `U64.MAX` constant. -/
theorem supply_spec (asset_id : Array Std.U8 24#usize) (height : Std.U64)
    (hfrom : ∀ v : Std.U64, I128.Insts.CoreConvertFromU64.from v ⦃ x => x.val = (v.val : Int) ⦄)
    (hmax : ∃ m : Std.I128, I128.Insts.CoreConvertFromU64.from core.num.U64.MAX = ok m ∧
      m.val = (2^64 : Int) - 1)
    (anchors : Slice (types.Location × record.Record))
    (hmaxlen : anchors.length < Usize.max)
    (hlen : ((anchors.length : Int) + 1) * 2^64 ≤ I128.max) :
    audit.supply anchors asset_id height ⦃ res =>
      if 0 ≤ specSupply asset_id height anchors.val ∧
          specSupply asset_id height anchors.val ≤ (2^64 : Int) - 1
      then ∃ u : Std.U64, res = core.result.Result.Ok u ∧
        (u.val : Int) = specSupply asset_id height anchors.val
      else res = core.result.Result.Err audit.SupplyError.NegativeSupply ⦄ := by
  have h0 : (0#usize : Std.Usize).val = 0 := by grind
  have h0i : (0#i128 : Std.I128).val = 0 := by grind
  -- The loop started from the empty state satisfies the invariant.
  have hInv0 : supplyInv asset_id height anchors (alloc.vec.Vec.new _, 0#i128, 0#usize) := by
    refine ⟨by rw [h0]; omega, ?_, by rw [h0, h0i]; omega, ?_⟩
    · rw [h0, h0i, List.drop_zero]
      rfl
    · rw [h0]
      have h2 : (alloc.vec.Vec.new (Array Std.U8 24#usize)).val.length = 0 := rfl
      rw [h2]
      omega
  have hloop := supply_loop_spec asset_id height hfrom anchors _ _ _ hInv0 hlen
  unfold audit.supply
  cases hres : audit.supply_loop anchors asset_id height (alloc.vec.Vec.new _) 0#i128 0#usize with
  | ok total =>
    rw [hres] at hloop
    rw [Aeneas.Std.WP.spec_ok] at hloop
    simp
    by_cases hneg : total.val < 0
    · rw [if_pos hneg]
      simp
      intro h0s
      omega
    · rw [if_neg hneg]
      obtain ⟨m, hmaxeq, hmaxval⟩ := hmax
      rw [hmaxeq]
      simp
      by_cases hgt : m.val < total.val
      · rw [if_pos hgt]
        simp
        intro h0s
        omega
      · rw [if_neg hgt]
        show (ok (core.result.Result.Ok (IScalar.hcast .U64 total))) ⦃ res =>
          if 0 ≤ specSupply asset_id height anchors.val ∧
              specSupply asset_id height anchors.val ≤ (2^64 : Int) - 1
          then ∃ u : Std.U64, res = core.result.Result.Ok u ∧
            (u.val : Int) = specSupply asset_id height anchors.val
          else res = core.result.Result.Err audit.SupplyError.NegativeSupply ⦄
        rw [Aeneas.Std.WP.spec_ok]
        rw [if_pos ⟨by omega, by omega⟩]
        refine ⟨IScalar.hcast .U64 total, rfl, ?_⟩
        rw [IScalar.hcast_val_eq]
        have hnb : UScalarTy.U64.numBits = 64 := rfl
        rw [hnb]
        have hb1 : 0 ≤ total.val := by omega
        have hb2 : total.val < (2^64 : Int) := by omega
        rw [Int.emod_eq_of_lt hb1 hb2, Int.toNat_of_nonneg hb1]
        exact hloop
  | fail e => simp_all
  | div => simp_all

/-! ### The §4.9 audit equation: supply = Σ unique mints − Σ redeems -/

/-- One mint-fold step (the mint arm of `specSupplyStep` alone). -/
def specMintStep (asset_id : Array Std.U8 24#usize) (height : Std.U64)
    (acc : List (Array Std.U8 24#usize) × Int) (x : types.Location × record.Record) :
    List (Array Std.U8 24#usize) × Int :=
  let (seen, total) := acc
  if x.1.height.val ≤ height.val then
    match x.2 with
    | record.Record.Mint a v mc =>
      if decide (a = asset_id) ∧ ¬ (mc ∈ seen) then (seen ++ [mc], total + (v.val : Int))
      else (seen, total)
    | _ => (seen, total)
  else (seen, total)

/-- One redeem-fold step (the redeem arm of `specSupplyStep` alone). -/
def specRedeemStep (asset_id : Array Std.U8 24#usize) (height : Std.U64)
    (total : Int) (x : types.Location × record.Record) : Int :=
  if x.1.height.val ≤ height.val then
    match x.2 with
    | record.Record.Redeem a v _ =>
      if decide (a = asset_id) then total + (v.val : Int) else total
    | _ => total
  else total

/-- **The §4.9 mint sum**: values of mints for the asset at or below the
height, deduplicated by `mint_commit`. -/
def specMintSum (asset_id : Array Std.U8 24#usize) (height : Std.U64)
    (anchors : List (types.Location × record.Record)) : Int :=
  (List.foldl (specMintStep asset_id height) ([], (0 : Int)) anchors).2

/-- **The §4.9 redeem sum**: values of redeems for the asset at or below the
height. -/
def specRedeemSum (asset_id : Array Std.U8 24#usize) (height : Std.U64)
    (anchors : List (types.Location × record.Record)) : Int :=
  List.foldl (specRedeemStep asset_id height) 0 anchors

/-- The mint step only shifts the running total. -/
theorem mint_step_add (asset_id : Array Std.U8 24#usize) (height : Std.U64)
    (seen : List (Array Std.U8 24#usize)) (m : Int) (x : types.Location × record.Record) :
    specMintStep asset_id height (seen, m) x
      = ((specMintStep asset_id height (seen, 0) x).1,
         m + (specMintStep asset_id height (seen, 0) x).2) := by
  simp only [specMintStep]
  cases hx : x.2 with
  | Mint a v mc =>
    simp only [hx]
    by_cases hh : x.1.height.val ≤ height.val
    · rw [if_pos hh, if_pos hh]
      by_cases hf : decide (a = asset_id) ∧ ¬ (mc ∈ seen)
      · rw [if_pos hf, if_pos hf]
        simp
      · rw [if_neg hf, if_neg hf]
        simp
    · rw [if_neg hh, if_neg hh]
      simp
  | Xfer ps => simp
  | XferCompressed p => simp
  | BatchHeader c bc => simp
  | Redeem a v p => simp

/-- The mint fold only shifts the starting total. -/
theorem mint_fold_shift (asset_id : Array Std.U8 24#usize) (height : Std.U64)
    (seen : List (Array Std.U8 24#usize)) (m : Int) (l : List (types.Location × record.Record)) :
    (List.foldl (specMintStep asset_id height) (seen, m) l).2
      = m + (List.foldl (specMintStep asset_id height) (seen, 0) l).2 := by
  induction l generalizing seen m with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, mint_step_add]
    generalize hmstep : specMintStep asset_id height (seen, 0) x = y
    obtain ⟨sy, my⟩ := y
    rw [ih sy (m + my), ih sy my]
    omega

/-- The redeem step only shifts the running total. -/
theorem redeem_step_add (asset_id : Array Std.U8 24#usize) (height : Std.U64)
    (r : Int) (x : types.Location × record.Record) :
    specRedeemStep asset_id height r x = r + specRedeemStep asset_id height 0 x := by
  simp only [specRedeemStep]
  cases hx : x.2 with
  | Redeem a v p =>
    simp only [hx]
    by_cases hh : x.1.height.val ≤ height.val
    · rw [if_pos hh, if_pos hh]
      by_cases ha : a = asset_id
      · rw [if_pos (by simp_all), if_pos (by simp_all)]
        simp
      · rw [if_neg (by simp_all), if_neg (by simp_all)]
        simp
    · rw [if_neg hh, if_neg hh]
      simp
  | Mint a v mc => simp
  | Xfer ps => simp
  | XferCompressed p => simp
  | BatchHeader c bc => simp

/-- The redeem fold only shifts the starting total. -/
theorem redeem_fold_shift (asset_id : Array Std.U8 24#usize) (height : Std.U64)
    (r : Int) (l : List (types.Location × record.Record)) :
    List.foldl (specRedeemStep asset_id height) r l
      = r + List.foldl (specRedeemStep asset_id height) 0 l := by
  induction l generalizing r with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, redeem_step_add,
      ih (r + specRedeemStep asset_id height 0 x), ih (specRedeemStep asset_id height 0 x)]
    omega

/-- The supply step decomposes into its mint and redeem parts. -/
theorem supply_step_decomp (asset_id : Array Std.U8 24#usize) (height : Std.U64)
    (seen : List (Array Std.U8 24#usize)) (t : Int) (x : types.Location × record.Record)
    (sy : List (Array Std.U8 24#usize)) (my : Int)
    (hy : specMintStep asset_id height (seen, 0) x = (sy, my)) :
    specSupplyStep asset_id height (seen, t) x
      = (sy, t + (my - specRedeemStep asset_id height 0 x)) := by
  cases hx : x.2 with
  | Mint a v mc =>
    simp only [specSupplyStep, specMintStep, specRedeemStep, hx] at hy ⊢
    by_cases hh : x.1.height.val ≤ height.val
    · rw [if_pos hh] at hy ⊢
      by_cases hf : decide (a = asset_id) ∧ ¬ (mc ∈ seen)
      · rw [if_pos hf] at hy ⊢
        rw [Prod.mk.injEq] at hy ⊢
        obtain ⟨hs, hm⟩ := hy
        exact ⟨hs, by omega⟩
      · rw [if_neg hf] at hy ⊢
        rw [Prod.mk.injEq] at hy ⊢
        obtain ⟨hs, hm⟩ := hy
        exact ⟨hs, by omega⟩
    · rw [if_neg hh] at hy ⊢
      rw [Prod.mk.injEq] at hy ⊢
      obtain ⟨hs, hm⟩ := hy
      exact ⟨hs, by omega⟩
  | Redeem a v p =>
    simp only [specSupplyStep, specMintStep, specRedeemStep, hx] at hy ⊢
    by_cases hh : x.1.height.val ≤ height.val
    · rw [if_pos hh] at hy
      rw [if_pos hh, if_pos hh]
      by_cases ha : decide (a = asset_id)
      · rw [if_pos ha, if_pos ha]
        rw [Prod.mk.injEq] at hy ⊢
        obtain ⟨hs, hm⟩ := hy
        exact ⟨hs, by omega⟩
      · rw [if_neg ha, if_neg ha]
        rw [Prod.mk.injEq] at hy ⊢
        obtain ⟨hs, hm⟩ := hy
        exact ⟨hs, by omega⟩
    · rw [if_neg hh] at hy
      rw [if_neg hh, if_neg hh]
      rw [Prod.mk.injEq] at hy ⊢
      obtain ⟨hs, hm⟩ := hy
      exact ⟨hs, by omega⟩
  | Xfer ps =>
    simp only [specSupplyStep, specMintStep, specRedeemStep, hx] at hy ⊢
    by_cases hh : x.1.height.val ≤ height.val
    · rw [if_pos hh] at hy ⊢
      rw [Prod.mk.injEq] at hy ⊢
      obtain ⟨hs, hm⟩ := hy
      exact ⟨hs, by omega⟩
    · rw [if_neg hh] at hy ⊢
      rw [Prod.mk.injEq] at hy ⊢
      obtain ⟨hs, hm⟩ := hy
      exact ⟨hs, by omega⟩
  | XferCompressed p =>
    simp only [specSupplyStep, specMintStep, specRedeemStep, hx] at hy ⊢
    by_cases hh : x.1.height.val ≤ height.val
    · rw [if_pos hh] at hy ⊢
      rw [Prod.mk.injEq] at hy ⊢
      obtain ⟨hs, hm⟩ := hy
      exact ⟨hs, by omega⟩
    · rw [if_neg hh] at hy ⊢
      rw [Prod.mk.injEq] at hy ⊢
      obtain ⟨hs, hm⟩ := hy
      exact ⟨hs, by omega⟩
  | BatchHeader c bc =>
    simp only [specSupplyStep, specMintStep, specRedeemStep, hx] at hy ⊢
    by_cases hh : x.1.height.val ≤ height.val
    · rw [if_pos hh] at hy ⊢
      rw [Prod.mk.injEq] at hy ⊢
      obtain ⟨hs, hm⟩ := hy
      exact ⟨hs, by omega⟩
    · rw [if_neg hh] at hy ⊢
      rw [Prod.mk.injEq] at hy ⊢
      obtain ⟨hs, hm⟩ := hy
      exact ⟨hs, by omega⟩

/-- The supply fold splits into the mint sum and the redeem sum. -/
theorem supply_fold_split (asset_id : Array Std.U8 24#usize) (height : Std.U64)
    (seen : List (Array Std.U8 24#usize)) (t : Int)
    (l : List (types.Location × record.Record)) :
    (List.foldl (specSupplyStep asset_id height) (seen, t) l).2
      = t + ((List.foldl (specMintStep asset_id height) (seen, 0) l).2
          - List.foldl (specRedeemStep asset_id height) 0 l) := by
  induction l generalizing seen t with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons]
    generalize hm : specMintStep asset_id height (seen, 0) x = y
    obtain ⟨sy, my⟩ := y
    rw [supply_step_decomp asset_id height seen t x sy my hm,
      ih sy (t + (my - specRedeemStep asset_id height 0 x)),
      mint_fold_shift asset_id height sy my xs,
      redeem_fold_shift asset_id height (specRedeemStep asset_id height 0 x) xs]
    omega

/-- **T4 corollary — the §4.9 audit equation**: the supply equals the
deduplicated mint sum minus the redeem sum. -/
theorem audit_equation (asset_id : Array Std.U8 24#usize) (height : Std.U64)
    (anchors : List (types.Location × record.Record)) :
    specSupply asset_id height anchors
      = specMintSum asset_id height anchors - specRedeemSum asset_id height anchors := by
  have h := supply_fold_split asset_id height [] 0 anchors
  simp only [specSupply, specMintSum, specRedeemSum]
  rw [h]
  omega

-- Axiom audit: printed at build time, checked against `axiom-audit.txt`
-- by `scripts/axiom-audit.sh`.
#print axioms supply_loop_spec
#print axioms supply_spec
#print axioms supply_fold_split
#print axioms audit_equation

end opencsv_kernel
