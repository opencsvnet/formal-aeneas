import Aeneas
import OpencsvKernel
import Spec2

open Aeneas Aeneas.Std Result

-- Index-validity side conditions are arithmetic; discharge them with grind.
local macro_rules
| `(tactic| get_elem_tactic) => `(tactic| grind)

set_option maxRecDepth 8192

/-!
# T3 — translated `first_occurrence` ≡ model `IsFirstOccurrence`

The scan (paper §4.7 rule 1: first occurrence wins), refined against the
model's `IsFirstOccurrence` (`formal/OpenCsv/Theorems.lean`, restated here).
-/

namespace opencsv_kernel

/-- **Spec of the first-occurrence scan** (pure): the absolute index of the
first entry that is an occurrence of `raw`, or `none`. -/
def specFirstOccList (H : BindHashFn) (raw : Array Std.U8 32#usize) :
    List types.Entry → Nat → Option Nat
  | [], _ => none
  | e :: rest, i =>
    if entryOccurrence H raw e then some i
    else specFirstOccList H raw rest (i + 1)

/-- **The translated loop refines the spec** (recursive theorem over the
loop measure, same pattern as `truncate24_loop_spec`). -/
theorem first_occurrence_loop_spec (H : BindHashFn)
    (hH : ∀ raw ctx, hash.hash_bind raw ctx = ok (H raw ctx))
    (entries : Slice types.Entry) (raw : Array Std.U8 32#usize) (i : Std.Usize)
    (hi : i.val ≤ entries.length) :
    scan.first_occurrence_loop entries raw i ⦃ res =>
      res.map UScalar.val = specFirstOccList H raw (entries.val.drop i.val) i.val ⦄ := by
  -- Unfold one iteration of the loop (partial_fixpoint equation).
  unfold scan.first_occurrence_loop loop scan.first_occurrence_loop.body
  dsimp only []
  by_cases h : i < Slice.len entries
  · rw [if_pos h]
    have hlt : i.val < entries.length := by grind
    -- Index the slice.
    have hidx : Slice.index_usize entries i = ok entries.val[i.val] := by
      have hspec := Slice.index_usize_spec entries i (by grind)
      cases hres : Slice.index_usize entries i with
      | ok x => simp_all [Aeneas.Std.WP.spec_ok]
      | fail e => simp_all
      | div => simp_all
    rw [hidx]
    simp
    -- The occurrence test, via T2.
    have hwf : record.Record.well_formed entries.val[i.val].«record» entries.val[i.val].ctx raw
        = ok (entryOccurrence H raw entries.val[i.val]) := by
      rw [well_formed_pure_spec H hH]
      rfl
    rw [hwf]
    simp
    by_cases hb : entryOccurrence H raw entries.val[i.val] = true
    · rw [if_pos hb]
      show (ok (some i)) ⦃ res => res.map UScalar.val
        = specFirstOccList H raw (entries.val.drop i.val) i.val ⦄
      rw [Aeneas.Std.WP.spec_ok]
      have hdrop : entries.val.drop i.val = entries.val[i.val] :: entries.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt]
      rw [hdrop]
      simp only [specFirstOccList]
      rw [if_pos hb]
      rfl
    · rw [if_neg hb]
      have hadd : ∃ z : Std.Usize, i + 1#usize = ok z ∧ z.val = i.val + 1 := by
        have hspec := Aeneas.Std.Usize.add_spec (x := i) (y := 1#usize) (by grind)
        cases hres : i + 1#usize with
        | ok z => simp_all [Aeneas.Std.WP.spec_ok]
        | fail e => simp_all
        | div => simp_all
      obtain ⟨z, hz, hzval⟩ := hadd
      rw [hz]
      simp
      have hdrop : entries.val.drop i.val = entries.val[i.val] :: entries.val.drop z.val := by
        rw [List.drop_eq_getElem_cons hlt, hzval]
      rw [hdrop]
      simp only [specFirstOccList]
      rw [if_neg hb, ← hzval]
      -- the recursive call (definitionally equal to the goal)
      exact first_occurrence_loop_spec H hH entries raw z (by grind)
  · rw [if_neg h]
    show (ok none) ⦃ res => res.map UScalar.val
      = specFirstOccList H raw (entries.val.drop i.val) i.val ⦄
    rw [Aeneas.Std.WP.spec_ok]
    have hnil : entries.val.drop i.val = [] := by
      rw [List.drop_eq_nil_iff]
      grind
    simp [specFirstOccList, hnil]
termination_by entries.length - i.val
decreasing_by scalar_decr_tac

/-- **T3, top level**: the translated scan refines the spec from position 0. -/
theorem first_occurrence_spec (H : BindHashFn)
    (hH : ∀ raw ctx, hash.hash_bind raw ctx = ok (H raw ctx))
    (entries : Slice types.Entry) (raw : Array Std.U8 32#usize) :
    scan.first_occurrence entries raw ⦃ res =>
      res.map UScalar.val = specFirstOccList H raw entries.val 0 ⦄ := by
  unfold scan.first_occurrence
  show scan.first_occurrence_loop entries raw 0#usize ⦃ res =>
    res.map UScalar.val = specFirstOccList H raw entries.val 0 ⦄
  have h := first_occurrence_loop_spec H hH entries raw 0#usize (by grind)
  have hz : (0#usize : Std.Usize).val = 0 := by grind
  rw [hz, List.drop_zero] at h
  exact h

/-- **The model's first-occurrence rule** (mirrors `IsFirstOccurrence` in
`formal/OpenCsv/Theorems.lean`): occurrence at position `p` and none
earlier. -/
def IsFirstOccurrence (H : BindHashFn) (raw : Array Std.U8 32#usize)
    (entries : List types.Entry) (p : Nat) : Prop :=
  (∃ e, entries[p]? = some e ∧ entryOccurrence H raw e = true) ∧
  ∀ (q : Nat), q < p → ∀ (e : types.Entry), entries[q]? = some e → entryOccurrence H raw e = false

/-- The scan result is at or past the start index. -/
theorem specFirstOccList_ge (H : BindHashFn) (raw : Array Std.U8 32#usize) :
    ∀ (entries : List types.Entry) (i p : Nat),
      specFirstOccList H raw entries i = some p → i ≤ p
  | [], _, _, h => by simp [specFirstOccList] at h
  | e :: rest, i, p, h => by
      simp only [specFirstOccList] at h
      by_cases hb : entryOccurrence H raw e = true
      · rw [if_pos hb] at h
        injection h with h'
        subst h'
        omega
      · rw [if_neg hb] at h
        have := specFirstOccList_ge H raw rest (i + 1) p h
        omega

/-- **The bridge**: the pure spec computes exactly the model's first
occurrence (offset form for the induction). -/
theorem specFirstOccList_bridge (H : BindHashFn) (raw : Array Std.U8 32#usize) :
    ∀ (entries : List types.Entry) (i p : Nat),
      specFirstOccList H raw entries i = some (i + p) ↔
        (∃ e, entries[p]? = some e ∧ entryOccurrence H raw e = true) ∧
        ∀ q, q < p → ∀ e, entries[q]? = some e → entryOccurrence H raw e = false
  | [], i, p => by simp [specFirstOccList]
  | e :: rest, i, p => by
      simp only [specFirstOccList]
      by_cases hb : entryOccurrence H raw e = true
      · rw [if_pos hb]
        constructor
        · intro heq
          have hp : p = 0 := by
            injection heq with heq'
            omega
          subst hp
          exact ⟨⟨e, rfl, hb⟩, fun q hq => by omega⟩
        · intro h
          by_cases hp : p = 0
          · subst hp
            rfl
          · have hq := h.2 0 (by omega) e rfl
            simp_all
      · rw [if_neg hb]
        by_cases hp : p = 0
        · subst hp
          constructor
          · intro heq
            have := specFirstOccList_ge H raw rest (i + 1) i heq
            omega
          · intro hcontra
            obtain ⟨⟨e', hp0, _⟩, _⟩ := hcontra
            injection hp0 with hp0'
            subst hp0'
            simp_all
        · have hp1 : i + p = (i + 1) + (p - 1) := by omega
          have hp2 : p = (p - 1) + 1 := by omega
          rw [hp1, specFirstOccList_bridge H raw rest (i + 1) (p - 1)]
          constructor
          · intro h'
            obtain ⟨⟨e', hp, hocc⟩, hq⟩ := h'
            refine ⟨⟨e', ?_, hocc⟩, ?_⟩
            · rw [hp2, List.getElem?_cons_succ]
              exact hp
            · intro q hq'
              intro e2 he2
              by_cases hq0 : q = 0
              · subst hq0
                simp only [List.getElem?_cons_zero, Option.some.injEq] at he2
                subst he2
                exact (Bool.not_eq_true _).mp hb
              · have hq2 : q = (q - 1) + 1 := by omega
                rw [hq2, List.getElem?_cons_succ] at he2
                exact hq (q - 1) (by omega) e2 he2
          · intro h'
            obtain ⟨⟨e', hp, hocc⟩, hq⟩ := h'
            refine ⟨⟨e', ?_, hocc⟩, ?_⟩
            · rw [hp2, List.getElem?_cons_succ] at hp
              exact hp
            · intro q hq'
              intro e2 he2
              have he2' : (e :: rest)[q + 1]? = some e2 := by
                rw [List.getElem?_cons_succ]
                exact he2
              exact hq (q + 1) (by omega) e2 he2'

/-- No scan result means no occurrence anywhere (local-index form for the
induction). -/
theorem specFirstOccList_none (H : BindHashFn) (raw : Array Std.U8 32#usize) :
    ∀ (entries : List types.Entry) (i : Nat),
      specFirstOccList H raw entries i = none →
        ∀ (q : Nat) (e : types.Entry), entries[q]? = some e → entryOccurrence H raw e = false
  | [], _, _, _, _, h => by simp at h
  | e :: rest, i, hnone, q, e', hmem => by
      simp only [specFirstOccList] at hnone
      by_cases hb : entryOccurrence H raw e = true
      · rw [if_pos hb] at hnone
        simp at hnone
      · rw [if_neg hb] at hnone
        cases q with
        | zero =>
          injection hmem with hmem'
          subst hmem'
          simp_all
        | succ q' =>
          rw [List.getElem?_cons_succ] at hmem
          exact specFirstOccList_none H raw rest (i + 1) hnone q' e' hmem

/-- **T3 — the translated `first_occurrence` returns the model's first
occurrence** (paper §4.7 rule 1; mirrors `IsFirstOccurrence` in
`formal/OpenCsv/Theorems.lean`). -/
theorem first_occurrence_iff_isFirstOccurrence (H : BindHashFn)
    (hH : ∀ raw ctx, hash.hash_bind raw ctx = ok (H raw ctx))
    (entries : Slice types.Entry) (raw : Array Std.U8 32#usize) (p : Nat) :
    scan.first_occurrence entries raw ⦃ res => res.map UScalar.val = some p ⦄ →
      IsFirstOccurrence H raw entries.val p := by
  intro h
  have htop := first_occurrence_spec H hH entries raw
  cases hprog : scan.first_occurrence entries raw with
  | ok res =>
    rw [hprog, Aeneas.Std.WP.spec_ok] at htop
    rw [hprog, Aeneas.Std.WP.spec_ok] at h
    have hspec : specFirstOccList H raw entries.val 0 = some p := by
      rw [← htop, h]
    exact (specFirstOccList_bridge H raw entries.val 0 p).mp (by
      rw [Nat.zero_add]
      exact hspec)
  | fail e => simp_all
  | div => simp_all

/-- **T3, none case**: a `none` scan result means no occurrence of `raw`
exists in the entry list. -/
theorem first_occurrence_none_no_occurrence (H : BindHashFn)
    (hH : ∀ raw ctx, hash.hash_bind raw ctx = ok (H raw ctx))
    (entries : Slice types.Entry) (raw : Array Std.U8 32#usize) :
    scan.first_occurrence entries raw ⦃ res => res.map UScalar.val = none ⦄ →
      ∀ (q : Nat) (e : types.Entry), entries.val[q]? = some e → entryOccurrence H raw e = false := by
  intro h
  have htop := first_occurrence_spec H hH entries raw
  cases hprog : scan.first_occurrence entries raw with
  | ok res =>
    rw [hprog, Aeneas.Std.WP.spec_ok] at htop
    rw [hprog, Aeneas.Std.WP.spec_ok] at h
    have hspec : specFirstOccList H raw entries.val 0 = none := by
      rw [← htop, h]
    exact specFirstOccList_none H raw entries.val 0 hspec
  | fail e => simp_all
  | div => simp_all

-- Axiom audit: printed at build time, checked against `axiom-audit.txt`
-- by `scripts/axiom-audit.sh`.
#print axioms first_occurrence_spec
#print axioms specFirstOccList_bridge
#print axioms specFirstOccList_none
#print axioms first_occurrence_iff_isFirstOccurrence
#print axioms first_occurrence_none_no_occurrence

end opencsv_kernel
