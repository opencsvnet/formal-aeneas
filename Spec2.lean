import Aeneas
import OpencsvKernel
import Spec1

open Aeneas Aeneas.Std Result

-- Index-validity side conditions are arithmetic; discharge them with grind.
local macro_rules
| `(tactic| get_elem_tactic) => `(tactic| grind)

/-!
# T3 — translated `first_occurrence` ≡ model `IsFirstOccurrence`

Spec layer and the loop refinement for the scan (paper §4.7 rule 1).
Mirrors `IsFirstOccurrence` in `formal/OpenCsv/Theorems.lean`.
-/

namespace opencsv_kernel

/-- **Pure occurrence spec** (mirrors `AnchorEntry.wellFormed` in
`Interfaces.lean` at the record level): some payload slot equals the bound
payload. -/
def specOccurrence (bound : Array Std.U8 24#usize) (r : record.Record) : Prop :=
  match r with
  | record.Record.Mint _ _ _ => False
  | record.Record.Xfer ps => ps.val[0]? = some bound ∨ ps.val[1]? = some bound
  | record.Record.XferCompressed p => p = bound
  | record.Record.BatchHeader _ _ => False
  | record.Record.Redeem _ _ p => p = bound

/-- `Array` is a def over `Subtype`, so instance resolution does not find
`DecidableEq` by itself; provide it (and the Option layer). -/
instance {α : Type} {n : Std.Usize} [DecidableEq α] : DecidableEq (Array α n) :=
  fun a b => decidable_of_iff (a.val = b.val) Subtype.ext_iff.symm

instance {α : Type} {n : Std.Usize} [DecidableEq α] : DecidableEq (Option (Array α n)) :=
  inferInstanceAs (DecidableEq (Option { l : List α // l.length = n.val }))

instance (bound : Array Std.U8 24#usize) (r : record.Record) :
    Decidable (specOccurrence bound r) := by
  cases r <;> simp only [specOccurrence] <;> infer_instance

/-- Occurrence test at one entry under hash `H` (mirrors the model's
per-entry occurrence: the record binds `raw` under the entry's ctx). -/
def entryOccurrence (H : BindHashFn) (raw : Array Std.U8 32#usize) (e : types.Entry) : Bool :=
  decide (specOccurrence (specTruncate24 (H raw e.ctx)) e.«record»)

/-- **Translated `binding` = model binding** (T1, reused from Refinement.lean
style): if the opaque `hash_bind` behaves as `H`, the translated `binding`
is exactly `truncate24 ∘ H`. -/
theorem binding_eq_spec (H : BindHashFn)
    (hH : ∀ raw ctx, hash.hash_bind raw ctx = ok (H raw ctx))
    (raw ctx : Array Std.U8 32#usize) :
    binding.binding raw ctx = binding.truncate24 (H raw ctx) := by
  rw [binding.binding, hH]
  show Aeneas.Std.bind (ok (H raw ctx)) (fun d => binding.truncate24 d)
    = binding.truncate24 (H raw ctx)
  rw [Aeneas.Std.bind_ok]

/-- Spec-judgment glue: a program satisfying the singleton post is exactly
`ok` of the value. -/
theorem spec_eq_of_spec {α : Type} {P : Result α} {v : α} (h : P ⦃ x => x = v ⦄) : P = ok v := by
  cases P with
  | ok x => simp_all [Aeneas.Std.WP.spec_ok]
  | fail e => simp_all
  | div => simp_all

/-- `List.allM` over the zip of equal-length lists with pointwise
`decide (x = y)` decides list equality. -/
theorem allM_zip_decide_eq : ∀ {l1 l2 : List Std.U8} (_ : l1.length = l2.length),
    List.allM (fun x => ok (decide (x.1 = x.2))) (List.zip l1 l2) =
      ok (decide (l1 = l2))
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: l1, y :: l2, h => by
      replace h : l1.length = l2.length := by simp_all
      simp only [List.zip_cons_cons, List.allM]
      by_cases hxy : x = y
      · subst hxy
        rw [allM_zip_decide_eq h]
        simp
      · simp_all
        rfl

/-- The translated array equality test decides array equality. -/
theorem array_eq_decide_spec {N : Std.Usize} (a b : Array Std.U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b
      = ok (decide (a = b)) := by
  unfold core.array.equality.PartialEqArray.eq
  have hab : a.val.length = b.val.length := by
    have ha := a.property
    have hb := b.property
    simp_all
  simp only [hab, ite_true]
  have hfn : (fun (x : Std.U8 × Std.U8) => do
        let b ← liftFun2 core.cmp.impls.PartialEqU8.ne x.1 x.2
        ok (decide ¬b = true))
      = fun (x, y) => ok (decide (x = y)) := by
    funext x
    cases x with
    | mk x1 x2 => by_cases h : x1 = x2 <;> simp_all
  rw [hfn, allM_zip_decide_eq hab]
  exact congrArg ok (by
    by_cases h : a.val = b.val
    · have hab : a = b := Subtype.ext h
      simp_all
    · have hab : ¬ a = b := fun hab => h (congrArg Subtype.val hab)
      simp_all)

/-- **Translated `well_formed` = pure occurrence spec** (T2). -/
theorem well_formed_pure_spec (H : BindHashFn)
    (hH : ∀ raw ctx, hash.hash_bind raw ctx = ok (H raw ctx))
    (r : record.Record) (ctx raw : Array Std.U8 32#usize) :
    record.Record.well_formed r ctx raw
      = ok (decide (specOccurrence (specTruncate24 (H raw ctx)) r)) := by
  rw [record.Record.well_formed, binding_eq_spec H hH raw ctx]
  have ht := spec_eq_of_spec (truncate24_spec (H raw ctx))
  rw [ht]
  generalize specTruncate24 (H raw ctx) = spec
  cases r with
  | Mint a v c => rfl
  | BatchHeader count bc => rfl
  | XferCompressed p =>
    show core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 p spec
      = ok (decide (p = spec))
    exact array_eq_decide_spec p spec
  | Redeem a v p =>
    show core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 p spec
      = ok (decide (p = spec))
    exact array_eq_decide_spec p spec
  | Xfer ps =>
    have hp := ps.property
    show (do
        let a ← ps.index_usize 0#usize
        let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a spec
        if b = true then ok true
        else (do
          let a1 ← ps.index_usize 1#usize
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a1 spec)) =
      ok (decide (ps.val[0]? = some spec ∨ ps.val[1]? = some spec))
    have hidx0 : Array.index_usize ps 0#usize = ok ps.val[0] := by
      have hspec := Array.index_usize_spec ps 0#usize (by grind)
      cases hres : Array.index_usize ps 0#usize with
      | ok x => simp_all [Aeneas.Std.WP.spec_ok]
      | fail e => simp_all
      | div => simp_all
    rw [hidx0]
    show (do
        let e ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 ps.val[0] spec
        if e then ok true
        else (do
          let a1 ← Array.index_usize ps 1#usize
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a1 spec)) =
      ok (decide (ps.val[0]? = some spec ∨ ps.val[1]? = some spec))
    rw [array_eq_decide_spec]
    show (if decide (ps.val[0] = spec) = true then ok true
      else (do
        let a1 ← ps.index_usize 1#usize
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a1 spec)) =
      ok (decide (ps.val[0]? = some spec ∨ ps.val[1]? = some spec))
    have hidx1 : Array.index_usize ps 1#usize = ok ps.val[1] := by
      have hspec := Array.index_usize_spec ps 1#usize (by grind)
      cases hres : Array.index_usize ps 1#usize with
      | ok x => simp_all [Aeneas.Std.WP.spec_ok]
      | fail e => simp_all
      | div => simp_all
    by_cases h0 : ps.val[0] = spec
    · rw [if_pos (by simp_all)]
      simp_all [List.getElem?_eq_getElem]
    · rw [if_neg (by simp_all)]
      show (do
          let a1 ← Array.index_usize ps 1#usize
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a1 spec) =
        ok (decide (ps.val[0]? = some spec ∨ ps.val[1]? = some spec))
      rw [hidx1]
      show core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 ps.val[1] spec =
        ok (decide (ps.val[0]? = some spec ∨ ps.val[1]? = some spec))
      rw [array_eq_decide_spec]
      by_cases h1 : ps.val[1] = spec
      · simp_all [List.getElem?_eq_getElem]
      · simp_all [List.getElem?_eq_getElem]

end opencsv_kernel
