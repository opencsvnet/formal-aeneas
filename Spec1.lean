import Aeneas
import OpencsvKernel

open Aeneas Aeneas.Std Result

-- Index-validity side conditions are arithmetic; discharge them with grind
-- (same pattern as the aeneas tutorial solutions).
local macro_rules
| `(tactic| get_elem_tactic) => `(tactic| grind)

namespace opencsv_kernel

/-- Concrete hash standing for `H("bind" ∥ raw ∥ ctx)`. -/
abbrev BindHashFn := Array Std.U8 32#usize → Array Std.U8 32#usize → Array Std.U8 32#usize

/-- **Pure spec of `truncate24`**: the first 24 bytes of the digest. -/
def specTruncate24 (d : Array Std.U8 32#usize) : Array Std.U8 24#usize :=
  ⟨d.val.take 24, by have := d.property; simp_all⟩

theorem truncate24_loop_spec (d : Array Std.U8 32#usize) (out : Array Std.U8 24#usize)
    (i : Std.Usize)
    (hi : i.val ≤ 24)
    (hout : out.val = d.val.take i.val ++ List.replicate (24 - i.val) 0#u8) :
    binding.truncate24_loop d out i ⦃ out' => out'.val = d.val.take 24 ⦄ := by
  have hd : d.val.length = 32 := d.property
  have ho : out.val.length = 24 := out.property
  -- Unfold one iteration of the loop (partial_fixpoint equation) and
  -- normalize the generated closure.
  unfold binding.truncate24_loop loop binding.truncate24_loop.body
  simp
  by_cases h : i.val < 24
  · rw [if_pos h]
    -- i.val < 24: rewrite the three calls to their values, then recurse.
    have hidx : Array.index_usize d i = ok d.val[i.val] := by
      have hspec := Array.index_usize_spec d i (by grind)
      cases hres : Array.index_usize d i with
      | ok x => simp_all [Aeneas.Std.WP.spec_ok]
      | fail e => simp_all
      | div => simp_all
    rw [hidx]
    simp
    have hupd : Array.update out i d.val[i.val] = ok (out.set i d.val[i.val]) := by
      have hspec := Array.update_spec out i d.val[i.val] (by grind)
      cases hres : Array.update out i d.val[i.val] with
      | ok x => simp_all [Aeneas.Std.WP.spec_ok]
      | fail e => simp_all
      | div => simp_all
    rw [hupd]
    simp
    have hadd : ∃ z : Std.Usize, i + 1#usize = ok z ∧ z.val = i.val + 1 := by
      have hspec := Aeneas.Std.Usize.add_spec (x := i) (y := 1#usize) (by grind)
      cases hres : i + 1#usize with
      | ok z => simp_all [Aeneas.Std.WP.spec_ok]
      | fail e => simp_all
      | div => simp_all
    obtain ⟨z, hz, hzval⟩ := hadd
    rw [hz]
    simp
    -- the recursive call (definitionally equal to the goal)
    exact truncate24_loop_spec d (out.set i d.val[i.val]) z (by grind) (by
      have hset : (out.set i d.val[i.val]).val = out.val.set i.val d.val[i.val] := by
        simp [Array.set]
      rw [hset, hout]
      have htk : d.val.take (z.val) = d.val.take i.val ++ [d.val[i.val]] := by
        rw [hzval, List.take_add_one, List.getElem?_eq_getElem (by grind)]
        simp
      rw [htk]
      have hlen : (d.val.take i.val).length = i.val := by grind
      rw [hzval, List.set_append_right _ _ (by rw [hlen]), hlen]
      have hrep : 24 - i.val = (24 - i.val - 1) + 1 := by omega
      rw [hrep, List.replicate_succ]
      have hself : i.val - i.val = 0 := Nat.sub_self _
      rw [hself, List.set_cons_zero]
      have hfin : 24 - i.val - 1 = 24 - (i.val + 1) := by omega
      rw [hfin]
      simp only [← hzval, htk, List.append_assoc, List.singleton_append])
  · rw [if_neg h]
    simp
    -- i.val ≥ 24 (hence = 24): the loop is done.
    have heq : i.val = 24 := by grind
    show (ok out) ⦃ out' => out'.val = d.val.take 24 ⦄
    rw [Aeneas.Std.WP.spec_ok]
    rw [heq] at hout
    simp_all
termination_by 24 - i.val
decreasing_by scalar_decr_tac

/-- Spec monotonicity glue: transport a postcondition. -/
theorem spec_transport {α : Type} {x : Result α} {p q : α → Prop}
    (h : x ⦃ p ⦄) (hpq : ∀ v, p v → q v) : x ⦃ q ⦄ := by
  cases x with
  | ok v => simp_all [Aeneas.Std.WP.spec_ok]
  | fail e => simp_all
  | div => simp_all

/-- The translated `truncate24` implements the pure spec. Warm-up loop
lemma (the same `loop.spec_decr_nat` pattern used for the headline
theorems). -/
theorem truncate24_spec (d : Array Std.U8 32#usize) :
    binding.truncate24 d ⦃ out => out = specTruncate24 d ⦄ := by
  unfold binding.truncate24
  -- the pure let-binding of the zero-initialized array is transparent
  show binding.truncate24_loop d (Array.repeat 24#usize 0#u8) 0#usize ⦃ out => out = specTruncate24 d ⦄
  apply spec_transport
    (truncate24_loop_spec d (Array.repeat 24#usize 0#u8) 0#usize (by decide) (by
      simp [Array.repeat_val]))
  intro out' hval
  show out' = specTruncate24 d
  unfold specTruncate24
  exact Subtype.ext hval

end opencsv_kernel
