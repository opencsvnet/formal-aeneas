import Aeneas
import OpencsvKernel

open Aeneas Aeneas.Std Result

/-!
# Refinement theorems: aeneas-translated `opencsv-kernel` vs the OpenCSV model

`OpencsvKernel.lean` is the aeneas translation of `crates/opencsv-kernel`
(the pure decision logic of `opencsv-core`). The model side is the main
formalization at `formal/OpenCsv` (dependency-free, Lean 4.15); since that
project cannot be imported here (toolchain/dependency mismatch — see the
spike report), the relevant model definitions are **restated** at the
boundary, with an explicit mapping documented per theorem.

The cryptographic boundary is identical on both sides: the model's
`bindHash` axiom (`formal/OpenCsv/Interfaces.lean`) and the aeneas-opaque
`hash.hash_bind`/`hash.hash_batch` are both uninterpreted hash functions.
All theorems are conditional on the opaque hash behaving as a concrete
`H` — exactly the model's instantiation discipline.
-/

namespace opencsv_kernel

/-- A concrete hash standing for `H("bind" ∥ raw ∥ ctx)` — the model's
`bindHash`, before truncation to the 24-byte on-chain payload. -/
abbrev BindHashFn := Array Std.U8 32#usize → Array Std.U8 32#usize → Array Std.U8 32#usize

/-- A concrete hash standing for `H("batch" ∥ P_1 ∥ … ∥ P_n ∥ ctx)` — the
model's `batchCommit`, before truncation. -/
abbrev BatchHashFn := List (Array Std.U8 24#usize) → Array Std.U8 32#usize → Array Std.U8 32#usize

/-! ## T1 — `binding` ≡ model binding -/

/-- **Translated `binding` = model binding** (model: `bindHash` in
`Interfaces.lean`, truncated to the anchor payload — `Digest::to_anchor`).
If the opaque `hash_bind` behaves as `H`, the translated `binding` is
exactly `truncate24 ∘ H`. -/
theorem binding_eq_spec (H : BindHashFn)
    (hH : ∀ raw ctx, hash.hash_bind raw ctx = ok (H raw ctx))
    (raw ctx : Array Std.U8 32#usize) :
    binding.binding raw ctx = binding.truncate24 (H raw ctx) := by
  rw [binding.binding, hH]
  show Aeneas.Std.bind (ok (H raw ctx)) (fun d => binding.truncate24 d)
    = binding.truncate24 (H raw ctx)
  rw [Aeneas.Std.bind_ok]

/-! ## T2 — `well_formed` ≡ model occurrence test -/

/-- **The model's occurrence test**, restated over the translated record
shape: `AnchorEntry.wellFormed` of `Interfaces.lean` is
`e.P = bindHash raw_nf e.ctx` for a single entry; a record's payload slots
are the model-level analogue (mirroring `payload_slots` in `anchor.rs` and
`anchor.rs::AnchorRecord::well_formed`). MINT and BatchHeader records carry
no nullifier payload slots. -/
def modelWellFormed (r : record.Record) (bound : Array Std.U8 24#usize) : Result Bool :=
  match r with
  | record.Record.Mint _ _ _ => ok false
  | record.Record.Xfer ps => do
      let a ← Array.index_usize ps 0#usize
      let e ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a bound
      if e then ok true
      else do
        let a1 ← Array.index_usize ps 1#usize
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a1 bound
  | record.Record.XferCompressed p =>
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 p bound
  | record.Record.BatchHeader _ _ => ok false
  | record.Record.Redeem _ _ p =>
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 p bound

/-- **Translated `well_formed` = model occurrence test** (compositionally,
given the binding correspondence T1): the Rust `well_formed` is a faithful
implementation of the model's occurrence test. -/
theorem well_formed_spec (H : BindHashFn)
    (hH : ∀ raw ctx, hash.hash_bind raw ctx = ok (H raw ctx))
    (r : record.Record) (ctx raw : Array Std.U8 32#usize) :
    record.Record.well_formed r ctx raw
      = (do
          let t ← binding.truncate24 (H raw ctx)
          modelWellFormed r t) := by
  rw [record.Record.well_formed, binding_eq_spec H hH raw ctx]
  cases r <;> rfl

-- Axiom audit: printed at build time, checked against `axiom-audit.txt`
-- by `scripts/axiom-audit.sh`.
#print axioms binding_eq_spec
#print axioms well_formed_spec

end opencsv_kernel
