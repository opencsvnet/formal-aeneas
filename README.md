# opencsv — Aeneas refinement proofs

Mechanized refinement proofs connecting the Rust `opencsv-kernel` crate
(`rs/crates/opencsv-kernel`) to the paper model (`paper/opencsv.md`), using
[charon](https://github.com/AeneasVerif/charon) +
[Aeneas](https://github.com/AeneasVerif/aeneas): the kernel's pure decision
logic is translated to Lean (`OpencsvKernel.lean`, generated — do not edit)
and proved to refine pure specifications, complementing the model-level
proofs in `../formal`.

## Test USD v2 scope

The 2026-08-11 Test USD v2 reset does not change `opencsv-kernel`'s pure
binding, occurrence, first-occurrence, or supply functions, so no generated
Aeneas theorem is rewritten or claimed as new. The reset changes application
deployment state and strict digest serialization outside this kernel:
generation-2 accounts, new derivation domains, checkpoint version 4, and
canonical eight-limb BabyBear decoding.

Byte-representation uniqueness is proved in
`opencsv-formal/OpenCsv/Encoding.lean`, whose CI pins the exact Rust modulus,
strict decoder, canonical randomness generation, and deployment constants.
This repository continues to prove the separate Rust-kernel-to-pure-spec
refinement layer. Keeping those ledgers distinct prevents an unchanged kernel
proof from being misreported as a proof of serde, wallet migration, or Signal
backup behavior.

Toolchain: Lean `v4.31.0` (`lean-toolchain`), Lake. The Aeneas Lean library is
fetched from `AeneasVerif/aeneas` at pinned revision
`daa85d7e89400fa978be83fedbc7e475a83f0889`; a clean checkout needs no local
spike path.

```
lake build                  # build all modules
bash scripts/axiom-audit.sh # verify the axiom audit matches the baseline
python3 scripts/gen-axiom-table.py # render the public audit fragment
```

CI also rejects any `sorry` or `admit` in tracked Lean sources and restores
the mathlib cache before building. A successful run uploads the audit baseline,
public HTML fragment, manifest, and Lean toolchain as a 90-day receipt.

## The four refinement theorems

| Paper | Theorem | File | Statement |
|---|---|---|---|
| §3.2 (binding) | `binding_eq_spec` | `Refinement.lean` | If the opaque `hash_bind` behaves as `H`, the translated `binding` is exactly `truncate24 ∘ H`. |
| §3.4 (well-formed) | `well_formed_spec` | `Refinement.lean` | The translated `well_formed` decides the model occurrence test (`specOccurrence` against the truncated binding). |
| §4.7 (first occurrence) | `first_occurrence_spec` (+ `first_occurrence_iff_isFirstOccurrence`, `first_occurrence_none_no_occurrence`) | `Spec3.lean` | The translated `first_occurrence` finds exactly the model's `IsFirstOccurrence` index (double-spend / copy-grief detection). |
| §4.9 (supply audit) | `supply_spec`, `audit_equation` | `Spec4.lean` | The translated `supply` computes `specSupply`, which equals the §4.9 audit equation: Σ unique mints − Σ redeems (`specMintSum − specRedeemSum`). |

Supporting structure:

- `OpencsvKernel.lean` — charon/Aeneas output for the whole kernel
  (`--preset=aeneas --opaque opencsv_kernel::hash --exclude opencsv_kernel::interop`).
- `Refinement.lean` — shared T1 binding theorem and T2 well-formedness theorem.
- `Spec1.lean` — `truncate24` spec (warm-up loop pattern), WP glue
  (`spec_transport`).
- `Spec2.lean` — pure spec infrastructure: `specOccurrence`,
  `array_eq_decide_spec`, `well_formed_pure_spec`.
- `Spec3.lean` — T3: `first_occurrence` ≡ `IsFirstOccurrence`.
- `Spec4.lean` — T4: `supply` ≡ the §4.9 audit equation. `supply_loop_spec`
  is proved with the library loop induction principle
  `Aeneas.Std.loop.spec_decr_nat` (invariant `supplyInv`).

## Trust boundary (what the axioms are)

The axiom audit (`axiom-audit.txt`, enforced by
`scripts/axiom-audit.sh` in CI) pins the exact assumption set:

- `opencsv_kernel.hash.hash_bind`, `opencsv_kernel.hash.hash_batch` —
  **opaque hash boundary**: the Poseidon binding/batch hashes are axioms in
  the translated development (hashing is excluded from verification; the
  kernel tests pin byte-identity with `opencsv-core`). Every headline
  theorem is parameterized by a hash function `H` plus a hypothesis that
  the axiom behaves as `H`, so no property of any concrete hash is assumed.
- `Aeneas.Std.I128.Insts.CoreConvertFromU64.from` — the u64 → i128
  conversion, opaque in the translation; the theorems take its behavior as
  an explicit hypothesis (`hfrom`, `hmax`).
- `propext`, `Classical.choice`, `Quot.sound` — standard Lean axioms.

Any change to this set fails CI unless a human regenerates the baseline
(`scripts/axiom-audit.sh --write`) in the same commit.

## Regenerating the translated module

```
cd rs
charon --preset=aeneas --opaque opencsv_kernel::hash \
  --exclude opencsv_kernel::interop -p opencsv-kernel
aeneas -backend lean opencsv_kernel.llbc
```

(One kernel idiom is Aeneas-driven: the supply loop matches on `*record`
by value, because by-reference matches inside loops are not supported.)
