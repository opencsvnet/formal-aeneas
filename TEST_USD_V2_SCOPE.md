# Test USD v2 formal scope receipt

Date: 2026-08-11

Test USD v2 is an application deployment reset on Bitcoin Signet. It does not
alter the four pure functions translated into this repository. Consequently:

- `OpencsvKernel.lean` is unchanged and is not regenerated merely to create a
  cosmetic receipt;
- the refinement and axiom-audit baselines remain unchanged;
- canonical BabyBear digest uniqueness belongs to the model-level
  `opencsv-formal/OpenCsv/Encoding.lean` theorem surface;
- Rust/serde parsing, random-opening generation, account generation 2,
  checkpoint 4, and `testnet_reset_required` are implementation/source-gate
  obligations, not consequences of the kernel theorems;
- Signal fresh-wallet behavior and Secure Backup namespacing remain iOS
  integration tests, not formal claims.

This separation is intentional. The public formal billboard may link both
ledgers, but it must never add their declaration counts together as if every
theorem covered every layer.
