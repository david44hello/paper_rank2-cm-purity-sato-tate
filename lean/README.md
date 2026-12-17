# Rank2CMPurity (Lean 4)

Lean `v4.35.0` (`module` mode) formalization of the unconditional algebraic, number-theoretic, commutative-algebraic, and combinatorial core engines together with the conditional paper-level assemblies for *Purity, potential automorphy and Sato–Tate in rank two over CM fields from projective Frobenius traces*.

All 8 unconditional core engines (`lem_2_1_projective_trace_and_cm_intersection`, `lem_2_2_signed_digit_rigidity_and_dual_jumps`, `sec_2_4_and_5_weight_zero_shifts_and_laurent_recovery`, `sec_3_2_parity_polarization_and_g_n_homomorphism`, `lem_6_2_complete_intersection_domain_and_interpolation`, `sec_6_3_6_4_parahoric_index_bruhat_and_string_count`, `sec_7_1_deligne_langlands_power_limit_purity`, `sec_8_brauer_positivity_and_adjoint_reality_descent`) and 2 constructive consistency witnesses are proved from Lean's three standard axioms alone; the 4 top-level assemblies for Propositions 4.1, 5.1, 6.1, 6.3 and Theorems A, B, C are proved conditional on explicit typed interfaces (`Defs/Core.lean`) encapsulating cited automorphy-lifting, base-change, local-global compatibility, and remaining unformalized paper-level steps, with zero custom axioms.

See `WHAT_TO_READ.md` for the full scope guide, cited external sources, and verification record, and `CLAIM_MAP.tsv` for the declaration-to-paper table.

## How to Verify

Install Lean `v4.35.0` (via `elan`) and Mathlib `v4.35.0` cache, then run from `lean/`:

```sh
lake build Rank2CMPurity && lake env lean PrintAxioms.lean
```

A clean run completes with exit code `0`, zero warnings, zero `sorry`, and prints only subsets of `[propext, Classical.choice, Quot.sound]` for all 14 declarations.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
