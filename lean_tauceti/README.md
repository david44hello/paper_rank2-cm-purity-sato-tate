# Rank2CMPurityTauCeti (Lean 4 + TauCeti Deepening Companion)

Local `TauCeti` (`v4.35.0+patch1`, rev `040e460d`) deepening companion to `Rank2CMPurity` for *Purity, potential automorphy and Sato–Tate in rank two over CM fields from projective Frobenius traces*.

## Discharged Non-Mathlib Ingredients (`20` Declarations, `PROVED` from Lean's 3 Standard Axioms Alone)

1. **`ChebotarevCMPrimeSupply.lean` (`10` theorems, Lemma 2.1(i)–(iii) field & prime-selection steps):** Actual Mathlib `NumberField` and `IsCMField` formalization of the field and prime-selection steps of Lemma 2.1(i)–(iii) (with density-one inputs supplied), constructing a Galois lift `σ ∈ Gal(Ω/ℚ)` fixing `K` and acting as complex conjugation on `D`, applying `TauCeti`'s Chebotarev density theorem to obtain a strictly positive Dirichlet density (and density-one filtered infinite supply) of unramified rational primes outside any finite exclusion set simultaneously inducing complex conjugation on `D` and a degree-one prime on possibly nonnormal `K`, and proving the residue-field Frobenius power equation `reduction_fixed` for locally integral elements of `K`.
2. **`CoefficientField.lean` (`3` theorems, full coefficients-only Lemma 2.1(i)–(ii)):** Generalizes `trace_field_totally_real` to `trace_field_of_polynomials` using only the Frobenius polynomial coefficients `t_v, b_v` in a single coefficient field (with complex roots chosen separately at each place and embedding), together with `cm_intersection_embedding` (embedding-independence of `K ∩ D`) and `cm_intersection_iff_lift` (exact equivalence between total reality of `K ∩ D` and existence of the Galois conjugation lift).
3. **`ResidualTransfer.lean` (`3` theorems, Section 2.1(iii) → Section 2.2):** For a finite Galois residual representation `ρ : Gal(L/F) →* GL₂(k)`, uses Chebotarev density on the finite residual quotient to transfer `𝔽_p`-valued projective Frobenius traces from good Frobenius classes to every element of `Gal(L/F)` (in particular inertia) and derives the exact Section 2.2 Frobenius equation `(x₀ + 2 + x₀⁻¹)^p = x₀ + 2 + x₀⁻¹`.
4. **`BrauerInductionAndHaar.lean` (`2` theorems, Sections 7.3–7.4 & 8.1):** Discharges integral Brauer induction (`[SeR, §10.5, Theorems 19–20]`) into elementary subgroups, proves nilpotency and solvability of every elementary subgroup together with monomiality of its irreducible characters, and proves compact-group Haar fiber vanishing (`∫ χ_ρ d(haarProb G) = 0 ↔ invariants ρ = ⊥`) and unitary `L²` intertwiner pairing.
5. **`FrobeniusReciprocityAndCircleHaar.lean` (`2` theorems, Sections 7.3–7.4 & 8.1):** Proves the exact Section 8.1 Brauer Frobenius-reciprocity identity `∑ n_i 1_{η_i = 1} = 1` from `1_G = ∑ n_i Ind_{U_i}^G η_i`, together with the Section 7.3–7.4 circle Haar Fourier moments (`⟪χ_0, χ_l⟫ = δ_{0,l}`) and finite-group uniform counting Haar distribution.

## Scope Boundary

This companion discharges the number-field Chebotarev density, finite residual transfer, integral Brauer induction, Frobenius reciprocity, and compact/circle/finite Haar measure ingredients listed above. Deep arithmetic-geometry and automorphic inputs (Fontaine–Laffaille/BLGGT/BCGNT automorphy lifting, cyclic base change, Varma local-global compatibility, Jacquet–Shalika bounds, and Wiener–Ikehara) remain outside current Lean libraries and are carried explicitly as typed interfaces in the pure-Mathlib baseline `Rank2CMPurity`.

## How to Verify

From `lean_tauceti/` with Lean `v4.35.0`, Mathlib `v4.35.0`, and `TauCeti` (`040e460d`) staged in `.lake/packages`:

```sh
lake build Rank2CMPurityTauCeti && lake env lean PrintAxioms.lean
```

A clean run exits `0` with zero warnings, zero `sorry`, and prints only subsets of `[propext, Classical.choice, Quot.sound]` for all 20 declarations.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
