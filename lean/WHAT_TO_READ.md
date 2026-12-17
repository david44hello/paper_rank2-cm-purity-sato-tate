# What to Read — `Rank2CMPurity`

Guide to the Lean `v4.35.0` (`module` mode, Mathlib `v4.35.0`) formalization accompanying *Purity, potential automorphy and Sato–Tate in rank two over CM fields from projective Frobenius traces*.

## 1. Honest Scope Boundary

This formalization is structured in three layers, with **zero custom axioms** and **zero `sorry`** across the library (`lean/Rank2CMPurity/`):

1. **8 Unconditional Pure-Mathlib Core Engines (`PROVED`, Lean's three standard axioms alone):**
   - `lem_2_1_projective_trace_and_cm_intersection` (Section 1 & Lemma 2.1(i)–(ii)): projective Frobenius trace invariance under twisting, ratio identity `2 + α/β + β/α`, unit-circle reality and `[0, 4]` bound, single-place converse dichotomy `Im(x + 2 + x⁻¹) = 0 ↔ ‖x‖ = 1 ∨ Im(x) = 0`, Galois CM intersection criterion (a single real embedding forces `K ∩ D` to be totally fixed by central conjugation independently of the embedding), and the imaginary quadratic criterion `F₀ ⊈ K`.
   - `lem_2_2_signed_digit_rigidity_and_dual_jumps` (Sections 2.2–2.3 & Lemma 2.2): arbitrary-length signed-digit Frobenius rigidity (`(x₀ + 2 + x₀⁻¹)^p = x₀ + 2 + x₀⁻¹` forces a single sign `ε = ±1` with `d(prevIdx f j) = ε d(j)` across the full cycle, equal opposite gaps `|d(j₁)| = |d(j₂)|`, and nontriviality `x₀ ≠ 1`), opposite-sum parity and dual-jump matching, and `Sym^a` monomial-vector digit uniqueness (`B < p - 1`) with fixed-permutation jump matching.
   - `sec_2_4_and_5_weight_zero_shifts_and_laurent_recovery` (Sections 2.4 & 5, Proposition 5.1 core): consecutive weight-zero shift bijection partitioning `{0, ..., 2d(a+1)-1}` into lower and upper halves, extremal-sum uniqueness on distinct integers, and Laurent-polynomial cancellation in `AddMonoidAlgebra ℕ ℤ` uniquely recovering the extracted infinity-label multisets with multiplicities.
   - `sec_3_2_parity_polarization_and_g_n_homomorphism` (Sections 3.2 & 3.4): parity-corrected alternating polarization sign `(-1)^a (-1)^{b_a} = -1`, explicit `G_N` matrix homomorphism verification (symmetry of `C₀ J⁻¹`, involution square, conjugation identity `μ g⁻ᵀ = J g J⁻¹`), and twelfth-power nontriviality for primitive roots modulo primes `p > 13`.
   - `lem_6_2_complete_intersection_domain_and_interpolation` (Section 6.1 & Lemma 6.2 algebraic core): exact preservation of the tame Frobenius-monodromy relation under linear interpolation `Φ₀ + z(Φ - Φ₀)`, integral-domain property and unique pair-free normal form for `O[t_i, u_i] / (t_i u_i - ϖ^{m_i})`, and vanishing of both the scalar and elementary-divisor diagonal lattice-change specializations on the defining ideal.
   - `sec_6_3_6_4_parahoric_index_bruhat_and_string_count` (Sections 6.3–6.4, Lemma 6.4 & Proposition 6.1 combinatorial core): parahoric index congruence `[P_j : I] ≡ j! (mod p)` and nonvanishing for `q ≡ 1 (mod p)` and `j < p`, finite Bruhat `{0, 1}`-matrix string-count equivalence, partition-dominance length inequality `λ ⊴ μ → len(μ) ≤ len(λ)`, and the summand equality pinch forcing all strings to have length one (sphericality).
   - `sec_7_1_deligne_langlands_power_limit_purity` (Sections 7.1 & 5): Deligne–Langlands power-limit purity (`‖α β‖ = q^w` plus arbitrary-degree symmetric-power bounds `≤ q^{f/2}` force `‖α‖ = ‖β‖ = q^{w/2}`), arithmetic shift identity, and symmetric-power label sum formula.
   - `sec_8_brauer_positivity_and_adjoint_reality_descent` (Sections 8.1 & 8.3): Grothendieck-group Brauer positivity (`⟨C, C⟩ = 1` and `dim C = 2` uniquely isolate a single positive irreducible class of dimension two), trace-zero adjoint twist collapse (`χ^3 = 1` and `χ^2 = 1` imply `χ = 1`), and invariance of `projTrace` under simultaneous inversion with `tr(Ad^0) = projTrace - 1`.

2. **2 Constructive Consistency Witnesses (`PROVED`, Lean's three standard axioms alone):**
   - `nv_individual_paper_interfaces` and `nv_joint_paper_interface`: inhabit all six interface structures in `Defs/Core.lean` simultaneously on a concrete non-degenerate model (`Emb = Bool` with `Bool.not`, `GoodPlace = Unit` with `q = 2`, `CoeffEmb = Unit`, `LField = ℂ`, `DSub = ℚ(i)`, `KSub = ⊥`, nontrivial `cAut = Complex.conjAe`, weight `0`, `p = 19`).

3. **4 Conditional Main-Theorem and Section-Pipeline Assemblies (`PROVED GIVEN` explicit typed interfaces):**
   - `prop_4_1_and_5_1_weight_zero_lifting_and_cyclic_extraction` (`LiftingAndExtractionInputs`): invokes `sec_2_4_and_5_weight_zero_shifts_and_laurent_recovery` to recover `B_low` and `B_up` given automorphic lifting and cyclic base-change inputs.
   - `prop_6_1_and_6_3_parahoric_patching_and_spherical_extraction` (`ParahoricAndSphericalInputs`): invokes `sec_6_3_6_4_parahoric_index_bruhat_and_string_count` to discharge `p ∤ [P_j : I]`, trigger patching transfer, and force sphericality at the tested unramified place.
   - `thm_A_and_thm_B_purity_criterion_and_sato_tate` (`FamilyPurityAndSatoTateInputs`): invokes `lem_2_1` and `sec_7_1` to prove the three-way purity equivalence, one-real-embedding sufficiency, complementary weight identity, and Theorem B conclusions.
   - `thm_C_single_representation_bootstrap` (`FamilyPurityAndSatoTateInputs`, `SingleMemberBootstrapInputs`): invokes `sec_8` and `thm_A_and_thm_B` to derive the unique irreducible rank-two companion, triviality of the adjoint twist, reality of `K`, purity, and Theorem B.

**Important scope disclosure:** The four typed interfaces in `Defs/Core.lean` encapsulate both cited external theorems (ordinary residual automorphy and polarized lifting `[BLGGT]`, weight-zero automorphy lifting and patching `[BCGNT]`/`[MT]`/`[ACC]`, cyclic base change `[AC]`/`[Hen]`/`[He]`/`[BH]`, Galois attachments `[HLTT]`, strong multiplicity one and unitary bounds `[JS]`/`[JSN]`/`[TaU]`/`[Co]`, local-global compatibility `[Va]`, Brauer induction and character equidistribution `[SeR]`/`[SeA]`, conjugate cusps `[Clo]`, Zelevinsky classification `[Ze]`) and the paper's own non-Mathlib arithmetic-geometry, Galois-cohomology, patching, and analytic constructions (such as `h_patch`, `h_local_compat`, and `h_thm_B`). Only the 8 core engines and 2 consistency witnesses are proved unconditionally from Mathlib; the 4 paper-level assemblies prove the formal deductions linking those engines to the stated conclusions given the explicit interface fields.

## 2. File Map

- `Rank2CMPurity/Defs/Core.lean`: Shared definitions and typed interfaces.
- `Rank2CMPurity/Paper/Statements.lean`: All 14 top-level theorem statements, wired to `Proofs/`.
- `Rank2CMPurity/Proofs/`: Ten self-contained proof modules (`ProjectiveTraceCM`, `SignedDigitRigidity`, `WeightZeroLaurent`, `AlternatingPolarization`, `CompleteIntersection`, `ParahoricAndStrings`, `PowerLimitPurity`, `BrauerAndAdjoint`, `ConsistencyWitnesses`, `MainAssemblies`).
- `PrintAxioms.lean`: Standalone `#check` and `#print axioms` audit for all 14 declarations.
- `CLAIM_MAP.tsv`: Machine-readable declaration-to-paper mapping.
- `../comparator/`: Sandboxed `lake comparator` challenge (`Challenge.lean`), config (`comparator.json`), and instructions (`README.md`).

## 3. Verification Summary

Verified on Lean `v4.35.0` / Mathlib `v4.35.0` (`module` mode):
- Clean build from empty: `lake build Rank2CMPurity && lake env lean PrintAxioms.lean` (exit `0`, `0` warnings, `0` `sorry`, only subsets of `[propext, Classical.choice, Quot.sound]`).
- Sandboxed `lake comparator` (standard and `--paranoid`) against `comparator/Challenge.lean` and `comparator/comparator.json` (`Your solution is okay!`).
- Independent external kernel checks: `leanchecker --paranoid`, `lean4lean`, `con-leche`, `con-ron`, and `nanoda 0.4.32`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
