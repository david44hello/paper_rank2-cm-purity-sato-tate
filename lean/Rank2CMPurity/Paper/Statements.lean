-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Rank2CMPurity.Defs.Core
import Rank2CMPurity.Proofs.ProjectiveTraceCM
import Rank2CMPurity.Proofs.SignedDigitRigidity
import Rank2CMPurity.Proofs.WeightZeroLaurent
import Rank2CMPurity.Proofs.AlternatingPolarization
import Rank2CMPurity.Proofs.CompleteIntersection
import Rank2CMPurity.Proofs.ParahoricAndStrings
import Rank2CMPurity.Proofs.PowerLimitPurity
import Rank2CMPurity.Proofs.BrauerAndAdjoint
import Rank2CMPurity.Proofs.ConsistencyWitnesses
import Rank2CMPurity.Proofs.MainAssemblies

/-!
# Frozen Paper Statements for `Rank2CMPurity`

Fourteen top-level declarations (`8` unconditional pure-Mathlib core engines,
`2` constructive consistency witnesses, `4` conditional main-theorem and section-pipeline
assemblies) formalizing *Purity, potential automorphy and Sato–Tate in rank two over CM
fields from projective Frobenius traces*.
-/

public section

open scoped BigOperators Matrix

namespace Rank2CMPurity

/-! ### Part 1: 8 Unconditional Pure-Mathlib Core Engines -/

/-- Section 1 and Lemma 2.1(i)–(ii): Projective Frobenius trace invariance under twisting,
ratio identity, reality and `[0, 4]` bound for equal-modulus roots, single-place converse
dichotomy `Im(x + 2 + x⁻¹) = 0 ↔ ‖x‖ = 1 ∨ Im(x) = 0`, Galois CM intersection criterion
(one real embedding of `K` forces `K ∩ D` to be totally fixed by central conjugation `c`
independently of the embedding), and the imaginary quadratic specialization `F₀ ⊈ K`. -/
theorem lem_2_1_projective_trace_and_cm_intersection :
    (∀ (α β c : ℂ), c ≠ 0 → projTrace (c * α) (c * β) = projTrace α β) ∧
    (∀ (α β : ℂ), α ≠ 0 → β ≠ 0 → projTrace α β = 2 + α / β + β / α) ∧
    (∀ (α β : ℂ), α ≠ 0 → β ≠ 0 → ‖α‖ = ‖β‖ →
      (projTrace α β).im = 0 ∧ 0 ≤ (projTrace α β).re ∧ (projTrace α β).re ≤ 4) ∧
    (∀ (x : ℂ), x ≠ 0 → ((x + 2 + x⁻¹).im = 0 ↔ ‖x‖ = 1 ∨ x.im = 0)) ∧
    (∀ (L : Type*) [Field L] (D K : Subfield L) (c : L ≃+* L),
      (∀ x ∈ D, c x ∈ D) →
      (∀ σ : L ≃+* L, (∀ x ∈ D, σ x ∈ D) → ∀ x ∈ D, c (σ x) = σ (c x)) →
      (∃ σ₀ : L ≃+* L, (∀ x ∈ D, σ₀ x ∈ D) ∧
        ∀ x ∈ K, σ₀ x ∈ D → c (σ₀ x) = σ₀ x) →
      ∀ σ : L ≃+* L, (∀ x ∈ D, σ x ∈ D) → ∀ x ∈ K ⊓ D, c (σ x) = σ x) ∧
    (∀ (L : Type*) [Field L] (F₀ K : Subfield L) (c : L ≃+* L),
      (∀ E : Subfield L, E ≤ F₀ → E = ⊥ ∨ E = F₀) →
      (∃ y ∈ F₀, c y ≠ y) →
      ((∀ x ∈ K ⊓ F₀, c x = x) ↔ ¬ (F₀ ≤ K))) :=
  lem_2_1_projective_trace_and_cm_intersection_proved

/-- Sections 2.2–2.3 and Lemma 2.2: Signed-digit rigidity for arbitrary length `f ≥ 1`
and `2 C + 1 < p` (Frobenius invariance of `x₀ + 2 + x₀⁻¹` forces a single sign `ε = ±1`
with `d(prevIdx f j) = ε * d(j)` for all `j < f`, constant opposite gaps `|d(j)|`, and
nontriviality `x₀ ≠ 1` when `d` is nonzero), opposite-sum parity and dual-jump matching,
and `Sym^a` monomial-vector digit uniqueness (`B < p - 1`) with fixed-permutation jump
matching. -/
theorem lem_2_2_signed_digit_rigidity_and_dual_jumps :
    (∀ (p f C : ℕ), Nat.Prime p → 1 ≤ f → 2 * C + 1 < p →
      ∀ (d : ℕ → ℤ), (∀ j < f, |d j| ≤ (C : ℤ)) →
      ∀ (K : Type*) [Field K] [CharP K p] (ζ : Kˣ),
      orderOf ζ = p ^ f - 1 →
      let x₀ : K := (ζ : K) ^ (signedDigitSum p f d)
      (x₀ + 2 + x₀⁻¹) ^ p = x₀ + 2 + x₀⁻¹ →
      (∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ j < f, d (prevIdx f j) = ε * d j) ∧
      (∀ j₁ < f, ∀ j₂ < f, |d j₁| = |d j₂|) ∧
      ((∃ j < f, d j ≠ 0) → x₀ ≠ 1)) ∧
    (∀ (f : ℕ), 1 ≤ f → ∀ (u u' : ℕ → ℤ) (W₀ ε : ℤ), (ε = 1 ∨ ε = -1) →
      (∀ j < f, (u j + u' j) + (u (prevIdx f j) + u' (prevIdx f j)) = W₀) →
      (∀ j < f, u (prevIdx f j) - u' (prevIdx f j) = ε * (u j - u' j)) →
      ∃ w : ℤ, W₀ = 2 * w ∧
        ∀ j < f,
          (ε = 1 → u (prevIdx f j) = w - u' j ∧ u' (prevIdx f j) = w - u j) ∧
          (ε = -1 → u (prevIdx f j) = w - u j ∧ u' (prevIdx f j) = w - u' j)) ∧
    (∀ (p f B : ℕ), 2 ≤ p → 1 ≤ f → B < p - 1 →
      ∀ (v₁ v₂ : ℕ → ℤ),
      (∀ j < f, 0 ≤ v₁ j ∧ v₁ j ≤ (B : ℤ)) →
      (∀ j < f, 0 ≤ v₂ j ∧ v₂ j ≤ (B : ℤ)) →
      signedDigitSum p f v₁ ≡ signedDigitSum p f v₂ [ZMOD ((p ^ f - 1 : ℕ) : ℤ)] →
      ∀ j < f, v₁ j = v₂ j) ∧
    (∀ (a f : ℕ) (u u' : ℕ → ℤ) (w ε : ℤ), (ε = 1 ∨ ε = -1) →
      (∀ j < f,
        (ε = 1 → u (prevIdx f j) = w - u' j ∧ u' (prevIdx f j) = w - u j) ∧
        (ε = -1 → u (prevIdx f j) = w - u j ∧ u' (prevIdx f j) = w - u' j)) →
      ∀ j < f, ∀ i : ℕ, i ≤ a →
        (ε = 1 → ((a - i : ℕ) : ℤ) * u (prevIdx f j) + (i : ℤ) * u' (prevIdx f j) =
          (a : ℤ) * w - ((i : ℤ) * u j + ((a - i : ℕ) : ℤ) * u' j)) ∧
        (ε = -1 → ((a - i : ℕ) : ℤ) * u (prevIdx f j) + (i : ℤ) * u' (prevIdx f j) =
          (a : ℤ) * w - (((a - i : ℕ) : ℤ) * u j + (i : ℤ) * u' j))) :=
  lem_2_2_signed_digit_rigidity_and_dual_jumps_proved

/-- Sections 2.4 and 5 (Proposition 5.1 algebraic core): Exact consecutive weight-zero
induction shifts partitioning `{0, ..., 2 d (a + 1) - 1}` into lower and upper halves,
and extremal-sum + Laurent-polynomial cancellation uniquely recovering the extracted
infinity-label multisets `B_low = symLabels a h m` and `B_up = symLabels a h' m`
with multiplicities. -/
theorem sec_2_4_and_5_weight_zero_shifts_and_laurent_recovery :
    (∀ (a d m : ℕ) (h h' w : ℤ), 1 ≤ a → 1 ≤ m → 1 ≤ d → m ∣ d →
      h + h' + (m : ℤ) = w →
      multisetAdd (lowerShifts a d m h) (symLabels a h m) = intBlock 0 (d * (a + 1)) ∧
      multisetAdd (upperShifts a d m h w) (symLabels a h' m) =
        intBlock (d * (a + 1)) (d * (a + 1)) ∧
      multisetAdd (lowerShifts a d m h) (symLabels a h m) +
        multisetAdd (upperShifts a d m h w) (symLabels a h' m) =
        intBlock 0 (2 * d * (a + 1))) ∧
    (∀ (a d m : ℕ) (h : ℤ), 1 ≤ a → 1 ≤ m → 1 ≤ d → m ∣ d →
      ∀ (B : Multiset ℤ),
      B.card = a + 1 →
      B.sum = (symLabels a h m).sum →
      (multisetAdd (lowerShifts a d m h) B).Nodup →
      (∀ x ∈ multisetAdd (lowerShifts a d m h) B, 0 ≤ x ∧ x < (2 * d * (a + 1) : ℤ)) →
      multisetAdd (lowerShifts a d m h) B = intBlock 0 (d * (a + 1)) ∧
      B = symLabels a h m) ∧
    (∀ (a d m : ℕ) (h h' w : ℤ), 1 ≤ a → 1 ≤ m → 1 ≤ d → m ∣ d →
      h + h' + (m : ℤ) = w →
      ∀ (B' : Multiset ℤ),
      B'.card = a + 1 →
      B'.sum = (symLabels a h' m).sum →
      (multisetAdd (upperShifts a d m h w) B').Nodup →
      (∀ x ∈ multisetAdd (upperShifts a d m h w) B', 0 ≤ x ∧ x < (2 * d * (a + 1) : ℤ)) →
      multisetAdd (upperShifts a d m h w) B' = intBlock (d * (a + 1)) (d * (a + 1)) ∧
      B' = symLabels a h' m) :=
  sec_2_4_and_5_weight_zero_shifts_and_laurent_recovery_proved

/-- Sections 3.2 and 3.4: Parity-corrected alternating polarization sign `(-1)^a (-1)^{b_a} = -1`,
explicit `G_N` polarization homomorphism relations (symmetry of `C₀ J⁻¹`, involution square
`(C₀ J⁻¹)(J C₀)ᵀ = 1`, and conjugation identity `μ g⁻ᵀ = J g J⁻¹`), and non-triviality of the
twelfth power of a primitive root modulo primes `p > 13`. -/
theorem sec_3_2_parity_polarization_and_g_n_homomorphism :
    (∀ a : ℕ, (-1 : ℤ) ^ a * (-1 : ℤ) ^ (bParity a) = -1) ∧
    (∀ (R : Type*) [CommRing R] (N : ℕ)
      (J Jinv C₀ g ginv : Matrix (Fin N) (Fin N) R) (μ : R),
      J * Jinv = 1 → Jinv * J = 1 → Jᵀ = -J →
      C₀ * C₀ = 1 → C₀ᵀ * J * C₀ = -J →
      g * ginv = 1 → ginv * g = 1 → gᵀ * J * g = μ • J →
      (C₀ * Jinv)ᵀ = C₀ * Jinv ∧
      (C₀ * Jinv) * (J * C₀)ᵀ = 1 ∧
      μ • ginvᵀ = J * g * Jinv) ∧
    (∀ (p : ℕ), Nat.Prime p → 13 < p →
      ∀ (K : Type*) [Field K] [CharP K p] (γ : Kˣ),
      orderOf γ = p - 1 → γ ^ 12 ≠ 1) :=
  sec_3_2_parity_polarization_and_g_n_homomorphism_proved

/-- Section 6.1 and Lemma 6.2 (algebraic and interpolation core): Exact preservation of the
tame Frobenius-monodromy relation along the linear deformation `Φ₀ + z (Φ - Φ₀)`, integral-domain
property and unique pair-free normal form for the complete-intersection ring
`O[t_i, u_i] / (t_i u_i - ϖ^{m_i})`, and vanishing of both the scalar and elementary-divisor
diagonal specializations on the defining ideal. -/
theorem lem_6_2_complete_intersection_domain_and_interpolation :
    (∀ (R : Type*) [CommRing R] (N : ℕ) (q z : R) (Φ₀ Φ Nt : Matrix (Fin N) (Fin N) R),
      Φ₀ * Nt = q • (Nt * Φ₀) → Φ * Nt = q • (Nt * Φ) →
      (Φ₀ + z • (Φ - Φ₀)) * Nt = q • (Nt * (Φ₀ + z • (Φ - Φ₀)))) ∧
    (∀ (O : Type*) [CommRing O] [IsDomain O] (N : ℕ) (ϖ : O) (m : Fin N → ℕ),
      ϖ ≠ 0 →
      IsDomain (MvPolynomial (Fin N ⊕ Fin N) O ⧸ ciIdeal ϖ m) ∧
      ∀ f : MvPolynomial (Fin N ⊕ Fin N) O,
        ∃! g : MvPolynomial (Fin N ⊕ Fin N) O,
          isPairFree g ∧
          Ideal.Quotient.mk (ciIdeal ϖ m) g = Ideal.Quotient.mk (ciIdeal ϖ m) f) ∧
    (∀ (O : Type*) [CommRing O] (N : ℕ) (ϖ : O) (b : Fin N → ℕ),
      (∀ f ∈ ciIdeal ϖ (fun i => b i + 2), evalScalar ϖ b f = 0) ∧
      (∀ f ∈ ciIdeal ϖ (fun i => b i + 2), evalDiag ϖ b f = 0) ∧
      (∀ (i j : Fin N) (a : O),
        evalScalar ϖ b (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) *
          MvPolynomial.C a) = ϖ ^ (b j + 2) * a ∧
        ϖ ^ (b j) * evalDiag ϖ b (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) *
          MvPolynomial.C a) = ϖ ^ (b i) * (ϖ ^ (b j + 2) * a))) :=
  lem_6_2_complete_intersection_domain_and_interpolation_proved

/-- Sections 6.3–6.4 (Lemma 6.4 and Proposition 6.1 combinatorial core): Parahoric index
congruence `[P_j : I] ≡ j! (mod p)` and nonvanishing for `q ≡ 1 (mod p)` and `j < p`,
finite Bruhat `{0, 1}`-matrix string-count criterion, partition-dominance length inequality
`λ ⊴ μ → len(μ) ≤ len(λ)`, and the summand equality pinch forcing all strings to have length
one (sphericality) at an unramified summand. -/
theorem sec_6_3_6_4_parahoric_index_bruhat_and_string_count :
    (∀ (p q j : ℕ), Nat.Prime p → q ≡ 1 [MOD p] → j < p →
      parahoricIndex q j ≡ j.factorial [MOD p] ∧ ¬ (p ∣ parahoricIndex q j)) ∧
    (∀ (m N j : ℕ) (b : Fin m → ℕ),
      (∀ r, 1 ≤ b r) → (∑ r, b r = N) → 1 ≤ j → j ≤ N →
      ((∃ A : Fin m → Fin (N - j + 1) → ℕ,
        (∀ r c, A r c ≤ 1) ∧
        (∀ r, ∑ c, A r c = b r) ∧
        (∀ c : Fin (N - j + 1), ∑ r, A r c = if c.val = 0 then j else 1)) ↔ j ≤ m)) ∧
    (∀ (lam mu : List ℕ), partitionDominated lam mu → mu.length ≤ lam.length) ∧
    (∀ (ι : Type*) [Fintype ι] (kAut kGal : ι → ℕ),
      (∀ r, kAut r ≤ kGal r) → (∑ r, kGal r ≤ ∑ r, kAut r) →
      ∀ r, kAut r = kGal r) ∧
    (∀ (n : ℕ) (L : List ℕ),
      (∀ x ∈ L, 1 ≤ x) → L.sum = n → L.length = n → ∀ x ∈ L, x = 1) :=
  sec_6_3_6_4_parahoric_index_bruhat_and_string_count_proved

/-- Section 7.1 and Section 5: Deligne–Langlands power-limit purity (if `‖α β‖ = q^w` and for
every `a ≥ 1` some `f ≥ 1` gives `‖((α q^{-w/2})^{a-i} (β q^{-w/2})^i)^f‖ ≤ q^{f/2}` for all
`0 ≤ i ≤ a`, then `‖α‖ = ‖β‖ = q^{w/2}`), together with the arithmetic shift identity and
symmetric-power label sum formula. -/
theorem sec_7_1_deligne_langlands_power_limit_purity :
    (∀ (q : ℝ) (w : ℤ) (α β : ℂ), 1 < q → ‖α * β‖ = q ^ (w : ℝ) →
      (∀ a : ℕ, 1 ≤ a → ∃ f : ℕ, 1 ≤ f ∧ ∀ i : ℕ, i ≤ a →
        ‖((α * ((q ^ (-(w : ℝ) / 2) : ℝ) : ℂ)) ^ (a - i) *
          (β * ((q ^ (-(w : ℝ) / 2) : ℝ) : ℂ)) ^ i) ^ f‖ ≤ q ^ ((f : ℝ) / 2)) →
      ‖α‖ = q ^ ((w : ℝ) / 2) ∧ ‖β‖ = q ^ ((w : ℝ) / 2)) ∧
    (∀ e N : ℚ, (e - N) / 2 + (1 - e) / 2 = (1 - N) / 2) ∧
    (∀ (a : ℕ) (h m : ℤ),
      2 * ∑ i ∈ Finset.range (a + 1), ((a : ℤ) * h + (i : ℤ) * m) =
        ((a + 1 : ℕ) : ℤ) * (a : ℤ) * (2 * h + m)) :=
  sec_7_1_deligne_langlands_power_limit_purity_proved

/-- Sections 8.1 and 8.3: Grothendieck-group Brauer positivity (`⟨C, C⟩ = 1` and `dim C = 2`
uniquely isolate a single positive irreducible class of dimension two), trace-zero adjoint
twist collapse (`χ^3 = 1` and `χ^2 = 1` imply `χ = 1`), and invariance of `projTrace` under
simultaneous inversion together with its trace-zero adjoint relation `tr(Ad^0) = projTrace - 1`
and reality characterization. -/
theorem sec_8_brauer_positivity_and_adjoint_reality_descent :
    (∀ (S : Type*) (dim : S → ℕ), (∀ s, 0 < dim s) →
      ∀ (C : S →₀ ℤ),
      C.sum (fun _ c => c ^ 2) = 1 →
      C.sum (fun s c => c * (dim s : ℤ)) = 2 →
      ∃! s₀ : S, C = Finsupp.single s₀ 1 ∧ dim s₀ = 2) ∧
    (∀ (G : Type*) [Group G] (R : Type*) [CommMonoid R] (χ : G →* R),
      (∀ g, χ g ^ 3 = 1) → (∀ g, χ g ^ 2 = 1) → ∀ g, χ g = 1) ∧
    (∀ (α β : ℂ), α ≠ 0 → β ≠ 0 →
      projTrace α⁻¹ β⁻¹ = projTrace α β ∧
      α / β + 1 + β / α = projTrace α β - 1 ∧
      ((projTrace α β).im = 0 ↔
        projTrace (starRingEnd ℂ α) (starRingEnd ℂ β) = projTrace α β)) :=
  sec_8_brauer_positivity_and_adjoint_reality_descent_proved

/-! ### Part 2: 2 Constructive Non-Vacuity / Consistency Witnesses -/

/-- Constructive non-vacuity of each individual paper interface structure (`Rank2CMSystem`,
`SingleRepDatum`, `LiftingAndExtractionInputs`, `ParahoricAndSphericalInputs`,
`FamilyPurityAndSatoTateInputs`, and `SingleMemberBootstrapInputs`). -/
theorem nv_individual_paper_interfaces :
    Nonempty Rank2CMSystem ∧
    Nonempty SingleRepDatum ∧
    (∃ dat : SingleRepDatum, Nonempty (LiftingAndExtractionInputs dat)) ∧
    (∃ dat : SingleRepDatum, Nonempty (ParahoricAndSphericalInputs dat)) ∧
    (∃ sys : Rank2CMSystem, Nonempty (FamilyPurityAndSatoTateInputs sys)) ∧
    (∃ sys : Rank2CMSystem, Nonempty (SingleMemberBootstrapInputs sys)) :=
  nv_individual_paper_interfaces_proved

/-- Constructive joint consistency witness simultaneously inhabiting a concrete `Rank2CMSystem`,
`SingleRepDatum`, and all four external-literature interfaces (`LiftingAndExtractionInputs`,
`ParahoricAndSphericalInputs`, `FamilyPurityAndSatoTateInputs`, `SingleMemberBootstrapInputs`). -/
theorem nv_joint_paper_interface :
    ∃ (sys : Rank2CMSystem) (dat : SingleRepDatum),
      Nonempty (LiftingAndExtractionInputs dat) ∧
      Nonempty (ParahoricAndSphericalInputs dat) ∧
      Nonempty (FamilyPurityAndSatoTateInputs sys) ∧
      Nonempty (SingleMemberBootstrapInputs sys) :=
  nv_joint_paper_interface_proved

/-! ### Part 3: 4 Conditional Main-Theorem and Section-Pipeline Assemblies -/

/-- Propositions 4.1 and 5.1 (conditional assembly): Given `LiftingAndExtractionInputs dat`,
establishes weight-zero automorphic lifting over the Galois CM field `W = V K₀`, splitting at
prescribed primes, and cyclic extraction of `σ` realizing `Sym^a r` with the exact lower and
upper infinity-label multisets `B_low = symLabels a hLow m` and `B_up = symLabels a hUp m`
recovered via the proved Laurent-polynomial extremal cancellation engine. -/
theorem prop_4_1_and_5_1_weight_zero_lifting_and_cyclic_extraction
    (dat : SingleRepDatum) (inp : LiftingAndExtractionInputs dat) :
    inp.weightZeroLifted ∧
    inp.splitAtPrescribedPrimes ∧
    inp.extractedCuspExists ∧
    inp.B_low = symLabels dat.a dat.hLow dat.m ∧
    inp.B_up = symLabels dat.a dat.hUp dat.m :=
  prop_4_1_and_5_1_of_laurent
    sec_2_4_and_5_weight_zero_shifts_and_laurent_recovery_proved.2.1
    sec_2_4_and_5_weight_zero_shifts_and_laurent_recovery_proved.2.2
    dat inp

/-- Propositions 6.1 and 6.3 (conditional assembly): Given `ParahoricAndSphericalInputs dat`,
uses the proved parahoric index nonvanishing `p ∤ [P_j : I]` to trigger patched `P_j`-fixed
vector transfer, combines Varma partition dominance with the summand equality pinch across all
orbit summands, and concludes that the extracted cusp at the tested unramified place `v ∤ p`
has `a + 1` strings all of length one (sphericality). -/
theorem prop_6_1_and_6_3_parahoric_patching_and_spherical_extraction
    (dat : SingleRepDatum) (inp : ParahoricAndSphericalInputs dat) :
    inp.parahoricFixedTransfer ∧
    (∀ r : inp.OrbitIdx, (inp.autPartition r).length = (inp.galPartition r).length) ∧
    (inp.autPartition inp.idIdx).length = dat.a + 1 ∧
    (∀ x ∈ inp.autPartition inp.idIdx, x = 1) :=
  prop_6_1_and_6_3_of_parahoric
    sec_6_3_6_4_parahoric_index_bruhat_and_string_count_proved.{0}.1
    sec_6_3_6_4_parahoric_index_bruhat_and_string_count_proved.{0}.2.2.1
    sec_6_3_6_4_parahoric_index_bruhat_and_string_count_proved.{0}.2.2.2.1
    sec_6_3_6_4_parahoric_index_bruhat_and_string_count_proved.{0}.2.2.2.2
    dat inp

/-- Theorems A and B (conditional assembly): Given `FamilyPurityAndSatoTateInputs sys`, proves
the full three-way equivalence `sys.IsPure ↔ sys.KInterDTotallyReal ↔ sys.kTotallyReal`,
sufficiency of a single real embedding of `K` on `K ∩ D`, the complementary weight identity
`h_τ + h_{cτ} + m_τ = w` in the pure case, and under these equivalent conditions both
potential cuspidal automorphy of every `Sym^a` and the Sato–Tate law in every Frobenius class. -/
theorem thm_A_and_thm_B_purity_criterion_and_sato_tate
    (sys : Rank2CMSystem) (inp : FamilyPurityAndSatoTateInputs sys) :
    (sys.IsPure ↔ sys.KInterDTotallyReal) ∧
    (sys.KInterDTotallyReal ↔ sys.kTotallyReal) ∧
    (sys.KHasOneRealEmbOnD → sys.IsPure) ∧
    (sys.IsPure → ∀ τ, sys.hLabel τ + sys.hLabel (sys.conjEmb τ) + (sys.mGap τ : ℤ) = inp.w) ∧
    (sys.KInterDTotallyReal → inp.potAutomorphyAllSym ∧ inp.satoTateAllClasses) :=
  thm_A_and_thm_B_proved sys inp

/-- Theorem C (conditional assembly): Given `FamilyPurityAndSatoTateInputs sys` and
`SingleMemberBootstrapInputs sys`, uses the proved Brauer positivity and trace-zero adjoint
twist collapse engines together with Theorem A and Theorem B to produce a unique positive
irreducible rank-two companion at every coefficient prime, unramifiedness on the full
prime-to-`p` good set, semisimplified Weil agreement, purity of the resulting system, total
reality of `K`, potential cuspidal automorphy of all symmetric powers, and Sato–Tate. -/
theorem thm_C_single_representation_bootstrap
    (sys : Rank2CMSystem)
    (fam : FamilyPurityAndSatoTateInputs sys)
    (boot : SingleMemberBootstrapInputs sys) :
    (∃! s₀ : boot.SimpleRep, boot.brauerClass = Finsupp.single s₀ 1 ∧ boot.repDim s₀ = 2) ∧
    boot.allPrimeToPGoodUnramified ∧
    boot.semisimplifiedWeilAgreement ∧
    sys.IsPure ∧
    sys.kTotallyReal ∧
    fam.potAutomorphyAllSym ∧
    fam.satoTateAllClasses :=
  thm_C_proved sys fam boot

end Rank2CMPurity
