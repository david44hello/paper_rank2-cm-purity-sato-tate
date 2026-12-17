-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
public import TauCeti.RepresentationTheory.Compact.Circle
public import TauCeti.RepresentationTheory.Compact.Finite

/-!
# TauCeti Deepening: Section 8.1 Brauer Frobenius-Reciprocity Identity and Section 7.3–7.4 Circle/Finite Haar Moments

Proves directly from `TauCeti` (Lean's three standard foundations alone):

1. **Section 8.1 Brauer Frobenius-Reciprocity Identity:** For any finite group `G` and any
   integral Brauer decomposition `1_G = ∑ i ∈ I, n_i • Ind_{U_i}^G η_i` with linear characters
   `η_i : U_i →* ℂˣ`, pairing against the trivial class function via Frobenius reciprocity yields
   `∑ i ∈ I, (n_i : ℂ) * (if η_i = 1 then 1 else 0) = 1`.
2. **Sections 7.3–7.4 Sato–Tate Outer-Measure Moments:**
   * Infinite-order determinant (`U(1)` circle Haar probability): exact Fourier moments
     `⟪χ_0, χ_l⟫_{L²(haarProb)} = if l = 0 then 1 else 0` and orthonormality of `{χ_l}_{l ∈ ℤ}`.
   * Finite-order determinant (finite group `Q`): normalized Haar probability coincides with the
     uniform counting distribution `∫ f ∂(haarProb Q) = |Q|⁻¹ ∑ q, f q`.
-/

public section

open scoped BigOperators InnerProductSpace ENNReal Classical
open MeasureTheory TauCeti

namespace Rank2CMPurityTauCeti

private lemma linearChar_avg_eq_ite {U : Type*} [Group U] [Fintype U]
    (η : U →* ℂˣ) :
    ((Nat.card U : ℂ)⁻¹ * ∑ u : U, (η u : ℂ)) = if η = 1 then 1 else 0 := by
  have hUpos : (Nat.card U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  by_cases hη : η = 1
  · subst hη
    simp only [↓reduceIte, MonoidHom.one_apply, Units.val_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card]
    exact inv_mul_cancel₀ hUpos
  · simp only [hη, ↓reduceIte]
    have hex : ∃ u₀ : U, (η u₀ : ℂ) ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hη
      ext u
      simpa using hall u
    rcases hex with ⟨u₀, hu₀⟩
    have hsum : ∑ u : U, (η u : ℂ) = 0 := by
      have hshift : (η u₀ : ℂ) * ∑ u : U, (η u : ℂ) = ∑ u : U, (η u : ℂ) := by
        rw [Finset.mul_sum]
        have hbij : ∑ u : U, (η u₀ : ℂ) * (η u : ℂ) = ∑ u : U, (η (u₀ * u) : ℂ) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [map_mul, Units.val_mul]
        rw [hbij]
        exact Fintype.sum_equiv (Equiv.mulLeft u₀) _ _ (fun _ => rfl)
      have hsub : ((η u₀ : ℂ) - 1) * ∑ u : U, (η u : ℂ) = 0 := by
        rw [sub_mul, one_mul, hshift, sub_self]
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hu₀)
    rw [hsum, mul_zero]

/-- Section 8.1 (Brauer inner-product Frobenius reciprocity): Given a finite group `G` and any
integral Brauer decomposition `1_G = ∑ i ∈ I, n_i • Ind_{U_i}^G η_i` into linear characters
`η_i : U_i →* ℂˣ`, pairing against `1_G` via Frobenius reciprocity forces
`∑ i ∈ I, (n_i : ℂ) * (if η_i = 1 then 1 else 0) = 1`. -/
theorem tauceti_brauer_frobenius_reciprocity_sum
    {G : Type*} [Group G] [Fintype G]
    {ι : Type*} (I : Finset ι) (n : ι → ℤ) (U : ι → Subgroup G)
    (η : ∀ i, U i →* ℂˣ)
    (hdecomp : ∀ g : G,
      (1 : ℂ) = ∑ i ∈ I, (n i : ℂ) *
        Subgroup.indClassFun (U i) (fun u => (η i u : ℂ)) g) :
    (∑ i ∈ I, (n i : ℂ) * (if η i = 1 then (1 : ℂ) else 0)) = 1 := by
  classical
  have hGpos : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hGunit : IsUnit (Nat.card G : ℂ) := isUnit_iff_ne_zero.mpr hGpos
  have htriv : (Nat.card G : ℂ)⁻¹ * ∑ _g : G, (1 : ℂ) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card]
    exact inv_mul_cancel₀ hGpos
  have h1 : (Nat.card G : ℂ)⁻¹ * ∑ g : G,
      (∑ i ∈ I, (n i : ℂ) * Subgroup.indClassFun (U i) (fun u => (η i u : ℂ)) g) = 1 := by
    calc (Nat.card G : ℂ)⁻¹ * ∑ g : G,
          (∑ i ∈ I, (n i : ℂ) * Subgroup.indClassFun (U i) (fun u => (η i u : ℂ)) g)
        = (Nat.card G : ℂ)⁻¹ * ∑ _g : G, (1 : ℂ) := by
            congr 1; exact Finset.sum_congr rfl fun g _ => (hdecomp g).symm
      _ = 1 := htriv
  rw [Finset.sum_comm, Finset.mul_sum] at h1
  calc (∑ i ∈ I, (n i : ℂ) * (if η i = 1 then (1 : ℂ) else 0))
      = ∑ i ∈ I, (Nat.card G : ℂ)⁻¹ *
          ∑ g : G, (n i : ℂ) * Subgroup.indClassFun (U i) (fun u => (η i u : ℂ)) g := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]
        have hmem_f : (fun u : U i => (η i u : ℂ)) ∈ ClassFunction ℂ (U i) :=
          MonoidHom.comp_mem_classFunction (η i) Units.val
        have hmem_one : (fun _ : G => (1 : ℂ)) ∈ ClassFunction ℂ G := by
          rw [ClassFunction.mem_iff]
          intro _ _; rfl
        have hfrob := TauCeti.frobenius_reciprocity_classFunction (k := ℂ) (G := G) (S := U i)
          hGunit ⟨fun u => (η i u : ℂ), hmem_f⟩ ⟨fun _ => (1 : ℂ), hmem_one⟩
        simp only [mul_one] at hfrob
        calc (n i : ℂ) * (if η i = 1 then (1 : ℂ) else 0)
            = (n i : ℂ) * ((Nat.card (U i) : ℂ)⁻¹ * ∑ u : U i, (η i u : ℂ)) := by
                rw [linearChar_avg_eq_ite (η i)]
          _ = (n i : ℂ) * ((Nat.card G : ℂ)⁻¹ *
                ∑ g : G, Subgroup.indClassFun (U i) (fun u => (η i u : ℂ)) g) := by rw [← hfrob]
          _ = (Nat.card G : ℂ)⁻¹ *
                ((n i : ℂ) * ∑ g : G, Subgroup.indClassFun (U i) (fun u => (η i u : ℂ)) g) := by
                ring
    _ = 1 := h1

/-- Sections 7.3–7.4 (Sato–Tate circle and finite-order outer-measure moments):
(1) On the circle group `Multiplicative (AddCircle T)` (`T > 0`), the Fourier characters
`χ_l` (`l ∈ ℤ`) satisfy `⟪χ_0, χ_l⟫_{haarProb} = if l = 0 then 1 else 0` and are orthonormal
in `L²(haarProb)`;
(2) On any finite discrete group `Q`, normalized Haar probability is uniform counting:
`haarProb Q {q} = |Q|⁻¹` and `∫ q, f q ∂(haarProb Q) = |Q|⁻¹ ∑ q, f q`. -/
theorem tauceti_sato_tate_circle_and_finite_moments :
    (∀ (T : ℝ) [Fact (0 < T)],
      (∀ l : ℤ,
        ⟪ContRepresentation.characterLp (fourierRep T 0) (continuous_fourierRep T 0),
          ContRepresentation.characterLp (fourierRep T l) (continuous_fourierRep T l)⟫_ℂ =
          if (0 : ℤ) = l then 1 else 0) ∧
      Orthonormal ℂ (fun l : ℤ =>
        ContRepresentation.characterLp (fourierRep T l) (continuous_fourierRep T l))) ∧
    (∀ (Q : Type*) [Group Q] [Fintype Q] [TopologicalSpace Q] [DiscreteTopology Q]
      [MeasurableSpace Q] [BorelSpace Q],
      (∀ q : Q, haarProb Q {q} = (Nat.card Q : ℝ≥0∞)⁻¹) ∧
      (∀ f : Q → ℂ, ∫ q : Q, f q ∂haarProb Q = (Nat.card Q : ℂ)⁻¹ * ∑ q : Q, f q)) := by
  refine ⟨?_, ?_⟩
  · intro T _
    exact ⟨fun l => TauCeti.inner_characterLp_fourierRep T 0 l,
      TauCeti.orthonormal_characterLp_fourierRep T⟩
  · intro Q _ _ _ _ _ _
    exact ⟨fun q => TauCeti.haarProb_singleton Q q,
      fun f => TauCeti.integral_haarProb_eq_inv_mul_sum Q f⟩

end Rank2CMPurityTauCeti
