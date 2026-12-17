-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.NumberTheory.Chebotarev.Density.ResidueDegree
public import TauCeti.NumberTheory.NumberField.Frobenius.Restriction
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The trace field, the CM intersection and the prime supply (Lemma 2.1)

We work inside a finite Galois number field containing the trace field and the
normal CM field. The trace field itself need not be normal. One prime upstairs
simultaneously has CM Frobenius below it on the normal field and residue degree
one below it on the trace field. Arithmetic and geometric Frobenius induce the
same involution on the CM field and the identity on the trace field.

The density-one tests are parameters. The large-image and crystallinity theorems
which supply them for a compatible system are separate inputs.
-/

open NumberField NumberField.ComplexEmbedding NumberField.Chebotarev IntermediateField
open IsDedekindDomain (HeightOneSpectrum)
open scoped ComplexConjugate NumberField symmDiff

public section
namespace Rank2CMPurityTauCeti

/-- Equal absolute values force reality of the projective trace. -/
theorem projective_real {a b : ℂ} (hn : ‖a‖ = ‖b‖) :
    conj ((a+b)^2 / (a*b)) = (a+b)^2 / (a*b) := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have h : a * conj a = b * conj b := by rw [Complex.mul_conj', Complex.mul_conj', hn]
  have he : (a+b)^2 / (a*b) = a/b + 2 + b/a := by field_simp; ring
  have h1 : conj (a/b) = b/a := by
    rw [map_div₀, div_eq_div_iff (by simpa using hb) ha, mul_comm (conj a), h]
  have h2 : conj (b/a) = a/b := by
    rw [map_div₀, div_eq_div_iff (by simpa using ha) hb, mul_comm (conj b), h]
  rw [he, map_add, map_add, map_ofNat, h1, h2]
  ring

/-- Lemma 2.1(i) for an arbitrary set of good places in a common number field. -/
theorem trace_field_totally_real {Ω ι : Type*} [Field Ω] [NumberField Ω]
    (a b : ι → Ω) (hp : ∀ φ : Ω →+* ℂ, ∀ i, ‖φ (a i)‖ = ‖φ (b i)‖) :
    IsTotallyReal (Subfield.closure (Set.range fun i => (a i+b i)^2 / (a i*b i))) := by
  apply isTotallyReal_iff_le_maximalRealSubfield.mpr
  apply Subfield.closure_le.mpr
  rintro _ ⟨i, rfl⟩ φ
  rw [map_div₀, map_pow, map_add, map_mul]
  exact projective_real (hp φ i)

/-- A subfield of a CM field admitting one real embedding is totally real.
Normality of the CM field is unnecessary for this implication. -/
theorem cm_subfield_real {E D : Type*} [Field E] [NumberField E] [Field D]
    [NumberField D] [IsCMField D] [Algebra E D]
    (φ : E →+* ℂ) (hφ : IsReal φ) : IsTotallyReal E := by
  have fixed (x : E) : IsCMField.complexConj D (algebraMap E D x) = algebraMap E D x := by
    apply (lift D φ).injective
    rw [IsCMField.complexEmbedding_complexConj, lift_algebraMap_apply]
    exact RingHom.congr_fun (isReal_iff.mp hφ) x
  refine ⟨fun w => InfinitePlace.isReal_iff.mpr (isReal_iff.mpr ?_)⟩
  apply RingHom.ext
  intro x
  rw [conjugate_coe_eq, ← lift_algebraMap_apply D w.embedding,
    ← IsCMField.complexEmbedding_complexConj, fixed]

/-- Lemma 2.1(ii) for two subfields of a common finite coefficient extension. -/
theorem cm_intersection_real {Ω : Type*} [Field Ω] [NumberField Ω]
    (K D : IntermediateField ℚ Ω) [IsCMField D]
    (φ : K →+* ℂ) (hφ : IsReal φ) :
    IsTotallyReal ↥(K ⊓ D : IntermediateField ℚ Ω) := by
  let E := K ⊓ D
  let : Algebra E D := (inclusion (show E ≤ D from inf_le_right)).toRingHom.toAlgebra
  let ι := (inclusion (show E ≤ K from inf_le_left)).toRingHom
  apply cm_subfield_real (D := D) (φ.comp ι)
  rw [isReal_iff, ← conjugate_comp, isReal_iff.mp hφ]

/-- Lemma 2.1(iii), the simultaneous lift before Chebotarev: an automorphism
of the ambient Galois number field fixes `K` and acts as CM conjugation on `D`. -/
theorem cm_frobenius_lift {Ω : Type*} [Field Ω] [NumberField Ω] [IsGalois ℚ Ω]
    (K D : IntermediateField ℚ Ω) [Normal ℚ D] [IsCMField D]
    (hr : IsTotallyReal ↥(K ⊓ D : IntermediateField ℚ Ω)) :
    ∃ σ : Gal(Ω/K), ∀ x : D, σ x = ((IsCMField.complexConj D x : D) : Ω) := by
  let ρ := restrictRestrictAlgEquivMapHom ℚ D K Ω
  let c : Gal(D/ℚ) := (IsCMField.complexConj D).restrictScalars ℚ
  have hc : c ∈ ρ.range := by
    rw [← fixingSubgroup_fixedField ρ.range, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hxK : (x : Ω) ∈ K := by
      obtain ⟨y, hy⟩ : (x : Ω) ∈ Set.range (algebraMap K Ω) := by
        refine mem_bot.mp <| (IsGalois.mem_bot_iff_fixed _).mpr fun σ => ?_
        rw [← restrictRestrictAlgEquivMapHom_apply D K σ x]
        exact congrArg (fun z : D => (z : Ω)) ((mem_fixedField_iff _ _).mp hx (ρ σ) ⟨σ, rfl⟩)
      exact hy ▸ y.prop
    let ι := (inclusion (show K ⊓ D ≤ D from inf_le_right)).toRingHom
    let φ : D →+* ℂ := Classical.choice inferInstance
    have hr' := isReal_iff.mp (IsTotallyReal.complexEmbedding_isReal (φ.comp ι))
    change IsCMField.complexConj D x = x
    apply φ.injective
    rw [IsCMField.complexEmbedding_complexConj]
    exact RingHom.congr_fun hr' ⟨x.val, hxK, x.prop⟩
  obtain ⟨σ, hσ⟩ := hc
  refine ⟨σ, fun x => ?_⟩
  rw [← restrictRestrictAlgEquivMapHom_apply D K σ x]
  exact congrArg (fun f : Gal(D/ℚ) => (f x : Ω)) hσ

variable {Ω : Type*} [Field Ω] [NumberField Ω] [IsGalois ℚ Ω]

/-- A chosen Frobenius fixing the trace field gives residue degree one there. -/
theorem inertia_one_of_fixed (K : IntermediateField ℚ Ω) (σ : Gal(Ω/ℚ))
    (hσ : ∀ x : K, σ x = x) (Q : Ideal (𝓞 Ω)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 ℚ) Q] (hQ : IsArithFrobAt (𝓞 ℚ) σ Q) :
    (Q.under (𝓞 K)).inertiaDeg (𝓞 ℚ) = 1 := by
  have hz : Subgroup.zpowers σ ≤ K.fixingSubgroup := by
    rw [Subgroup.zpowers_le, IntermediateField.mem_fixingSubgroup_iff]
    exact fun x hx => hσ ⟨x, hx⟩
  have h := (Ideal.inertiaDeg_under_fixedField_eq_relIndex Q hQ.ne_bot K.fixingSubgroup hQ).trans
    (Subgroup.relIndex_eq_one.mpr hz)
  rw [fixedField_fixingSubgroup] at h
  exact h

/-- Intersecting a Frobenius class with any density-one set, then deleting
a finite exceptional set, preserves its full Dirichlet density. -/
theorem density_filtered (σ : Gal(Ω/ℚ)) (A : Set (HeightOneSpectrum (𝓞 ℚ)))
    (hA : NumberField.Set.HasDirichletDensity A 1) (T : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    NumberField.Set.HasDirichletDensity
      ((frobeniusPrimeSet ℚ Ω (ConjClasses.mk σ) ∩ A) \ (T : Set _))
      ((Nat.card (ConjClasses.mk σ).carrier : ℝ) / Nat.card Gal(Ω/ℚ)) := by
  have h := hasDirichletDensity_frobeniusPrimeSet ℚ Ω (ConjClasses.mk σ)
  have h0 : NumberField.Set.HasDirichletDensity Aᶜ 0 := by simpa using hA.compl
  have hi : NumberField.Set.HasDirichletDensity (frobeniusPrimeSet ℚ Ω (ConjClasses.mk σ) ∩ A)
      ((Nat.card (ConjClasses.mk σ).carrier : ℝ) / Nat.card Gal(Ω/ℚ)) := by
    apply h.of_symmDiff
    apply h0.zero_of_subset
    intro p hp
    simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_compl_iff] at hp ⊢
    tauto
  apply hi.of_finite_symmDiff
  apply T.finite_toSet.subset
  intro p hp
  simp only [Set.mem_symmDiff, Set.mem_sdiff] at hp
  tauto

omit [IsGalois ℚ Ω] in
/-- Frobenius fixes the reduction of a locally integral ratio in `K`. We allow
the numerator and denominator to belong only to the larger integer ring. -/
theorem reduction_fixed {k : Type*} [Field k] (K : IntermediateField ℚ Ω) (σ : Gal(Ω/ℚ))
    (hσ : ∀ x : K, σ x = x) (Q : Ideal (𝓞 Ω)) (hQ : IsArithFrobAt (𝓞 ℚ) σ Q)
    (red : 𝓞 Ω →+* k) (hr : ∀ z ∈ Q, red z = 0)
    (a b : 𝓞 Ω) (hb : red b ≠ 0) (hrat : (a : Ω) / (b : Ω) ∈ K) :
    (red a / red b) ^ Nat.card (𝓞 ℚ ⧸ Q.under (𝓞 ℚ)) = red a / red b := by
  have hb' : (b : Ω) ≠ 0 := by
    intro h
    exact hb (by rw [show b = 0 from Subtype.ext h, map_zero])
  have he : σ ((a : Ω) / (b : Ω)) = (a : Ω) / (b : Ω) := hσ ⟨_, hrat⟩
  rw [map_div₀, div_eq_div_iff ((map_ne_zero σ).mpr hb') hb'] at he
  let F := MulSemiringAction.toAlgHom (𝓞 ℚ) (𝓞 Ω) σ
  have hcross : F a * b = a * F b := Subtype.ext he
  have hpow (x : 𝓞 Ω) : red (F x) = red x ^ Nat.card (𝓞 ℚ ⧸ Q.under (𝓞 ℚ)) := by
    have h := hr _ (hQ x)
    rwa [map_sub, map_pow, sub_eq_zero] at h
  rw [div_pow, div_eq_div_iff (pow_ne_zero _ hb) hb, ← hpow, ← hpow, ← map_mul, ← map_mul, hcross]

/-- Exact class density and infinitely many choices outside any prescribed finite
set. The Frobenius at the chosen prime above each rational prime simultaneously
gives the required restrictions on both fields. -/
theorem cm_prime_supply (K D : IntermediateField ℚ Ω) [Normal ℚ D] [IsCMField D]
    (hr : IsTotallyReal ↥(K ⊓ D : IntermediateField ℚ Ω))
    (T : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    ∃ σ : Gal(Ω/ℚ), (∀ x : K, σ x = x) ∧
      σ.restrictNormal D = (IsCMField.complexConj D).restrictScalars ℚ ∧
      let C := ConjClasses.mk σ
      let S := frobeniusPrimeSet ℚ Ω C \ (T : Set _)
      let δ := (Nat.card C.carrier : ℝ) / Nat.card Gal(Ω/ℚ)
      0 < δ ∧ NumberField.Set.HasDirichletDensity S δ ∧ S.Infinite ∧
      ∀ p ∈ S, ∃ Q : p.asIdeal.primesOver (𝓞 Ω),
        Algebra.IsUnramifiedAt (𝓞 ℚ) Q.1 ∧ IsArithFrobAt (𝓞 ℚ) σ Q.1 ∧
        (Q.1.under (𝓞 K)).inertiaDeg (𝓞 ℚ) = 1 ∧
        IsArithFrobAt (𝓞 ℚ) ((IsCMField.complexConj D).restrictScalars ℚ) (Q.1.under (𝓞 D)) := by
  obtain ⟨τ, hτ⟩ := cm_frobenius_lift K D hr
  let σ := τ.restrictScalars ℚ
  have hK : ∀ x : K, σ x = x := fun x => τ.commutes x
  have hD : σ.restrictNormal D = (IsCMField.complexConj D).restrictScalars ℚ := by
    ext x
    exact (σ.restrictNormal_commutes D x).trans (hτ x)
  refine ⟨σ, hK, hD, ?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_ne (by positivity)
      ((ConjClasses.mk σ).card_carrier_div_card_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')).symm
  · simpa only [Set.inter_univ] using
      density_filtered σ Set.univ NumberField.Set.hasDirichletDensity_univ T
  · exact (infinite_frobeniusPrimeSet ℚ Ω _).sdiff T.finite_toSet
  · intro p hp
    obtain ⟨Q, hQ⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hp.1
    have hun : Algebra.IsUnramifiedAt (𝓞 ℚ) Q.1 := isUnramifiedAt_of_mem_frobeniusPrimeSet hp.1 Q.1
    exact ⟨Q, hun, hQ, inertia_one_of_fixed K σ hK Q.1 hQ, hD ▸ hQ.restrictNormal (M := D)⟩

/-- The field and density part of the prime selection argument. After any finite
exclusions and density-one tests there is a positive-density set of unramified
primes, each with a chosen prime above it realizing the prescribed representative.
Its contraction to `K` has degree one and its contraction to `D` has CM Frobenius. -/
theorem cm_prime_selection (K D : IntermediateField ℚ Ω) [Normal ℚ D] [IsCMField D]
    (hr : IsTotallyReal ↥(K ⊓ D : IntermediateField ℚ Ω))
    (A : Set (HeightOneSpectrum (𝓞 ℚ))) (hA : NumberField.Set.HasDirichletDensity A 1)
    (T : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    ∃ (σ : Gal(Ω/ℚ)) (S : Set (HeightOneSpectrum (𝓞 ℚ))) (δ : ℝ),
      (∀ x : K, σ x = x) ∧
      σ.restrictNormal D = (IsCMField.complexConj D).restrictScalars ℚ ∧
      S ⊆ A \ (T : Set _) ∧ 0 < δ ∧ NumberField.Set.HasDirichletDensity S δ ∧ S.Infinite ∧
      ∀ p ∈ S, ∃ Q : p.asIdeal.primesOver (𝓞 Ω),
        Algebra.IsUnramifiedAt (𝓞 ℚ) Q.1 ∧ IsArithFrobAt (𝓞 ℚ) σ Q.1 ∧
        (Q.1.under (𝓞 K)).inertiaDeg (𝓞 ℚ) = 1 ∧
        IsArithFrobAt (𝓞 ℚ) ((IsCMField.complexConj D).restrictScalars ℚ) (Q.1.under (𝓞 D)) := by
  obtain ⟨σ, hK, hD, hpos, _, _, hw⟩ := cm_prime_supply K D hr T
  have hd := density_filtered σ A hA T
  exact ⟨σ, _, _, hK, hD, fun _ hp => ⟨hp.1.2, hp.2⟩, hpos, hd, hd.infinite hpos.ne',
    fun p hp => hw p ⟨hp.1.1, hp.2⟩⟩

end Rank2CMPurityTauCeti
