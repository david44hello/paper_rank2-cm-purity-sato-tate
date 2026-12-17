-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Rank2CMPurityTauCeti.ChebotarevCMPrimeSupply
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Projective traces on the finite residual quotient (Lemma 2.1(iii))

We use arithmetic Frobenius for the number-field density theorem and its inverse
for the representation. Good-prime compatibility is an explicit input at just one
representative of each observed Frobenius class. No model of the representation
over the prime field is required.
-/

public section
open NumberField NumberField.Chebotarev
open IsDedekindDomain (HeightOneSpectrum)
open scoped NumberField
namespace Rank2CMPurityTauCeti

/-- The projective trace is independent of the chosen Frobenius representative. -/
theorem conjugate_trace_ratio {k : Type*} [Field k] (A B : GL (Fin 2) k) (h : IsConj A B) :
    A.val.trace ^ 2 / A.val.det = B.val.trace ^ 2 / B.val.det := by
  have hd : A.val.det = B.val.det :=
    congrArg Units.val (isConj_iff_eq.mp (Matrix.GeneralLinearGroup.det.map_isConj h))
  have ht : A.val.trace = B.val.trace := by
    obtain ⟨u, rfl⟩ := isConj_iff.mp h
    exact (Matrix.trace_units_conj u A.val).symm
  rw [hd, ht]

/-- Transfer from compatible good Frobenius polynomials to all elements of
a finite Galois quotient, including the image of every inertia subgroup.
The coefficient prime `Q` has the Frobenius supplied by `cm_prime_supply`. -/
theorem residual_projective_transfer {Ω : Type*} [Field Ω] [NumberField Ω]
    (K : IntermediateField ℚ Ω) (σ : Gal(Ω/ℚ)) (hσ : ∀ x : K, σ x = x)
    (Q : Ideal (𝓞 Ω)) (hQ : IsArithFrobAt (𝓞 ℚ) σ Q)
    {p : ℕ} [Fact p.Prime] (hp : Nat.card (𝓞 ℚ ⧸ Q.under (𝓞 ℚ)) = p)
    {k : Type*} [Field k] [CharP k p] (red : 𝓞 Ω →+* k) (hr : ∀ z ∈ Q, red z = 0)
    {F L : Type*} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L] (ρ : Gal(L/F) →* GL (Fin 2) k)
    (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hgood : ∀ v ∉ T, ∀ C, v ∈ frobeniusPrimeSet F L C →
      ∃ g : Gal(L/F), ConjClasses.mk g = C ∧
      ∃ a b : 𝓞 Ω, red b ≠ 0 ∧ (a : Ω) / (b : Ω) ∈ K ∧
        (ρ g⁻¹).val.trace ^ 2 / (ρ g⁻¹).val.det = red a / red b) :
    ∀ g : Gal(L/F), (ρ g).val.trace ^ 2 / (ρ g).val.det ∈ (⊥ : Subfield k) := by
  intro g
  obtain ⟨v, hv, hT⟩ := (infinite_frobeniusPrimeSet F L (ConjClasses.mk g⁻¹)).exists_notMem_finset T
  obtain ⟨u, hu, a, b, hb, hab, he⟩ := hgood v hT _ hv
  obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hu)
  have hconj : IsConj u⁻¹ g := by
    refine isConj_iff.mpr ⟨c, ?_⟩
    rw [← conj_inv, hc, inv_inv]
  rw [← conjugate_trace_ratio _ _ (ρ.map_isConj hconj), he,
    Subfield.mem_bot_iff_pow_eq_self k p, ← hp]
  exact reduction_fixed K σ hσ Q hQ red hr a b hb hab

/-- The Frobenius equation used in the signed-digit argument follows when the
two eigenvalues have the prescribed trace and determinant. -/
theorem residual_ratio_equation {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (A : GL (Fin 2) k) (h : A.val.trace ^ 2 / A.val.det ∈ (⊥ : Subfield k))
    (α β : k) (ht : A.val.trace = α + β) (hd : A.val.det = α * β) :
    (α / β + 2 + (α / β)⁻¹) ^ p = α / β + 2 + (α / β)⁻¹ := by
  have hn : α * β ≠ 0 := hd ▸ Matrix.GeneralLinearGroup.det_ne_zero A
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
  have he : α / β + 2 + (α / β)⁻¹ = (α + β)^2 / (α * β) := by
    rw [inv_div]
    field_simp
    ring
  rw [he, ← ht, ← hd]
  exact (Subfield.mem_bot_iff_pow_eq_self k p).mp h

end Rank2CMPurityTauCeti
