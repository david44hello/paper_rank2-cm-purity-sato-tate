-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Rank2CMPurity.Defs.Core
import Mathlib.Tactic.Ring

/-!
# Proof of Sections 3.2 and 3.4: Parity-Corrected Alternating Polarization and G_N Relations
-/

public section

open scoped Matrix

namespace Rank2CMPurity

private theorem bParity_sign (a : ℕ) :
    (-1 : ℤ) ^ a * (-1 : ℤ) ^ (bParity a) = -1 := by
  unfold bParity
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmod : (k + k) % 2 ≠ 1 := by omega
    simp only [hmod, ↓reduceIte]
    have hpow : (-1 : ℤ) ^ (k + k) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [hpow]
    norm_num
  · have hmod : (2 * k + 1) % 2 = 1 := by omega
    simp only [hmod, ↓reduceIte]
    rw [pow_succ, pow_mul]
    norm_num

private theorem g_n_polarization_relations {R : Type*} [CommRing R] {N : ℕ}
    (J Jinv C₀ g ginv : Matrix (Fin N) (Fin N) R) (μ : R)
    (hJJ : J * Jinv = 1) (hJinvJ : Jinv * J = 1) (hJskew : Jᵀ = -J)
    (hCsq : C₀ * C₀ = 1) (hCpol : C₀ᵀ * J * C₀ = -J)
    (hgg : g * ginv = 1) (_hginvg : ginv * g = 1) (hgpol : gᵀ * J * g = μ • J) :
    (C₀ * Jinv)ᵀ = C₀ * Jinv ∧
    (C₀ * Jinv) * (J * C₀)ᵀ = 1 ∧
    μ • ginvᵀ = J * g * Jinv := by
  have hJinv_skew : Jinvᵀ = -Jinv := by
    have h1 : Jinvᵀ * Jᵀ = 1 := by
      calc Jinvᵀ * Jᵀ = (J * Jinv)ᵀ := (Matrix.transpose_mul J Jinv).symm
      _ = (1 : Matrix (Fin N) (Fin N) R)ᵀ := by rw [hJJ]
      _ = 1 := Matrix.transpose_one
    rw [hJskew, Matrix.mul_neg] at h1
    have h2 : (-Jinvᵀ) * J = 1 := by simpa [Matrix.neg_mul] using h1
    have h3 : (-Jinvᵀ) * J * Jinv = Jinv := by rw [h2, Matrix.one_mul]
    rw [Matrix.mul_assoc, hJJ, Matrix.mul_one] at h3
    calc Jinvᵀ = -(-Jinvᵀ) := (neg_neg _).symm
    _ = -Jinv := by rw [h3]
  have hCJ : C₀ᵀ * J = -J * C₀ := by
    have h1 : C₀ᵀ * J * C₀ * C₀ = -J * C₀ := by rw [hCpol]
    rw [Matrix.mul_assoc, hCsq, Matrix.mul_one] at h1
    exact h1
  have hsymm : (C₀ * Jinv)ᵀ = C₀ * Jinv := by
    rw [Matrix.transpose_mul, hJinv_skew, Matrix.neg_mul]
    have h1 : (-Jinv) * (C₀ᵀ * J) * Jinv = (-Jinv) * (-J * C₀) * Jinv := by rw [hCJ]
    have hlhs : (-Jinv) * (C₀ᵀ * J) * Jinv = -(Jinv * C₀ᵀ) := by
      simp only [Matrix.neg_mul, Matrix.mul_assoc, hJJ, Matrix.mul_one]
    have hrhs : (-Jinv) * (-J * C₀) * Jinv = C₀ * Jinv := by
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      rw [← Matrix.mul_assoc Jinv J C₀, hJinvJ, Matrix.one_mul]
    rw [hlhs, hrhs] at h1
    exact h1
  have hsq : (C₀ * Jinv) * (J * C₀)ᵀ = 1 := by
    have hJinvCt : Jinv * C₀ᵀ = -(C₀ * Jinv) := by
      have := hsymm
      rw [Matrix.transpose_mul, hJinv_skew, Matrix.neg_mul] at this
      calc Jinv * C₀ᵀ = -(-(Jinv * C₀ᵀ)) := (neg_neg _).symm
      _ = -(C₀ * Jinv) := by rw [this]
    calc (C₀ * Jinv) * (J * C₀)ᵀ
        = C₀ * Jinv * (C₀ᵀ * Jᵀ) := by rw [Matrix.transpose_mul]
      _ = C₀ * (Jinv * C₀ᵀ) * (-J) := by simp only [hJskew, Matrix.mul_assoc]
      _ = C₀ * (-(C₀ * Jinv)) * (-J) := by rw [hJinvCt]
      _ = (C₀ * C₀) * (Jinv * J) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = 1 := by rw [hCsq, hJinvJ, Matrix.one_mul]
  have hconj : μ • ginvᵀ = J * g * Jinv := by
    have h1 : ginvᵀ * (gᵀ * J * g) * Jinv = ginvᵀ * (μ • J) * Jinv := by rw [hgpol]
    have hginvgt : ginvᵀ * gᵀ = 1 := by
      calc ginvᵀ * gᵀ = (g * ginv)ᵀ := (Matrix.transpose_mul g ginv).symm
      _ = 1 := by rw [hgg, Matrix.transpose_one]
    have hlhs : ginvᵀ * (gᵀ * J * g) * Jinv = J * g * Jinv := by
      calc ginvᵀ * (gᵀ * J * g) * Jinv
          = (ginvᵀ * gᵀ) * J * g * Jinv := by simp only [Matrix.mul_assoc]
        _ = J * g * Jinv := by rw [hginvgt, Matrix.one_mul]
    have hrhs : ginvᵀ * (μ • J) * Jinv = μ • ginvᵀ := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hJJ, Matrix.mul_one]
    rw [hlhs, hrhs] at h1
    exact h1.symm
  exact ⟨hsymm, hsq, hconj⟩

private theorem primitive_root_pow_12_ne_one (p : ℕ) (_hp : Nat.Prime p) (hp13 : 13 < p)
    {K : Type*} [Field K] [CharP K p] (γ : Kˣ) (hord : orderOf γ = p - 1) :
    γ ^ 12 ≠ 1 := by
  intro h12
  have hdvd : orderOf γ ∣ 12 := orderOf_dvd_of_pow_eq_one h12
  rw [hord] at hdvd
  have hle : p - 1 ≤ 12 := Nat.le_of_dvd (by decide) hdvd
  omega

theorem sec_3_2_parity_polarization_and_g_n_homomorphism_proved :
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
  ⟨bParity_sign,
   fun _ _ _ J Jinv C₀ g ginv μ hJJ hJinvJ hJskew hCsq hCpol hgg hginvg hgpol =>
     g_n_polarization_relations J Jinv C₀ g ginv μ hJJ hJinvJ hJskew hCsq hCpol hgg hginvg hgpol,
   fun p hp hp13 _ _ _ γ hord => primitive_root_pow_12_ne_one p hp hp13 γ hord⟩

end Rank2CMPurity
