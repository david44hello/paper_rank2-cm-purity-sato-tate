-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Rank2CMPurity.Defs.Core
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Proof of Sections 8.1 and 8.3: Brauer Positivity and Trace-Zero Adjoint Reality Descent
-/

public section

open scoped BigOperators

namespace Rank2CMPurity

private theorem brauer_positivity {S : Type*} (dim : S → ℕ) (hdim : ∀ s, 0 < dim s)
    (C : S →₀ ℤ)
    (hnorm : C.sum (fun _ c => c ^ 2) = 1)
    (hdimC : C.sum (fun s c => c * (dim s : ℤ)) = 2) :
    ∃! s₀ : S, C = Finsupp.single s₀ 1 ∧ dim s₀ = 2 := by
  have hsum_ge_card : (C.support.card : ℤ) ≤ ∑ s ∈ C.support, C s ^ 2 := by
    calc (C.support.card : ℤ) = ∑ _s ∈ C.support, (1 : ℤ) := by simp
    _ ≤ ∑ s ∈ C.support, C s ^ 2 := by
      apply Finset.sum_le_sum
      intro s hs
      have hne : C s ≠ 0 := Finsupp.mem_support_iff.mp hs
      have habs : 1 ≤ |C s| := Int.one_le_abs hne
      nlinarith [sq_abs (C s)]
  have hnorm' : ∑ s ∈ C.support, C s ^ 2 = 1 := hnorm
  have hcard_le : C.support.card ≤ 1 := by omega
  have hne_empty : C.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at hnorm'
    simp at hnorm'
  have hcard_eq : C.support.card = 1 := le_antisymm hcard_le (Finset.one_le_card.mpr hne_empty)
  rcases Finset.card_eq_one.mp hcard_eq with ⟨s₀, hs₀⟩
  have hCeq : C = Finsupp.single s₀ (C s₀) := by
    ext s
    by_cases hs : s = s₀
    · subst hs; simp
    · have hnot : s ∉ C.support := by rw [hs₀]; simp [hs]
      rw [Finsupp.notMem_support_iff.mp hnot]
      simp [hs]
  have hsq : C s₀ ^ 2 = 1 := by
    rw [hs₀, Finset.sum_singleton] at hnorm'
    exact hnorm'
  have hdim_eq : C s₀ * (dim s₀ : ℤ) = 2 := by
    have hdimC' : ∑ s ∈ C.support, C s * (dim s : ℤ) = 2 := hdimC
    rw [hs₀, Finset.sum_singleton] at hdimC'
    exact hdimC'
  have hc_pos_or_neg : C s₀ = 1 ∨ C s₀ = -1 := sq_eq_one_iff.mp hsq
  have hc1 : C s₀ = 1 := by
    rcases hc_pos_or_neg with h | h
    · exact h
    · exfalso
      have hdpos : (0 : ℤ) < (dim s₀ : ℤ) := Nat.cast_pos.mpr (hdim s₀)
      rw [h] at hdim_eq
      linarith
  have hd2 : dim s₀ = 2 := by
    rw [hc1, one_mul] at hdim_eq
    exact Int.ofNat.inj hdim_eq
  refine ⟨s₀, ⟨by rwa [hc1] at hCeq, hd2⟩, ?_⟩
  intro s₁ ⟨hC₁, _⟩
  have heq : Finsupp.single s₁ (1 : ℤ) = Finsupp.single s₀ (1 : ℤ) := by
    rw [← hC₁, hCeq, hc1]
  have hval := congrArg (fun f : S →₀ ℤ => f s₁) heq
  simp only [Finsupp.single_eq_same] at hval
  by_contra hne
  rw [Finsupp.single_eq_of_ne hne] at hval
  exact one_ne_zero hval

private theorem adjoint_twist_collapse {G : Type*} [Group G] {R : Type*} [CommMonoid R]
    (χ : G →* R) (h3 : ∀ g, χ g ^ 3 = 1) (h2 : ∀ g, χ g ^ 2 = 1) (g : G) :
    χ g = 1 := by
  calc χ g = χ g * 1 := (mul_one _).symm
  _ = χ g * χ g ^ 2 := by rw [h2 g]
  _ = χ g ^ 3 := by rw [← pow_succ']
  _ = 1 := h3 g

private theorem projTrace_inv_and_ad0 (α β : ℂ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    projTrace α⁻¹ β⁻¹ = projTrace α β ∧
    α / β + 1 + β / α = projTrace α β - 1 ∧
    ((projTrace α β).im = 0 ↔
      projTrace (starRingEnd ℂ α) (starRingEnd ℂ β) = projTrace α β) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold projTrace
    field_simp [hα, hβ]
    ring
  · unfold projTrace
    field_simp [hα, hβ]
    ring
  · have hconj : projTrace (starRingEnd ℂ α) (starRingEnd ℂ β) =
        starRingEnd ℂ (projTrace α β) := by
      unfold projTrace
      simp [map_div₀, map_pow, map_add, map_mul]
    rw [hconj, Complex.conj_eq_iff_im]

theorem sec_8_brauer_positivity_and_adjoint_reality_descent_proved :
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
  ⟨fun _ dim hdim C hnorm hdimC => brauer_positivity dim hdim C hnorm hdimC,
   fun _ _ _ _ χ h3 h2 g => adjoint_twist_collapse χ h3 h2 g,
   projTrace_inv_and_ad0⟩

end Rank2CMPurity
