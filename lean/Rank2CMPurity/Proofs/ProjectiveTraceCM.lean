-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Rank2CMPurity.Defs.Core
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Proof of Lemma 2.1(i)–(ii): Projective Frobenius Traces and CM Galois Intersection
-/

public section

namespace Rank2CMPurity

private theorem projTrace_twist (α β c : ℂ) (hc : c ≠ 0) :
    projTrace (c * α) (c * β) = projTrace α β := by
  unfold projTrace
  by_cases hα : α = 0
  · subst hα; simp
  · by_cases hβ : β = 0
    · subst hβ; simp
    · field_simp [hc, hα, hβ]

private theorem projTrace_eq_ratio (α β : ℂ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    projTrace α β = 2 + α / β + β / α := by
  unfold projTrace
  field_simp [hα, hβ]
  ring

private theorem projTrace_unit_circle (α β : ℂ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hnorm : ‖α‖ = ‖β‖) :
    (projTrace α β).im = 0 ∧ 0 ≤ (projTrace α β).re ∧ (projTrace α β).re ≤ 4 := by
  rw [projTrace_eq_ratio α β hα hβ]
  set x : ℂ := α / β
  have hxnorm : ‖x‖ = 1 := by
    rw [norm_div, hnorm, div_self (norm_ne_zero_iff.mpr hβ)]
  have hnsq : Complex.normSq x = 1 := by
    rw [Complex.normSq_eq_norm_sq, hxnorm, one_pow]
  have hinv : β / α = x⁻¹ := by
    simp [x, inv_div]
  have hxinv : x⁻¹ = starRingEnd ℂ x := by
    rw [Complex.inv_def, hnsq]
    simp
  rw [hinv, hxinv]
  have hre_abs : |x.re| ≤ 1 := by
    calc |x.re| ≤ ‖x‖ := Complex.abs_re_le_norm x
    _ = 1 := hxnorm
  have hre_bounds := abs_le.mp hre_abs
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp; linarith
  · simp; linarith

private theorem ratio_im_zero_iff (x : ℂ) (hx : x ≠ 0) :
    (x + 2 + x⁻¹).im = 0 ↔ ‖x‖ = 1 ∨ x.im = 0 := by
  have hnsq_pos : 0 < Complex.normSq x := Complex.normSq_pos.mpr hx
  have him : (x + 2 + x⁻¹).im = x.im * (1 - (Complex.normSq x)⁻¹) := by
    simp [Complex.inv_im]
    ring
  rw [him, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · left
      have hinv1 : (Complex.normSq x)⁻¹ = 1 := by linarith
      have hnsq1 : Complex.normSq x = 1 := inv_eq_one.mp hinv1
      rw [Complex.normSq_eq_norm_sq] at hnsq1
      nlinarith [norm_nonneg x]
  · rintro (h | h)
    · right
      have hnsq1 : Complex.normSq x = 1 := by
        rw [Complex.normSq_eq_norm_sq, h, one_pow]
      rw [hnsq1]
      ring
    · exact Or.inl h

private theorem cm_galois_intersection {L : Type*} [Field L] (D K : Subfield L)
    (c : L ≃+* L)
    (_hcD : ∀ x ∈ D, c x ∈ D)
    (hcent : ∀ σ : L ≃+* L, (∀ x ∈ D, σ x ∈ D) → ∀ x ∈ D, c (σ x) = σ (c x))
    (hone : ∃ σ₀ : L ≃+* L, (∀ x ∈ D, σ₀ x ∈ D) ∧
      ∀ x ∈ K, σ₀ x ∈ D → c (σ₀ x) = σ₀ x)
    (σ : L ≃+* L) (hσD : ∀ x ∈ D, σ x ∈ D) (x : L) (hx : x ∈ K ⊓ D) :
    c (σ x) = σ x := by
  rcases hone with ⟨σ₀, hσ₀D, hσ₀fix⟩
  rcases hx with ⟨hxK, hxD⟩
  have h1 : c (σ₀ x) = σ₀ x := hσ₀fix x hxK (hσ₀D x hxD)
  have h2 : σ₀ (c x) = σ₀ x := by rw [← hcent σ₀ hσ₀D x hxD, h1]
  have hcx : c x = x := σ₀.injective h2
  rw [hcent σ hσD x hxD, hcx]

private theorem quad_intersection_criterion {L : Type*} [Field L] (F₀ K : Subfield L)
    (c : L ≃+* L)
    (hdeg : ∀ E : Subfield L, E ≤ F₀ → E = ⊥ ∨ E = F₀)
    (hc : ∃ y ∈ F₀, c y ≠ y) :
    (∀ x ∈ K ⊓ F₀, c x = x) ↔ ¬ (F₀ ≤ K) := by
  constructor
  · intro hfix hle
    rcases hc with ⟨y, hyF, hcy⟩
    exact hcy (hfix y ⟨hle hyF, hyF⟩)
  · intro hnotle x hx
    have hinf : K ⊓ F₀ = ⊥ ∨ K ⊓ F₀ = F₀ := hdeg (K ⊓ F₀) inf_le_right
    rcases hinf with hbot | heq
    · rw [hbot] at hx
      let fixSub : Subfield L :=
        { carrier := {z | c z = z}
          mul_mem' := fun {a b} ha hb => by
            change c a = a at ha; change c b = b at hb; change c (a * b) = a * b
            rw [map_mul, ha, hb]
          one_mem' := map_one c
          add_mem' := fun {a b} ha hb => by
            change c a = a at ha; change c b = b at hb; change c (a + b) = a + b
            rw [map_add, ha, hb]
          zero_mem' := map_zero c
          neg_mem' := fun {a} ha => by
            change c a = a at ha; change c (-a) = -a
            rw [map_neg, ha]
          inv_mem' := fun {a} ha => by
            change c a = a at ha; change c a⁻¹ = a⁻¹
            rw [map_inv₀, ha] }
      have hle_fix : (⊥ : Subfield L) ≤ fixSub := bot_le
      exact hle_fix hx
    · exfalso
      apply hnotle
      intro z hz
      have : z ∈ K ⊓ F₀ := by rwa [heq]
      exact this.1

theorem lem_2_1_projective_trace_and_cm_intersection_proved :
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
  ⟨projTrace_twist, projTrace_eq_ratio, projTrace_unit_circle, ratio_im_zero_iff,
   fun _ _ D K c hcD hcent hone σ hσD x hx => cm_galois_intersection D K c hcD hcent hone σ hσD x hx,
   fun _ _ F₀ K c hdeg hc => quad_intersection_criterion F₀ K c hdeg hc⟩

end Rank2CMPurity
