-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Rank2CMPurity.Defs.Core
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Proof of Section 7.1 and Section 5: Deligne–Langlands Power-Limit Purity and Weight Identities
-/

public section

open scoped BigOperators

namespace Rank2CMPurity

private theorem bounded_pow_implies_le_one {u B : ℝ} (_hu0 : 0 ≤ u)
    (hb : ∀ a : ℕ, 1 ≤ a → u ^ a ≤ B) : u ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have htend := tendsto_pow_atTop_atTop_of_one_lt hgt
  rw [Filter.tendsto_atTop_atTop] at htend
  rcases htend (B + 1) with ⟨N, hN⟩
  have h1 := hN (max N 1) (le_max_left N 1)
  have h2 := hb (max N 1) (le_max_right N 1)
  linarith

private theorem power_limit_purity (q : ℝ) (w : ℤ) (α β : ℂ) (hq1 : 1 < q)
    (hprod : ‖α * β‖ = q ^ (w : ℝ))
    (hbound : ∀ a : ℕ, 1 ≤ a → ∃ f : ℕ, 1 ≤ f ∧ ∀ i : ℕ, i ≤ a →
      ‖((α * ((q ^ (-(w : ℝ) / 2) : ℝ) : ℂ)) ^ (a - i) *
        (β * ((q ^ (-(w : ℝ) / 2) : ℝ) : ℂ)) ^ i) ^ f‖ ≤ q ^ ((f : ℝ) / 2)) :
    ‖α‖ = q ^ ((w : ℝ) / 2) ∧ ‖β‖ = q ^ ((w : ℝ) / 2) := by
  have hq0 : 0 < q := by linarith
  set s : ℝ := q ^ (-(w : ℝ) / 2)
  set t : ℝ := q ^ ((w : ℝ) / 2)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hq0 _
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hq0 _
  have hst : s * t = 1 := by
    simp only [s, t]
    rw [← Real.rpow_add hq0]
    have : -(w : ℝ) / 2 + (w : ℝ) / 2 = 0 := by ring
    rw [this, Real.rpow_zero]
  have htt : t * t = q ^ (w : ℝ) := by
    simp only [t]
    rw [← Real.rpow_add hq0]
    have : (w : ℝ) / 2 + (w : ℝ) / 2 = (w : ℝ) := by ring
    rw [this]
  set u : ℝ := ‖α‖ * s
  set v : ℝ := ‖β‖ * s
  have hu0 : 0 ≤ u := mul_nonneg (norm_nonneg α) hs_pos.le
  have hv0 : 0 ≤ v := mul_nonneg (norm_nonneg β) hs_pos.le
  have huv : u * v = 1 := by
    have hmul : u * v = ‖α * β‖ * (s * s) := by
      simp only [u, v, norm_mul]; ring
    rw [hmul, hprod, ← htt]
    have : t * t * (s * s) = (s * t) * (s * t) := by ring
    rw [this, hst, one_mul]
  have hu_pow : ∀ a : ℕ, 1 ≤ a → u ^ a ≤ q ^ ((1 : ℝ) / 2) := by
    intro a ha
    rcases hbound a ha with ⟨f, hf1, hfi⟩
    have h0 := hfi 0 (Nat.zero_le a)
    simp only [Nat.sub_zero, pow_zero, mul_one, norm_pow, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs_pos] at h0
    have hqpow : q ^ ((f : ℝ) / 2) = (q ^ ((1 : ℝ) / 2)) ^ f := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
      congr 1; ring
    rw [hqpow] at h0
    exact le_of_pow_le_pow_left₀ (by omega) (Real.rpow_nonneg hq0.le _) h0
  have hv_pow : ∀ a : ℕ, 1 ≤ a → v ^ a ≤ q ^ ((1 : ℝ) / 2) := by
    intro a ha
    rcases hbound a ha with ⟨f, hf1, hfi⟩
    have ha' := hfi a (le_refl a)
    simp only [Nat.sub_self, pow_zero, one_mul, norm_pow, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs_pos] at ha'
    have hqpow : q ^ ((f : ℝ) / 2) = (q ^ ((1 : ℝ) / 2)) ^ f := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
      congr 1; ring
    rw [hqpow] at ha'
    exact le_of_pow_le_pow_left₀ (by omega) (Real.rpow_nonneg hq0.le _) ha'
  have hu_le : u ≤ 1 := bounded_pow_implies_le_one hu0 hu_pow
  have hv_le : v ≤ 1 := bounded_pow_implies_le_one hv0 hv_pow
  have hu_eq : u = 1 := by nlinarith
  have hv_eq : v = 1 := by nlinarith
  constructor
  · calc ‖α‖ = ‖α‖ * (s * t) := by rw [hst, mul_one]
    _ = u * t := by simp only [u]; ring
    _ = t := by rw [hu_eq, one_mul]
  · calc ‖β‖ = ‖β‖ * (s * t) := by rw [hst, mul_one]
    _ = v * t := by simp only [v]; ring
    _ = t := by rw [hv_eq, one_mul]

private theorem sym_label_sum_formula (a : ℕ) (h m : ℤ) :
    2 * ∑ i ∈ Finset.range (a + 1), ((a : ℤ) * h + (i : ℤ) * m) =
      ((a + 1 : ℕ) : ℤ) * (a : ℤ) * (2 * h + m) := by
  have hsum_i : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range n, (i : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.sum_mul,
    mul_add, ← mul_assoc, hsum_i (a + 1)]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem sec_7_1_deligne_langlands_power_limit_purity_proved :
    (∀ (q : ℝ) (w : ℤ) (α β : ℂ), 1 < q → ‖α * β‖ = q ^ (w : ℝ) →
      (∀ a : ℕ, 1 ≤ a → ∃ f : ℕ, 1 ≤ f ∧ ∀ i : ℕ, i ≤ a →
        ‖((α * ((q ^ (-(w : ℝ) / 2) : ℝ) : ℂ)) ^ (a - i) *
          (β * ((q ^ (-(w : ℝ) / 2) : ℝ) : ℂ)) ^ i) ^ f‖ ≤ q ^ ((f : ℝ) / 2)) →
      ‖α‖ = q ^ ((w : ℝ) / 2) ∧ ‖β‖ = q ^ ((w : ℝ) / 2)) ∧
    (∀ e N : ℚ, (e - N) / 2 + (1 - e) / 2 = (1 - N) / 2) ∧
    (∀ (a : ℕ) (h m : ℤ),
      2 * ∑ i ∈ Finset.range (a + 1), ((a : ℤ) * h + (i : ℤ) * m) =
        ((a + 1 : ℕ) : ℤ) * (a : ℤ) * (2 * h + m)) :=
  ⟨power_limit_purity, fun e N => by ring, sym_label_sum_formula⟩

end Rank2CMPurity
