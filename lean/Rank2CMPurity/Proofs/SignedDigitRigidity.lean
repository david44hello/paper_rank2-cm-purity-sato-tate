-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Rank2CMPurity.Defs.Core
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Signed tame exponents in rank two, as in Lemma 2.2. -/

open Finset
public section
namespace Rank2CMPurity

private theorem exponent_succ (p f : ℕ) (d : ℕ → ℤ) :
    signedDigitSum p (f+1) d = d 0 + p * signedDigitSum p f (fun j => d (j+1)) := by
  unfold signedDigitSum
  rw [sum_range_succ', mul_sum, add_comm]
  simp only [pow_zero, mul_one, pow_succ]
  congr 1
  exact sum_congr rfl (fun _ _ => by ring)

private theorem small_dvd {m z : ℤ} (hm : 0 < m) (hz : |z| < m) (hd : m ∣ z) :
    z = 0 := by
  rw [abs_lt] at hz
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  omega

/-- Strictness of the size bound rules out both nonzero multiples of the modulus
and any nonzero leading digit in an expansion of zero. -/
private theorem zero_of_exponent_dvd {p f : ℕ} (hp : 1 < p) (hf : 0 < f)
    {d : ℕ → ℤ} (hb : ∀ j < f, |d j| < (p : ℤ) - 1)
    (hd : ((p : ℤ)^f - 1) ∣ signedDigitSum p f d) : ∀ j < f, d j = 0 := by
  have hpos : 0 < (p : ℤ) := by omega
  have bound : ∀ (n : ℕ) (a : ℕ → ℤ), (∀ j < n, |a j| < (p : ℤ) - 1) →
      |signedDigitSum p n a| ≤ (p : ℤ)^n - 1 ∧
      (0 < n → |signedDigitSum p n a| < (p : ℤ)^n - 1) := by
    intro n
    induction n with
    | zero => simp [signedDigitSum]
    | succ n ih =>
      intro a ha
      have htail := (ih (fun j => a (j+1)) (fun j hj => ha (j+1) (by omega))).1
      have head := ha 0 (by omega)
      rw [exponent_succ, pow_succ]
      have h := abs_add_le (a 0) ((p : ℤ) * signedDigitSum p n (fun j => a (j+1)))
      rw [abs_mul, abs_of_pos hpos] at h
      have key := mul_le_mul_of_nonneg_left htail hpos.le
      constructor
      · linarith
      · intro _
        linarith
  have hlt := (bound f d hb).2 hf
  have he := small_dvd (lt_of_le_of_lt (abs_nonneg _) hlt) hlt hd
  clear hd hlt hf
  induction f generalizing d with
  | zero => simp
  | succ n ih =>
    rw [exponent_succ] at he
    have div : (p : ℤ) ∣ d 0 := ⟨-signedDigitSum p n (fun j => d (j+1)), by linarith⟩
    have hzero := small_dvd hpos (by have := hb 0 (by omega); omega) div
    rw [hzero, zero_add] at he
    intro j hj
    cases j with
    | zero => exact hzero
    | succ j =>
      exact ih (d := fun k => d (k+1)) (fun k hk => hb (k+1) (by omega))
        ((mul_eq_zero.mp he).resolve_left hpos.ne') j (by omega)

private theorem rotate_exponent (p : ℕ) {f : ℕ} (hf : 0 < f) (d : ℕ → ℤ) :
    signedDigitSum p f (fun j => d (prevIdx f j)) =
      (p : ℤ) * signedDigitSum p f d - ((p : ℤ)^f - 1) * d (f-1) := by
  obtain _ | f := f
  · omega
  rw [exponent_succ]
  simp only [prevIdx, ite_true, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  unfold signedDigitSum
  rw [sum_range_succ, pow_succ]
  ring

/-- A *single* sign controls all positions of the cycle. -/
private theorem signed_rotation {p f C : ℕ} (hp : 2*C+1 < p) (hf : 0 < f)
    {d : ℕ → ℤ} (hb : ∀ j < f, |d j| ≤ C) {ε : ℤ} (hs : ε = 1 ∨ ε = -1)
    (hd : ((p : ℤ)^f - 1) ∣ (p : ℤ) * signedDigitSum p f d - ε * signedDigitSum p f d) :
    ∀ j < f, d (prevIdx f j) = ε * d j := by
  let a := fun j => d (prevIdx f j) - ε * d j
  have hbound : ∀ j < f, |a j| < (p : ℤ) - 1 := by
    intro j hj
    have hr := hb (prevIdx f j) (by unfold prevIdx; split <;> omega)
    have hj' := hb j hj
    rw [abs_le] at hr hj'
    dsimp [a]
    rw [abs_lt]
    rcases hs with rfl | rfl <;> simp only [one_mul, neg_mul] <;> omega
  have he : signedDigitSum p f a = signedDigitSum p f (fun j => d (prevIdx f j)) - ε * signedDigitSum p f d := by
    simp only [a, signedDigitSum, sub_mul, mul_assoc, sum_sub_distrib, mul_sum]
  have hd' : ((p : ℤ)^f - 1) ∣ signedDigitSum p f a := by
    rw [he, rotate_exponent p hf, sub_right_comm]
    exact dvd_sub hd (dvd_mul_right _ _)
  exact fun j hj => sub_eq_zero.mp (zero_of_exponent_dvd (by omega) hf hbound hd' j hj)

/-- Frobenius on the unordered pair of eigenvalue ratios is a single permutation. -/
private theorem trace_frobenius {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (x : K) (hx : x ≠ 0) (h : (x + 2 + x⁻¹)^p = x + 2 + x⁻¹) :
    x^p = x ∨ x^p = x⁻¹ := by
  change frobenius K p (x + 2 + x⁻¹) = _ at h
  rw [map_add, map_add, map_inv₀, map_ofNat, frobenius_def] at h
  have hxp := pow_ne_zero p hx
  have key : (x^p - x) * (x^p - x⁻¹) = 0 := by
    calc
      _ = x^p * ((x^p + 2 + (x^p)⁻¹) - (x + 2 + x⁻¹)) := by field_simp; ring
      _ = 0 := by rw [h, sub_self, mul_zero]
  exact (mul_eq_zero.mp key).imp sub_eq_zero.mp sub_eq_zero.mp

/-- The tame generator of order `p^f - 1` detects a common sign for the full cycle,
including the wraparound position. -/
private theorem tame_signed_digits {K : Type*} [Field K] {p f C : ℕ} [Fact p.Prime] [CharP K p]
    (hp : 2*C+1 < p) (hf : 0 < f) {d : ℕ → ℤ} (hb : ∀ j < f, |d j| ≤ C)
    (ζ : Kˣ) (hz : IsPrimitiveRoot ζ (p^f - 1))
    (x : Kˣ) (hx : x = ζ ^ signedDigitSum p f d)
    (ht : ((x : K) + 2 + (x : K)⁻¹)^p = (x : K) + 2 + (x : K)⁻¹) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ j < f, d (prevIdx f j) = ε * d j := by
  obtain ⟨ε, he, hx'⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ x^p = x^ε := by
    rcases trace_frobenius (x : K) x.ne_zero ht with h | h
    · exact ⟨1, Or.inl rfl, by rw [zpow_one]; exact Units.ext (by simpa using h)⟩
    · exact ⟨-1, Or.inr rfl, by rw [zpow_neg_one]; exact Units.ext (by simpa using h)⟩
  refine ⟨ε, he, signed_rotation hp hf hb he ?_⟩
  have hp' : 1 ≤ p^f := Nat.one_le_pow f p (by omega)
  have hcast : ((p^f - 1 : ℕ) : ℤ) = (p : ℤ)^f - 1 := by
    rw [Nat.cast_sub hp', Nat.cast_pow, Nat.cast_one]
  rw [← hcast, ← hz.zpow_eq_one_iff_dvd, zpow_sub, mul_comm (p : ℤ), mul_comm ε,
    zpow_mul, zpow_mul, ← hx, zpow_natCast, hx', mul_inv_cancel]

private theorem equal_gaps {d : ℕ → ℤ} {f : ℕ} {ε : ℤ} (he : ε = 1 ∨ ε = -1)
    (h : ∀ j < f, d (prevIdx f j) = ε * d j) : ∀ j < f, |d j| = |d 0| := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have hstep := h (j+1) hj
    simp [prevIdx] at hstep
    rw [← ih (by omega), hstep]
    rcases he with rfl | rfl <;> simp

/-- A single Frobenius sign controls all the gaps and the permutation matching
the conjugate monomial jumps with the dual jumps. -/
theorem lem_2_2_signed_digit_rigidity_and_dual_jumps_proved :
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
          (a : ℤ) * w - (((a - i : ℕ) : ℤ) * u j + (i : ℤ) * u' j))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p f C hp hf hC d hb K _ _ ζ hz x₀ ht
    let : Fact p.Prime := ⟨hp⟩
    have hζ := IsPrimitiveRoot.iff_orderOf.mpr hz
    let x := ζ ^ signedDigitSum p f d
    have hx : (x : K) = x₀ := by simp [x, x₀]
    rw [← hx] at ht
    obtain ⟨ε, he, hr⟩ := tame_signed_digits hC hf hb ζ hζ x rfl ht
    have hg := equal_gaps he hr
    refine ⟨⟨ε,he,hr⟩, fun j hj k hk => (hg j hj).trans (hg k hk).symm, ?_⟩
    rintro ⟨j, hj, hne⟩ hone
    have h1 : ζ ^ signedDigitSum p f d = 1 := Units.ext (hx.trans hone)
    have hdiv := (hζ.zpow_eq_one_iff_dvd _).mp h1
    rw [Nat.cast_sub (Nat.one_le_pow f p (by omega)), Nat.cast_pow, Nat.cast_one] at hdiv
    exact hne (zero_of_exponent_dvd (by omega) hf
      (fun i hi => by have := hb i hi; omega) hdiv j hj)
  · intro f hf u v W ε he ht hd
    have h0 := ht 0 hf
    have d0 := hd 0 hf
    obtain ⟨w, hw⟩ : ∃ w : ℤ, W = 2*w := by
      rcases he with rfl | rfl
      · exact ⟨u (prevIdx f 0) + v 0, by linarith⟩
      · exact ⟨u (prevIdx f 0) + u 0, by linarith⟩
    refine ⟨w, hw, fun j hj => ?_⟩
    specialize ht j hj
    specialize hd j hj
    constructor <;> intro hε <;> subst ε <;> constructor <;> linarith
  · intro p f B hp hf hB u v hu hv he j hj
    have hd := Int.modEq_iff_dvd.mp he
    rw [Nat.cast_sub (Nat.one_le_pow f p (by omega)), Nat.cast_pow, Nat.cast_one] at hd
    have hb : ∀ i < f, |v i - u i| < (p : ℤ) - 1 := by
      intro i hi
      rw [abs_lt]
      have := hu i hi
      have := hv i hi
      omega
    have hs : signedDigitSum p f (fun i => v i - u i) =
        signedDigitSum p f v - signedDigitSum p f u := by
      simp only [signedDigitSum, sub_mul, sum_sub_distrib]
    rw [← hs] at hd
    exact (sub_eq_zero.mp (zero_of_exponent_dvd hp hf hb hd j hj)).symm
  · intro a f u v w ε _ hp j hj i hi
    constructor
    · intro hε
      obtain ⟨h₁, h₂⟩ := (hp j hj).1 hε
      rw [h₁, h₂, Nat.cast_sub hi]
      ring
    · intro hε
      obtain ⟨h₁, h₂⟩ := (hp j hj).2 hε
      rw [h₁, h₂, Nat.cast_sub hi]
      ring

end Rank2CMPurity
