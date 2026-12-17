-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Rank2CMPurity.Defs.Core
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma

/-! The index, the finite Bruhat incidence problem and string counts in §§6.3–6.4. -/

public section
open Finset
namespace Rank2CMPurity

private theorem index_mod {p q : ℕ} (hq : q ≡ 1 [MOD p]) (j : ℕ) :
    parahoricIndex q j ≡ j.factorial [MOD p] := by
  induction j with
  | zero => simp [parahoricIndex, Nat.ModEq.refl]
  | succ j ih =>
    have hs : ∑ r ∈ range (j+1), q^r ≡ j+1 [MOD p] := by
      have h := Nat.ModEq.sum (s := range (j+1)) (f := fun r => q^r)
        (g := fun _ => 1) (fun r _ => by simpa using hq.pow r)
      simpa using h
    simp only [parahoricIndex, prod_range_succ, Nat.factorial_succ] at ih ⊢
    rw [Nat.mul_comm (j+1)]
    exact ih.mul hs

/-- Reserve one spot in each of `j` distinct rows. A bijection from the remaining
columns to all remaining row spots assigns the singleton columns. -/
private theorem bruhat_matrix {m N j : ℕ} (b : Fin m → ℕ)
    (hb : ∀ r, 1 ≤ b r) (hN : ∑ r, b r = N) (hj : j ≤ m) :
    ∃ A : Fin m → Fin (N-j+1) → ℕ, (∀ r c, A r c ≤ 1) ∧
      (∀ r, ∑ c, A r c = b r) ∧
      (∀ c : Fin (N-j+1), ∑ r, A r c = if c.val = 0 then j else 1) := by
  obtain ⟨S, _, hS⟩ := exists_subset_card_eq
    (show j ≤ (univ : Finset (Fin m)).card by simpa using hj)
  let first := fun r : Fin m => if r ∈ S then 1 else 0
  have hfirst : ∑ r, first r = j := by simp [first, hS]
  let rest := fun r => b r - first r
  have hrow (r) : first r + rest r = b r := by
    apply Nat.add_sub_of_le
    have := hb r
    unfold first
    split <;> omega
  have hc : ∑ r, rest r = N-j := by
    have h : ∑ r, (first r + rest r) = N := by simpa only [hrow] using hN
    rw [sum_add_distrib, hfirst] at h
    omega
  let e : Fin (N-j) ≃ (Σ r : Fin m, Fin (rest r)) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma, hc])
  let A (r : Fin m) : Fin (N-j+1) → ℕ :=
    Fin.cases (first r) (fun c => if (e c).1 = r then 1 else 0)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro r c
    cases c using Fin.cases <;> simp [A, first] <;> split <;> omega
  · intro r
    have h : (∑ c : Fin (N-j), if (e c).1 = r then 1 else 0) = rest r := by
      rw [Equiv.sum_comp e (fun (z : Σ i : Fin m, Fin (rest i)) =>
        if z.1 = r then (1 : ℕ) else 0), Fintype.sum_sigma]
      rw [sum_eq_single r]
      · simp
      · intro i _ hi; simp [hi]
      · simp
    rw [Fin.sum_univ_succ]
    simpa only [A, Fin.cases_zero, Fin.cases_succ, h] using hrow r
  · intro c
    cases c using Fin.cases with
    | zero => simpa [A] using hfirst
    | succ c => simp [A]

private theorem length_le_mass (l : List ℕ) (h : ∀ x ∈ l, 1 ≤ x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    specialize ih h.2
    rw [List.length_cons, List.sum_cons]
    omega

private theorem all_singletons (l : List ℕ) (h : ∀ x ∈ l, 1 ≤ x) (hl : l.length = l.sum) :
    ∀ x ∈ l, x = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h ⊢
    have := length_le_mass l h.2
    rw [List.length_cons, List.sum_cons] at hl
    exact ⟨by omega, ih h.2 (by omega)⟩

/-- The parahoric criterion and the count of the surviving strings. -/
theorem sec_6_3_6_4_parahoric_index_bruhat_and_string_count_proved :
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
      (∀ x ∈ L, 1 ≤ x) → L.sum = n → L.length = n → ∀ x ∈ L, x = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p q j hp hq hj
    have he := index_mod hq j
    refine ⟨he, fun hd => hj.not_ge (hp.dvd_factorial.mp ?_)⟩
    exact Nat.modEq_zero_iff_dvd.mp (he.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  · intro m N j b hb hN _ _
    refine ⟨?_, bruhat_matrix b hb hN⟩
    rintro ⟨A, hA, _, hc⟩
    have h := sum_le_sum (s := univ) (fun r _ => hA r 0)
    simpa [hc] using h
  · rintro lam mu ⟨_, _, _, hμ, ht, hd⟩
    specialize hd lam.length
    rw [List.take_length, ht] at hd
    have hm := length_le_mass (mu.drop lam.length)
      (fun x hx => hμ x (List.mem_of_mem_drop hx))
    have he := congrArg List.sum (List.take_append_drop lam.length mu)
    rw [List.sum_append] at he
    rw [List.length_drop] at hm
    omega
  · intro ι _ kAut kGal h htot r
    exact (sum_eq_sum_iff_of_le (s := univ) (fun i _ => h i)).mp
      (le_antisymm (sum_le_sum fun i _ => h i) htot) r (mem_univ _)
  · intro n L h hs hl
    exact all_singletons L h (hl.trans hs.symm)

end Rank2CMPurity
