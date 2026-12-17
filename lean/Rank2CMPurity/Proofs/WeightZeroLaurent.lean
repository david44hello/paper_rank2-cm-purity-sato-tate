-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Rank2CMPurity.Defs.Core
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-! The shift construction and recovery of infinity labels, §§2.4 and 5. -/

open Finset
public section
namespace Rank2CMPurity

/-- Translation by a multiset of shifts, with all multiplicities retained. -/
private def shifts (s b : Multiset ℤ) : Multiset ℤ :=
  s.bind fun k => b.map (k + ·)

private def encode (b : Multiset ℤ) : AddMonoidAlgebra ℕ ℤ :=
  AddMonoidAlgebra.ofCoeff (Multiset.toFinsupp b)

private theorem encode_inj : Function.Injective encode :=
  AddMonoidAlgebra.ofCoeff_injective.comp Multiset.toFinsupp.injective

private theorem encode_cons (a : ℤ) (b : Multiset ℤ) :
    encode (a ::ₘ b) = AddMonoidAlgebra.single a 1 + encode b := by
  rw [← Multiset.singleton_add]
  simp only [encode, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton,
    AddMonoidAlgebra.ofCoeff_add, AddMonoidAlgebra.ofCoeff_single]

private theorem encode_translate (k : ℤ) (b : Multiset ℤ) :
    encode (b.map (k + ·)) = AddMonoidAlgebra.single k 1 * encode b := by
  induction b using Multiset.induction_on with
  | empty => simp [encode]
  | cons a b ih =>
    rw [Multiset.map_cons, encode_cons, ih, encode_cons, mul_add,
      AddMonoidAlgebra.single_mul_single, one_mul]

private theorem encode_shifts (s b : Multiset ℤ) :
    encode (shifts s b) = encode s * encode b := by
  induction s using Multiset.induction_on with
  | empty => simp [encode, shifts]
  | cons a s ih =>
    rw [encode_cons, add_mul, ← ih, ← encode_translate]
    simp [shifts, encode, AddMonoidAlgebra.ofCoeff_add]

/-- Laurent monomial cancellation with nonnegative integer coefficients. In
particular the shifts and the recovered labels may be negative or repeated. -/
private theorem shifts_cancel {s a b : Multiset ℤ} (hs : s ≠ 0)
    (he : shifts s a = shifts s b) : a = b := by
  have hn : encode s ≠ 0 := by
    intro h
    exact hs (encode_inj (h.trans (by simp [encode])))
  apply encode_inj
  exact mul_left_cancel₀ hn (by rw [← encode_shifts, ← encode_shifts, he])

private theorem card_shifts (s b : Multiset ℤ) : (shifts s b).card = s.card * b.card := by
  induction s using Multiset.induction_on with
  | empty => simp [shifts]
  | cons a s ih =>
    simp only [shifts, Multiset.cons_bind, Multiset.card_add, Multiset.card_map,
      Multiset.card_cons, Nat.succ_mul] at ih ⊢
    rw [ih, Nat.add_comm]

private theorem sum_translate (k : ℤ) (b : Multiset ℤ) :
    (b.map (k + ·)).sum = b.card * k + b.sum := by
  induction b using Multiset.induction_on with
  | empty => simp
  | cons a b ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.card_cons, Multiset.sum_cons,
      Nat.cast_add, Nat.cast_one]
    ring

private theorem sum_shifts (s b : Multiset ℤ) :
    (shifts s b).sum = b.card * s.sum + s.card * b.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [shifts]
  | cons a s ih =>
    rw [show shifts (a ::ₘ s) b = b.map (a + ·) + shifts s b from Multiset.cons_bind ..,
      Multiset.sum_add, sum_translate, ih, Multiset.sum_cons, Multiset.card_cons,
      Nat.cast_add, Nat.cast_one]
    ring

private theorem extremal (A B : Finset ℤ) (cut : ℤ)
    (hc : A.card = B.card) (hs : ∑ i ∈ A, i = ∑ i ∈ B, i)
    (ha : ∀ i ∈ A, i < cut) (hb : ∀ i ∈ B, i < cut → i ∈ A) : A = B := by
  apply Finset.eq_of_subset_of_card_le _ hc.ge
  intro x hx
  by_contra hx'
  have hlt : ∑ i ∈ A \ B, i < ∑ _i ∈ A \ B, cut :=
    sum_lt_sum_of_nonempty ⟨x, mem_sdiff.mpr ⟨hx, hx'⟩⟩ fun i hi =>
      ha i (mem_sdiff.mp hi).1
  have hle : ∑ _i ∈ B \ A, cut ≤ ∑ i ∈ B \ A, i :=
    sum_le_sum fun i hi => le_of_not_gt fun hi' =>
      (mem_sdiff.mp hi).2 (hb i (mem_sdiff.mp hi).1 hi')
  rw [sum_const, card_sdiff_comm hc, ← sum_const] at hlt
  exact (lt_irrefl _) ((sum_sdiff_eq_sum_sdiff_iff.mpr hs) ▸ (hlt.trans_le hle))

/-- Determinant and distinctness force the translated labels into the lower
interval. Cancellation then recovers every original label. -/
private theorem recover_labels {s a b : Multiset ℤ} {lo hi : ℤ} (hs : s ≠ 0)
    (hfill : shifts s a = (Ico lo hi).val)
    (hcard : a.card = b.card) (hdet : a.sum = b.sum)
    (hnd : (shifts s b).Nodup) (hlo : ∀ x ∈ shifts s b, lo ≤ x) : a = b := by
  have hc : (shifts s a).card = (shifts s b).card := by rw [card_shifts, card_shifts, hcard]
  have ht : (shifts s a).sum = (shifts s b).sum := by rw [sum_shifts, sum_shifts, hcard, hdet]
  rw [hfill] at hc ht
  apply shifts_cancel hs
  rw [hfill]
  let B : Finset ℤ := ⟨shifts s b, hnd⟩
  have he : Ico lo hi = B := by
    apply extremal (Ico lo hi) B hi hc
    · change ∑ i ∈ Ico lo hi, id i = ∑ i ∈ B, id i
      rw [← sum_val, ← sum_val]
      exact ht
    · exact fun i hi' => (mem_Ico.mp hi').2
    · exact fun i hi' hil => mem_Ico.mpr ⟨hlo i hi', hil⟩
  exact congrArg Finset.val he

/-- Reflection in the midpoint `w/2` for the complementary embedding. -/
private def reflectLabels (w : ℤ) (b : Multiset ℤ) : Multiset ℤ := b.map (w - ·)

private theorem reflect_twice (w : ℤ) (b : Multiset ℤ) :
    reflectLabels w (reflectLabels w b) = b := by
  simp [reflectLabels, Multiset.map_map]

private theorem reflect_sum (w : ℤ) (b : Multiset ℤ) :
    (reflectLabels w b).sum = b.card * w - b.sum := by
  induction b using Multiset.induction_on with
  | empty => simp [reflectLabels]
  | cons a b ih =>
    simp only [reflectLabels, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
      Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [ih]
    ring

private theorem reflect_shifts (N w : ℤ) (s b : Multiset ℤ) :
    reflectLabels N (shifts (reflectLabels (N-w) s) b) = shifts s (reflectLabels w b) := by
  simp only [reflectLabels, shifts, Multiset.bind_map, Multiset.map_bind, Multiset.map_map,
    Function.comp_def]
  congr 1
  funext k
  congr 1
  funext i
  ring


private theorem multisetAdd_eq (a b : Multiset ℤ) : multisetAdd a b = shifts a b := by
  simp only [multisetAdd, Multiset.product, Multiset.map_bind, Multiset.map_map,
    Function.comp_def, shifts]

private theorem block_eq (l n : ℕ) : intBlock l n = (Ico (l : ℤ) (l + (n : ℤ))).val := by
  symm
  apply Multiset.eq_of_le_of_card_le
  · apply (Multiset.le_iff_subset (Finset.nodup _)).mpr
    intro x hx
    obtain ⟨hl, hr⟩ := mem_Ico.mp (mem_val.mp hx)
    simp only [intBlock, Multiset.mem_coe, List.mem_map, List.mem_range]
    exact ⟨(x-l).toNat, by omega, by omega⟩
  · simp [intBlock, Int.card_Ico]

private theorem add_blocks (n : ℕ) :
    intBlock 0 n + intBlock n n = intBlock 0 (2*n) := by
  symm
  apply Multiset.eq_of_le_of_card_le
  · apply (Multiset.le_iff_subset (by rw [block_eq]; exact Finset.nodup _)).mpr
    intro x hx
    simp only [block_eq, mem_val, mem_Ico, Multiset.mem_add] at hx ⊢
    omega
  · simp [intBlock]; omega

private theorem card_lower {a d m : ℕ} {h : ℤ} (hd : m ∣ d) :
    (lowerShifts a d m h).card = d := by
  simp [lowerShifts, List.length_flatMap, List.map_const', List.sum_replicate,
    Nat.div_mul_cancel hd]

private theorem lower_full (a d m : ℕ) (h : ℤ) (hd : m ∣ d) :
    shifts (lowerShifts a d m h) (symLabels a h m) = intBlock 0 (d*(a+1)) := by
  rw [block_eq, Nat.cast_zero, zero_add]
  symm
  apply Multiset.eq_of_le_of_card_le
  · apply (Multiset.le_iff_subset (Finset.nodup _)).mpr
    intro z hz
    obtain ⟨hz₀, hz₁⟩ := mem_Ico.mp (mem_val.mp hz)
    have hn : d/m*(a+1)*m = d*(a+1) := by
      rw [Nat.mul_right_comm, Nat.div_mul_cancel hd]
    let t : Fin (d/m*(a+1)*m) := ⟨z.toNat, by omega⟩
    obtain ⟨⟨u, b⟩, hu⟩ := (@finProdFinEquiv (d/m*(a+1)) m).surjective t
    obtain ⟨⟨i₀, i⟩, hi⟩ := (@finProdFinEquiv (d/m) (a+1)).surjective u
    rw [← hi] at hu
    have ht := congrArg (fun y : Fin (d/m*(a+1)*m) => (y.val : ℤ)) hu
    change ((b.val + m * (i.val + (a+1) * i₀.val) : ℕ) : ℤ) = (z.toNat : ℤ) at ht
    rw [Int.toNat_of_nonneg hz₀] at ht
    push_cast at ht
    simp only [shifts, Multiset.mem_bind, lowerShifts, symLabels, Multiset.mem_map,
      Multiset.mem_coe, List.mem_flatMap, List.mem_map, List.mem_range,
      List.bind_eq_flatMap, List.pure_def, List.mem_singleton]
    refine ⟨_, ⟨i₀.val, i₀.isLt, b.val, b.isLt, rfl⟩, _,
      ⟨(i.val : ℤ), ⟨i.val, i.isLt, rfl⟩, rfl⟩, ?_⟩
    rw [← ht]
    push_cast
    ring
  · rw [card_shifts, card_lower hd]
    simp [symLabels, Int.card_Ico]

private theorem opposite_labels {a m : ℕ} {h h' w : ℤ} (hm : 1 ≤ m)
    (hw : h + h' + (m : ℤ) = w) :
    symLabels a h' m = reflectLabels (a*w) (symLabels a h m) := by
  apply Multiset.eq_of_le_of_card_le
  · apply (Multiset.le_iff_subset ?_).mpr
    · intro x hx
      simp only [reflectLabels, Multiset.mem_map, symLabels, Multiset.mem_coe,
        List.mem_map, List.mem_range, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
        List.mem_singleton] at hx ⊢
      obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := hx
      refine ⟨_, ⟨((a-i : ℕ) : ℤ), ⟨a-i, by omega, rfl⟩, rfl⟩, ?_⟩
      rw [Nat.cast_sub (by omega : i ≤ a), ← hw]
      ring
    · apply Multiset.coe_nodup.mpr
      have hc (xs : List ℕ) :
          (xs.flatMap fun i : ℕ => [(i : ℤ)]) = xs.map (fun i : ℕ => (i : ℤ)) := by
        induction xs with
        | nil => rfl
        | cons a xs ih => simp [ih]
      simp only [List.bind_eq_flatMap, List.pure_def, hc, List.map_map]
      apply List.Nodup.map _ List.nodup_range
      intro i j he
      have hm' : (m : ℤ) ≠ 0 := by omega
      exact_mod_cast (mul_right_cancel₀ hm' (add_left_cancel he) : (i : ℤ) = j)
  · simp [symLabels, reflectLabels]

private theorem reflect_block (n : ℕ) :
    reflectLabels (↑(2*n-1 : ℕ)) (intBlock 0 n) = intBlock n n := by
  symm
  apply Multiset.eq_of_le_of_card_le
  · apply (Multiset.le_iff_subset (by rw [block_eq]; exact Finset.nodup _)).mpr
    intro x hx
    simp only [block_eq, mem_val, mem_Ico, reflectLabels, Multiset.mem_map] at hx ⊢
    exact ⟨(↑(2*n-1 : ℕ)) - x, by omega, by omega⟩
  · simp [reflectLabels, intBlock]

private theorem upper_full (a d m : ℕ) (h h' w : ℤ) (hm : 1 ≤ m) (hd : m ∣ d)
    (hw : h + h' + (m : ℤ) = w) :
    shifts (upperShifts a d m h w) (symLabels a h' m) = intBlock (d*(a+1)) (d*(a+1)) := by
  let M : ℤ := ↑(2*d*(a+1)-1 : ℕ)
  change shifts (reflectLabels (M-a*w) (lowerShifts a d m h)) _ = _
  rw [← reflect_twice M (shifts _ _), reflect_shifts, opposite_labels hm hw, reflect_twice,
      lower_full _ _ _ _ hd]
  dsimp [M]
  rw [Nat.mul_assoc, reflect_block]

/-- The explicit shift construction and determinant-based label recovery on both halves. -/
theorem sec_2_4_and_5_weight_zero_shifts_and_laurent_recovery_proved :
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
      B' = symLabels a h' m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a d m h h' w _ hm _ hd hw
    simp only [multisetAdd_eq, lower_full a d m h hd, upper_full a d m h h' w hm hd hw,
      true_and]
    rw [Nat.mul_assoc, add_blocks]
  · intro a d m h _ _ hd0 hd b hc ht hn hb
    rw [multisetAdd_eq] at hn hb ⊢
    have hs : lowerShifts a d m h ≠ 0 :=
      Multiset.card_pos.mp (by rw [card_lower hd]; exact hd0)
    have he := lower_full a d m h hd
    rw [block_eq, Nat.cast_zero, zero_add] at he
    have hu := recover_labels hs he (b := b) (by simp [symLabels, hc]) ht.symm hn
      (fun x hx => (hb x hx).1)
    exact ⟨hu ▸ lower_full a d m h hd, hu.symm⟩
  · intro a d m h h' w _ hm hd0 hd hw b hc ht hn hb
    rw [multisetAdd_eq] at hn hb ⊢
    let M : ℤ := ↑(2*d*(a+1)-1 : ℕ)
    have hs : lowerShifts a d m h ≠ 0 :=
      Multiset.card_pos.mp (by rw [card_lower hd]; exact hd0)
    have he := lower_full a d m h hd
    rw [block_eq, Nat.cast_zero, zero_add] at he
    have hu : symLabels a h m = reflectLabels (a*w) b := by
      apply recover_labels hs he
      · simp [reflectLabels, hc, symLabels]
      · rw [reflect_sum, ht, opposite_labels hm hw, reflect_sum, hc]
        simp [symLabels]
      · rw [← reflect_shifts M]
        exact hn.map (f := fun z => M - z) (by intro i j h; dsimp at h; omega)
      · rw [← reflect_shifts M]
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
        have hy' := (hb y hy).2
        apply sub_nonneg.mpr
        have : (2 : ℤ) * d * (a + 1) = ((2 * d * (a+1) : ℕ) : ℤ) := by push_cast; rfl
        dsimp [M]
        omega
    have hu' : b = symLabels a h' m := by
      rw [opposite_labels hm hw, hu, reflect_twice]
    exact ⟨hu' ▸ upper_full a d m h h' w hm hd hw, hu'⟩

end Rank2CMPurity
