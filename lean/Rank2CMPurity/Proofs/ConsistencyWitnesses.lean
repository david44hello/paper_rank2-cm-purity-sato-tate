-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Rank2CMPurity.Defs.Core
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Constructive Non-Vacuity / Consistency Witnesses for All `Rank2CMPurity` Interfaces
-/

public section

open scoped BigOperators

namespace Rank2CMPurity

private def qiSubfield : Subfield ℂ where
  carrier := {z : ℂ | ∃ a b : ℚ, z = (a : ℂ) + (b : ℂ) * Complex.I}
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    push_cast
    ring
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    refine ⟨-a, -b, ?_⟩
    push_cast
    ring
  inv_mem' := by
    rintro _ ⟨a, b, rfl⟩
    by_cases h : a = 0 ∧ b = 0
    · rcases h with ⟨rfl, rfl⟩
      exact ⟨0, 0, by simp⟩
    · have hden : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 ≠ 0 := by
        intro h0
        have ha : a = 0 := by nlinarith
        have hb : b = 0 := by nlinarith
        exact h ⟨ha, hb⟩
      have hdenC : ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
        exact_mod_cast hden
      have hz : ((a : ℂ) + (b : ℂ) * Complex.I) *
          (((a / (a ^ 2 + b ^ 2) : ℚ) : ℂ) + ((-b / (a ^ 2 + b ^ 2) : ℚ) : ℂ) * Complex.I) = 1 := by
        push_cast
        field_simp [hdenC]
        ring_nf
        simp only [Complex.I_sq]
        ring
      have hne : (a : ℂ) + (b : ℂ) * Complex.I ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hz; exact zero_ne_one hz
      refine ⟨a / (a ^ 2 + b ^ 2), -b / (a ^ 2 + b ^ 2), ?_⟩
      exact inv_eq_of_mul_eq_one_right hz

private noncomputable def witnessSystem : Rank2CMSystem where
  Emb := Bool
  conjEmb := Bool.not
  conjEmb_invol := Bool.not_not
  hLabel := fun b => if b then -1 else 0
  mGap := fun _ => 1
  mGap_pos := fun _ => Nat.zero_lt_one
  GoodPlace := Unit
  qCard := fun _ => 2
  qCard_gt_one := fun _ => by norm_num
  CoeffEmb := Unit
  alpha := fun _ _ => 1
  beta := fun _ _ => 1
  alpha_ne_zero := fun _ _ => one_ne_zero
  beta_ne_zero := fun _ _ => one_ne_zero
  LField := ℂ
  DSub := qiSubfield
  KSub := ⊥
  cAut := Complex.conjAe.toRingEquiv
  cAut_preserves_D := by
    rintro _ ⟨a, b, rfl⟩
    refine ⟨a, -b, ?_⟩
    simp
  cAut_central_on_D := by
    intro σ _ x hx
    rcases hx with ⟨a, b, rfl⟩
    have hIsq : σ Complex.I ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    have hI : σ Complex.I = Complex.I ∨ σ Complex.I = -Complex.I := by
      have hfac : (σ Complex.I - Complex.I) * (σ Complex.I + Complex.I) = 0 := by
        calc (σ Complex.I - Complex.I) * (σ Complex.I + Complex.I)
            = σ Complex.I ^ 2 - Complex.I ^ 2 := by ring
          _ = -1 - (-1) := by rw [hIsq, Complex.I_sq]
          _ = 0 := by ring
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    have hrat : ∀ q : ℚ, σ (q : ℂ) = (q : ℂ) := fun q => map_ratCast σ q
    rcases hI with hI | hI <;> simp [map_add, map_mul, hrat, hI]
  kTotallyReal := True
  kTotallyReal_iff_traces_real := by
    constructor
    · intro _ _ _
      unfold projTrace
      norm_num
    · intro _; trivial
  kTotallyReal_implies_hasRealEmb := by
    intro _
    refine ⟨RingEquiv.refl ℂ, fun _ hx => hx, fun x hx _ => ?_⟩
    let fixSub : Subfield ℂ :=
      { carrier := {z | Complex.conjAe.toRingEquiv z = z}
        mul_mem' := fun {a b} ha hb => by
          change starRingEnd ℂ a = a at ha; change starRingEnd ℂ b = b at hb
          change starRingEnd ℂ (a * b) = a * b; rw [map_mul, ha, hb]
        one_mem' := map_one _
        add_mem' := fun {a b} ha hb => by
          change starRingEnd ℂ a = a at ha; change starRingEnd ℂ b = b at hb
          change starRingEnd ℂ (a + b) = a + b; rw [map_add, ha, hb]
        zero_mem' := map_zero _
        neg_mem' := fun {a} ha => by
          change starRingEnd ℂ a = a at ha; change starRingEnd ℂ (-a) = -a
          rw [map_neg, ha]
        inv_mem' := fun {a} ha => by
          change starRingEnd ℂ a = a at ha; change starRingEnd ℂ a⁻¹ = a⁻¹
          rw [map_inv₀, ha] }
    exact (bot_le : (⊥ : Subfield ℂ) ≤ fixSub) hx

private def witnessDatum : SingleRepDatum where
  a := 1
  a_pos := le_refl 1
  C := 1
  d := 2
  d_pos := by decide
  d_even := ⟨1, rfl⟩
  m := 1
  m_pos := le_refl 1
  m_dvd_d := one_dvd 2
  p := 19
  p_prime := by decide
  p_gt_13 := by decide
  p_gt_2aC := by decide
  p_gt_2N := by decide
  hLow := 0
  hUp := -1
  w := 0
  complementary := by decide

private def witnessLifting : LiftingAndExtractionInputs witnessDatum where
  weightZeroLifted := True
  splitAtPrescribedPrimes := True
  extractedCuspExists := True
  B_low := symLabels 1 0 1
  B_up := symLabels 1 (-1) 1
  h_lift := ⟨trivial, trivial⟩
  h_extract := fun _ => by
    refine ⟨trivial, by decide, rfl, ?_, ?_, by decide, rfl, ?_, ?_⟩
    · decide
    · intro x hx
      dsimp only [witnessDatum] at hx
      have hx' : x ∈ ({0, 1, 2, 3} : Multiset ℤ) := by
        have hEq : multisetAdd (lowerShifts 1 2 1 0) (symLabels 1 0 1) =
            ({0, 1, 2, 3} : Multiset ℤ) := by decide
        rwa [hEq] at hx
      have hx'' : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by simpa using hx'
      dsimp only [witnessDatum]
      omega
    · decide
    · intro x hx
      dsimp only [witnessDatum] at hx
      have hx' : x ∈ ({6, 7, 4, 5} : Multiset ℤ) := by
        have hEq : multisetAdd (upperShifts 1 2 1 0 0) (symLabels 1 (-1) 1) =
            ({6, 7, 4, 5} : Multiset ℤ) := by decide
        rwa [hEq] at hx
      have hx'' : x = 6 ∨ x = 7 ∨ x = 4 ∨ x = 5 := by simpa using hx'
      dsimp only [witnessDatum]
      omega

private def witnessParahoric : ParahoricAndSphericalInputs witnessDatum where
  qNu := 1
  qNu_mod := Nat.ModEq.refl 1
  OrbitIdx := Unit
  idIdx := ()
  galPartition := fun _ => [1, 1]
  autPartition := fun _ => [1, 1]
  h_varma := fun _ => by
    refine ⟨by decide, by decide, ?_, ?_, rfl, fun k => le_refl _⟩
    · intro x hx; simp at hx; omega
    · intro x hx; simp at hx; omega
  h_unram_id := rfl
  totalGalStrings_lt_p := by decide
  parahoricFixedTransfer := True
  h_patch := fun _ => ⟨trivial, le_refl _⟩

private def witnessFamily : FamilyPurityAndSatoTateInputs witnessSystem where
  w := 0
  potAutomorphyAllSym := True
  satoTateAllClasses := True
  h_det_and_labels := fun _ => by
    refine ⟨fun _ _ => by simp [witnessSystem], fun τ => ?_⟩
    cases τ <;> simp [witnessSystem]
  h_spherical_js_bound := fun _ _ _ a _ => by
    refine ⟨1, le_refl 1, fun i _ => ?_⟩
    simp only [witnessSystem, Int.cast_zero, neg_zero, zero_div, Real.rpow_zero,
      Complex.ofReal_one, mul_one, one_pow, norm_one, Nat.cast_one]
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  h_thm_B := fun _ => ⟨trivial, trivial⟩

private noncomputable def witnessBootstrap : SingleMemberBootstrapInputs witnessSystem where
  SimpleRep := Unit
  repDim := fun _ => 2
  repDim_pos := fun _ => by decide
  brauerClass := Finsupp.single () 1
  h_brauer_norm := by simp
  h_brauer_dim := by simp
  GalG := Unit
  adjTwist := 1
  h_adj_cube := fun _ => by simp
  h_adj_sq := fun _ => by simp
  allPrimeToPGoodUnramified := True
  semisimplifiedWeilAgreement := True
  h_local_compat := fun _ => ⟨trivial, trivial⟩
  h_real_emb_from_adjoint := fun _ =>
    witnessSystem.kTotallyReal_implies_hasRealEmb trivial

theorem nv_individual_paper_interfaces_proved :
    Nonempty Rank2CMSystem ∧
    Nonempty SingleRepDatum ∧
    (∃ dat : SingleRepDatum, Nonempty (LiftingAndExtractionInputs dat)) ∧
    (∃ dat : SingleRepDatum, Nonempty (ParahoricAndSphericalInputs dat)) ∧
    (∃ sys : Rank2CMSystem, Nonempty (FamilyPurityAndSatoTateInputs sys)) ∧
    (∃ sys : Rank2CMSystem, Nonempty (SingleMemberBootstrapInputs sys)) :=
  ⟨⟨witnessSystem⟩, ⟨witnessDatum⟩, ⟨witnessDatum, ⟨witnessLifting⟩⟩,
   ⟨witnessDatum, ⟨witnessParahoric⟩⟩, ⟨witnessSystem, ⟨witnessFamily⟩⟩,
   ⟨witnessSystem, ⟨witnessBootstrap⟩⟩⟩

theorem nv_joint_paper_interface_proved :
    ∃ (sys : Rank2CMSystem) (dat : SingleRepDatum),
      Nonempty (LiftingAndExtractionInputs dat) ∧
      Nonempty (ParahoricAndSphericalInputs dat) ∧
      Nonempty (FamilyPurityAndSatoTateInputs sys) ∧
      Nonempty (SingleMemberBootstrapInputs sys) :=
  ⟨witnessSystem, witnessDatum, ⟨witnessLifting⟩, ⟨witnessParahoric⟩,
   ⟨witnessFamily⟩, ⟨witnessBootstrap⟩⟩

end Rank2CMPurity
