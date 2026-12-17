-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Rank2CMPurity.Defs.Core
public import Rank2CMPurity.Proofs.ProjectiveTraceCM
public import Rank2CMPurity.Proofs.PowerLimitPurity
public import Rank2CMPurity.Proofs.BrauerAndAdjoint

/-!
# Conditional Main-Theorem and Section-Pipeline Assemblies (Props 4.1, 5.1, 6.1, 6.3; Thms A, B, C)

Each assembly takes only the proved Part 1 algebraic/combinatorial engines (or passes them
explicitly until wired in `Paper/Statements.lean`) together with the named external-literature
interface structure.
-/

public section

open scoped BigOperators

namespace Rank2CMPurity

/-- Hypothesis-parametrized proof of Propositions 4.1 & 5.1 using the proved Laurent recovery
engine from `sec_2_4_and_5_weight_zero_shifts_and_laurent_recovery`. -/
theorem prop_4_1_and_5_1_of_laurent
    (hLower : ∀ (a d m : ℕ) (h : ℤ), 1 ≤ a → 1 ≤ m → 1 ≤ d → m ∣ d →
      ∀ (B : Multiset ℤ), B.card = a + 1 → B.sum = (symLabels a h m).sum →
      (multisetAdd (lowerShifts a d m h) B).Nodup →
      (∀ x ∈ multisetAdd (lowerShifts a d m h) B, 0 ≤ x ∧ x < (2 * d * (a + 1) : ℤ)) →
      multisetAdd (lowerShifts a d m h) B = intBlock 0 (d * (a + 1)) ∧ B = symLabels a h m)
    (hUpper : ∀ (a d m : ℕ) (h h' w : ℤ), 1 ≤ a → 1 ≤ m → 1 ≤ d → m ∣ d →
      h + h' + (m : ℤ) = w →
      ∀ (B' : Multiset ℤ), B'.card = a + 1 → B'.sum = (symLabels a h' m).sum →
      (multisetAdd (upperShifts a d m h w) B').Nodup →
      (∀ x ∈ multisetAdd (upperShifts a d m h w) B', 0 ≤ x ∧ x < (2 * d * (a + 1) : ℤ)) →
      multisetAdd (upperShifts a d m h w) B' = intBlock (d * (a + 1)) (d * (a + 1)) ∧
      B' = symLabels a h' m)
    (dat : SingleRepDatum) (inp : LiftingAndExtractionInputs dat) :
    inp.weightZeroLifted ∧
    inp.splitAtPrescribedPrimes ∧
    inp.extractedCuspExists ∧
    inp.B_low = symLabels dat.a dat.hLow dat.m ∧
    inp.B_up = symLabels dat.a dat.hUp dat.m := by
  rcases inp.h_lift with ⟨hlift, hsplit⟩
  rcases inp.h_extract hlift with
    ⟨hextr, hcardL, hsumL, hnodupL, hrangeL, hcardU, hsumU, hnodupU, hrangeU⟩
  have hBlow := (hLower dat.a dat.d dat.m dat.hLow dat.a_pos dat.m_pos dat.d_pos dat.m_dvd_d
    inp.B_low hcardL hsumL hnodupL hrangeL).2
  have hBup := (hUpper dat.a dat.d dat.m dat.hLow dat.hUp dat.w dat.a_pos dat.m_pos dat.d_pos
    dat.m_dvd_d dat.complementary inp.B_up hcardU hsumU hnodupU hrangeU).2
  exact ⟨hlift, hsplit, hextr, hBlow, hBup⟩

/-- Hypothesis-parametrized proof of Propositions 6.1 & 6.3 using the proved parahoric index,
partition dominance, summand pinch, and sphericality engines from
`sec_6_3_6_4_parahoric_index_bruhat_and_string_count`. -/
theorem prop_6_1_and_6_3_of_parahoric
    (hParahoric : ∀ (p q j : ℕ), Nat.Prime p → q ≡ 1 [MOD p] → j < p →
      parahoricIndex q j ≡ j.factorial [MOD p] ∧ ¬ (p ∣ parahoricIndex q j))
    (hDom : ∀ (lam mu : List ℕ), partitionDominated lam mu → mu.length ≤ lam.length)
    (hPinch : ∀ (ι : Type) [Fintype ι] (kAut kGal : ι → ℕ),
      (∀ r, kAut r ≤ kGal r) → (∑ r, kGal r ≤ ∑ r, kAut r) → ∀ r, kAut r = kGal r)
    (hSph : ∀ (n : ℕ) (L : List ℕ),
      (∀ x ∈ L, 1 ≤ x) → L.sum = n → L.length = n → ∀ x ∈ L, x = 1)
    (dat : SingleRepDatum) (inp : ParahoricAndSphericalInputs dat) :
    inp.parahoricFixedTransfer ∧
    (∀ r : inp.OrbitIdx, (inp.autPartition r).length = (inp.galPartition r).length) ∧
    (inp.autPartition inp.idIdx).length = dat.a + 1 ∧
    (∀ x ∈ inp.autPartition inp.idIdx, x = 1) := by
  have hnotdvd : ¬ (dat.p ∣ parahoricIndex inp.qNu (∑ r : inp.OrbitIdx, (inp.galPartition r).length)) :=
    (hParahoric dat.p inp.qNu (∑ r : inp.OrbitIdx, (inp.galPartition r).length)
      dat.p_prime inp.qNu_mod inp.totalGalStrings_lt_p).2
  rcases inp.h_patch hnotdvd with ⟨htransfer, hsum_ge⟩
  have hle : ∀ r : inp.OrbitIdx, (inp.autPartition r).length ≤ (inp.galPartition r).length :=
    fun r => hDom (inp.galPartition r) (inp.autPartition r) (inp.h_varma r)
  have heq : ∀ r : inp.OrbitIdx, (inp.autPartition r).length = (inp.galPartition r).length :=
    hPinch inp.OrbitIdx (fun r => (inp.autPartition r).length)
      (fun r => (inp.galPartition r).length) hle hsum_ge
  have hid_len : (inp.autPartition inp.idIdx).length = dat.a + 1 := by
    rw [heq inp.idIdx, inp.h_unram_id, List.length_replicate]
  have hid_varma := inp.h_varma inp.idIdx
  have hid_sum : (inp.autPartition inp.idIdx).sum = dat.a + 1 := by
    rw [← hid_varma.2.2.2.2.1, inp.h_unram_id, List.sum_replicate, smul_eq_mul, mul_one]
  have hid_all_one : ∀ x ∈ inp.autPartition inp.idIdx, x = 1 :=
    hSph (dat.a + 1) (inp.autPartition inp.idIdx) hid_varma.2.2.2.1 hid_sum hid_len
  exact ⟨htransfer, heq, hid_len, hid_all_one⟩

/-- Direct proof of Theorems A and B wiring `lem_2_1` and `sec_7_1` into
`FamilyPurityAndSatoTateInputs`. -/
theorem thm_A_and_thm_B_proved
    (sys : Rank2CMSystem) (inp : FamilyPurityAndSatoTateInputs sys) :
    (sys.IsPure ↔ sys.KInterDTotallyReal) ∧
    (sys.KInterDTotallyReal ↔ sys.kTotallyReal) ∧
    (sys.KHasOneRealEmbOnD → sys.IsPure) ∧
    (sys.IsPure → ∀ τ, sys.hLabel τ + sys.hLabel (sys.conjEmb τ) + (sys.mGap τ : ℤ) = inp.w) ∧
    (sys.KInterDTotallyReal → inp.potAutomorphyAllSym ∧ inp.satoTateAllClasses) := by
  have h_pure_to_kReal : sys.IsPure → sys.kTotallyReal := by
    rintro ⟨w, hnorm, _⟩
    rw [sys.kTotallyReal_iff_traces_real]
    intro ι v
    have ⟨hα, hβ⟩ := hnorm ι v
    have hEq : ‖sys.alpha ι v‖ = ‖sys.beta ι v‖ := hα.trans hβ.symm
    exact (lem_2_1_projective_trace_and_cm_intersection_proved.{0, 0}.2.2.1
      (sys.alpha ι v) (sys.beta ι v) (sys.alpha_ne_zero ι v) (sys.beta_ne_zero ι v) hEq).1
  have h_one_to_inter : sys.KHasOneRealEmbOnD → sys.KInterDTotallyReal := by
    intro hone σ hσD x hx
    exact lem_2_1_projective_trace_and_cm_intersection_proved.{0, 0}.2.2.2.2.1
      sys.LField sys.DSub sys.KSub sys.cAut sys.cAut_preserves_D sys.cAut_central_on_D
      hone σ hσD x hx
  have h_kReal_to_inter : sys.kTotallyReal → sys.KInterDTotallyReal :=
    fun hk => h_one_to_inter (sys.kTotallyReal_implies_hasRealEmb hk)
  have h_inter_to_pure : sys.KInterDTotallyReal → sys.IsPureOfWeight inp.w := by
    intro hinter
    rcases inp.h_det_and_labels hinter with ⟨hdet, hlabels⟩
    have hjs := inp.h_spherical_js_bound hinter
    refine ⟨fun ι v => ?_, hlabels⟩
    exact sec_7_1_deligne_langlands_power_limit_purity_proved.1
      (sys.qCard v) inp.w (sys.alpha ι v) (sys.beta ι v)
      (sys.qCard_gt_one v) (hdet ι v) (hjs ι v)
  have h_iff1 : sys.IsPure ↔ sys.KInterDTotallyReal :=
    ⟨fun hp => h_kReal_to_inter (h_pure_to_kReal hp), fun hi => ⟨inp.w, h_inter_to_pure hi⟩⟩
  have h_iff2 : sys.KInterDTotallyReal ↔ sys.kTotallyReal :=
    ⟨fun hi => h_pure_to_kReal ⟨inp.w, h_inter_to_pure hi⟩, h_kReal_to_inter⟩
  refine ⟨h_iff1, h_iff2, fun hone => ⟨inp.w, h_inter_to_pure (h_one_to_inter hone)⟩, ?_, ?_⟩
  · intro hp τ
    exact ((h_inter_to_pure (h_iff1.mp hp)).2 τ).2
  · intro hi
    exact inp.h_thm_B ⟨inp.w, h_inter_to_pure hi⟩

/-- Direct proof of Theorem C wiring `sec_8` and `thm_A_and_thm_B_proved` into
`SingleMemberBootstrapInputs` and `FamilyPurityAndSatoTateInputs`. -/
theorem thm_C_proved
    (sys : Rank2CMSystem)
    (fam : FamilyPurityAndSatoTateInputs sys)
    (boot : SingleMemberBootstrapInputs sys) :
    (∃! s₀ : boot.SimpleRep, boot.brauerClass = Finsupp.single s₀ 1 ∧ boot.repDim s₀ = 2) ∧
    boot.allPrimeToPGoodUnramified ∧
    boot.semisimplifiedWeilAgreement ∧
    sys.IsPure ∧
    sys.kTotallyReal ∧
    fam.potAutomorphyAllSym ∧
    fam.satoTateAllClasses := by
  have huniq : ∃! s₀ : boot.SimpleRep,
      boot.brauerClass = Finsupp.single s₀ 1 ∧ boot.repDim s₀ = 2 :=
    sec_8_brauer_positivity_and_adjoint_reality_descent_proved.{0, 0, 0}.1
      boot.SimpleRep boot.repDim boot.repDim_pos boot.brauerClass
      boot.h_brauer_norm boot.h_brauer_dim
  rcases boot.h_local_compat huniq with ⟨hunram, hweil⟩
  have htriv : ∀ g : boot.GalG, boot.adjTwist g = 1 :=
    sec_8_brauer_positivity_and_adjoint_reality_descent_proved.{0, 0, 0}.2.1
      boot.GalG ℂˣ boot.adjTwist boot.h_adj_cube boot.h_adj_sq
  have hone : sys.KHasOneRealEmbOnD := boot.h_real_emb_from_adjoint htriv
  have hAB := thm_A_and_thm_B_proved sys fam
  have hpure : sys.IsPure := hAB.2.2.1 hone
  have hinter : sys.KInterDTotallyReal := hAB.1.mp hpure
  have hkreal : sys.kTotallyReal := hAB.2.1.mp hinter
  rcases hAB.2.2.2.2 hinter with ⟨hpot, hst⟩
  exact ⟨huniq, hunram, hweil, hpure, hkreal, hpot, hst⟩

end Rank2CMPurity
