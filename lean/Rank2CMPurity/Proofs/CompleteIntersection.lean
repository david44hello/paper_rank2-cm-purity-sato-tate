-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Rank2CMPurity.Defs.Core
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Finsupp.Order
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Ring

/-! Lemma 6.2: polynomial normal forms and the two lattice specializations. -/

open MvPolynomial
public section
namespace Rank2CMPurity
namespace PolynomialModel

variable {O : Type*} [CommRing O] {N : ℕ}

private abbrev Powers (N : ℕ) := (Fin N ⊕ Fin N) →₀ ℕ
private abbrev Poly (O : Type*) [CommRing O] (N : ℕ) := MvPolynomial (Fin N ⊕ Fin N) O

/-- In each reduction the total degree drops by two. -/
private theorem reduce_monomial (ϖ : O) (m : Fin N → ℕ) (d : Powers N) (a : O) :
    ∃ g : Poly O N, isPairFree g ∧
      Ideal.Quotient.mk (ciIdeal ϖ m) g = Ideal.Quotient.mk (ciIdeal ϖ m) (monomial d a) := by
  induction d using WellFounded.induction (measure (fun d : Powers N => d.degree)).wf generalizing a with
  | h d ih =>
    by_cases h : ∀ i, d (Sum.inl i) = 0 ∨ d (Sum.inr i) = 0
    · refine ⟨monomial d a, ?_, rfl⟩
      intro e he
      have : e = d := Finset.mem_singleton.mp (support_monomial_subset he)
      exact this.symm ▸ h
    push Not at h
    obtain ⟨i, ht, hu⟩ := h
    let d' := d - Finsupp.single (Sum.inr i) 1
    have ht' : d' (Sum.inl i) ≠ 0 := by simp [d', ht]
    let e := d' - Finsupp.single (Sum.inl i) 1
    have de : e + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 = d := by
      rw [show e + Finsupp.single (Sum.inl i) 1 = d' from Finsupp.sub_add_single_one_cancel ht']
      exact Finsupp.sub_add_single_one_cancel hu
    have hlt : e.degree < d.degree := by
      rw [← de, map_add, map_add, Finsupp.degree_single, Finsupp.degree_single]
      omega
    obtain ⟨g, hg, he⟩ := ih e hlt (ϖ ^ m i * a)
    have hrel : Ideal.Quotient.mk (ciIdeal ϖ m) (X (Sum.inl i) * X (Sum.inr i)) =
        Ideal.Quotient.mk (ciIdeal ϖ m) (C (ϖ^m i)) :=
      Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨i, rfl⟩)
    refine ⟨g, hg, he.trans ?_⟩
    rw [← C_mul_monomial, ← de, monomial_add_single, monomial_add_single, pow_one, pow_one,
      mul_assoc, map_mul, map_mul, hrel, mul_comm]

private theorem reduce (ϖ : O) (m : Fin N → ℕ) (f : Poly O N) :
    ∃ g : Poly O N, isPairFree g ∧
      Ideal.Quotient.mk (ciIdeal ϖ m) g = Ideal.Quotient.mk (ciIdeal ϖ m) f := by
  induction f using MvPolynomial.induction_on' with
  | monomial d a => exact reduce_monomial ϖ m d a
  | add f g hf hg =>
    obtain ⟨u, hu, hu'⟩ := hf
    obtain ⟨v, hv, hv'⟩ := hg
    refine ⟨u + v, ?_, by rw [map_add, map_add, hu', hv']⟩
    intro d hd
    exact (Finset.mem_union.mp (support_add hd)).elim (hu d) (hv d)

/-- Laurent multidegree after replacing each `uᵢ` by `ϖ^(mᵢ) / tᵢ`. -/
private def weight (d : Powers N) (i : Fin N) : ℤ :=
  (d (Sum.inl i) : ℤ) - d (Sum.inr i)

private theorem weight_injective {d e : Powers N}
    (hd : ∀ i, d (Sum.inl i) = 0 ∨ d (Sum.inr i) = 0)
    (he : ∀ i, e (Sum.inl i) = 0 ∨ e (Sum.inr i) = 0)
    (hw : weight d = weight e) : d = e := by
  ext (i | i) <;> have hi := congrFun hw i <;> unfold weight at hi <;>
    specialize hd i <;> specialize he i <;> omega

private noncomputable def laurent (ϖ : O) (m : Fin N → ℕ) :
    Poly O N →+* AddMonoidAlgebra O (Fin N → ℤ) :=
  eval₂Hom AddMonoidAlgebra.singleZeroRingHom fun v =>
    match v with
    | Sum.inl i => AddMonoidAlgebra.single (Pi.single i 1) 1
    | Sum.inr i => AddMonoidAlgebra.single (-(Pi.single i 1)) (ϖ ^ m i)

private theorem laurent_annihilates (ϖ : O) (m : Fin N → ℕ) :
    ciIdeal ϖ m ≤ RingHom.ker (laurent ϖ m) := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, ciRelator, map_sub, map_mul, laurent,
    eval₂Hom_X', eval₂Hom_X', eval₂Hom_C]
  simp [AddMonoidAlgebra.single_mul_single]

variable [IsDomain O]

private theorem laurent_monomial (ϖ : O) (m : Fin N → ℕ) (hϖ : ϖ ≠ 0)
    (d : Powers N) (a : O) (ha : a ≠ 0) :
    ∃ c : O, c ≠ 0 ∧ laurent ϖ m (monomial d a) = AddMonoidAlgebra.single (weight d) c := by
  induction d using Finsupp.induction with
  | zero =>
    refine ⟨a, ha, ?_⟩
    rw [← C_apply, laurent, eval₂Hom_C, show weight (0 : Powers N) = 0 by ext; simp [weight]]
    rfl
  | single_add v n d _ _ ih =>
    obtain ⟨c, hc, he⟩ := ih
    rw [monomial_single_add, map_mul, map_pow, he, laurent, eval₂Hom_X']
    cases v with
    | inl i =>
      refine ⟨1^n * c, by simp [hc], ?_⟩
      rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]
      congr 1
      ext j
      simp [weight, Finsupp.single_apply, Pi.single_apply, eq_comm]
      split <;> omega
    | inr i =>
      refine ⟨(ϖ ^ m i)^n * c, mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hϖ)) hc, ?_⟩
      rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]
      congr 1
      ext j
      simp [weight, Finsupp.single_apply, Pi.single_apply, eq_comm]
      split <;> omega

/-- At each occupied weight exactly one coefficient contributes. -/
private theorem detect (ϖ : O) (m : Fin N → ℕ) (hϖ : ϖ ≠ 0)
    {g : Poly O N} (hg : isPairFree g) (he : laurent ϖ m g = 0) : g = 0 := by
  by_contra h
  obtain ⟨d, hd⟩ := support_nonempty.mpr h
  obtain ⟨c, hc, hcd⟩ := laurent_monomial ϖ m hϖ d _ (mem_support_iff.mp hd)
  apply hc
  have hcoeff := congrArg (fun u : AddMonoidAlgebra O (Fin N → ℤ) => u.coeff (weight d)) he
  rw [g.as_sum] at hcoeff
  rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single_of_mem d hd] at hcoeff
  · simpa [hcd] using hcoeff
  · intro e he' hne
    obtain ⟨a, _, ha⟩ := laurent_monomial ϖ m hϖ e _ (mem_support_iff.mp he')
    have hwd : weight e ≠ weight d := fun hw =>
      hne (weight_injective (hg e he') (hg d hd) hw)
    simp [ha, hwd]

private theorem domain_normal_form (ϖ : O) (m : Fin N → ℕ) (hϖ : ϖ ≠ 0) :
    IsDomain (Poly O N ⧸ ciIdeal ϖ m) ∧
      ∀ f : Poly O N, ∃! g : Poly O N, isPairFree g ∧
        Ideal.Quotient.mk (ciIdeal ϖ m) g = Ideal.Quotient.mk (ciIdeal ϖ m) f := by
  let I := ciIdeal ϖ m
  let q := Ideal.Quotient.mk I
  let φ := Ideal.Quotient.lift I (laurent ϖ m) (fun _ hx => laurent_annihilates ϖ m hx)
  have uniq {f g : Poly O N} (hf : isPairFree f) (hg : isPairFree g)
      (he : φ (q f) = φ (q g)) : f = g := by
    apply sub_eq_zero.mp
    apply detect ϖ m hϖ
    · intro d hd
      exact (Finset.mem_union.mp (support_sub _ f g hd)).elim (hf d) (hg d)
    · rw [map_sub, sub_eq_zero]
      exact he
  constructor
  · apply Function.Injective.isDomain φ
    intro x y he
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨u, hu, hu'⟩ := reduce ϖ m f
    obtain ⟨v, hv, hv'⟩ := reduce ϖ m g
    rw [← hu', ← hv']
    exact congrArg q (uniq hu hv ((congrArg φ hu').trans (he.trans (congrArg φ hv'.symm))))
  · intro f
    obtain ⟨g, hg, he⟩ := reduce ϖ m f
    exact ⟨g, ⟨hg, he⟩, fun u hu => uniq hu.1 hg (congrArg φ (hu.2.trans he.symm))⟩

end PolynomialModel

open PolynomialModel

/-- The interpolation equation, the domain and normal form of the polynomial
model, and its two specializations. -/
theorem lem_6_2_complete_intersection_domain_and_interpolation_proved :
    (∀ (R : Type*) [CommRing R] (N : ℕ) (q z : R) (Φ₀ Φ Nt : Matrix (Fin N) (Fin N) R),
      Φ₀ * Nt = q • (Nt * Φ₀) → Φ * Nt = q • (Nt * Φ) →
      (Φ₀ + z • (Φ - Φ₀)) * Nt = q • (Nt * (Φ₀ + z • (Φ - Φ₀)))) ∧
    (∀ (O : Type*) [CommRing O] [IsDomain O] (N : ℕ) (ϖ : O) (m : Fin N → ℕ),
      ϖ ≠ 0 →
      IsDomain (MvPolynomial (Fin N ⊕ Fin N) O ⧸ ciIdeal ϖ m) ∧
      ∀ f : MvPolynomial (Fin N ⊕ Fin N) O,
        ∃! g : MvPolynomial (Fin N ⊕ Fin N) O,
          isPairFree g ∧
          Ideal.Quotient.mk (ciIdeal ϖ m) g = Ideal.Quotient.mk (ciIdeal ϖ m) f) ∧
    (∀ (O : Type*) [CommRing O] (N : ℕ) (ϖ : O) (b : Fin N → ℕ),
      (∀ f ∈ ciIdeal ϖ (fun i => b i + 2), evalScalar ϖ b f = 0) ∧
      (∀ f ∈ ciIdeal ϖ (fun i => b i + 2), evalDiag ϖ b f = 0) ∧
      (∀ (i j : Fin N) (a : O),
        evalScalar ϖ b (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) *
          MvPolynomial.C a) = ϖ ^ (b j + 2) * a ∧
        ϖ ^ (b j) * evalDiag ϖ b (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) *
          MvPolynomial.C a) = ϖ ^ (b i) * (ϖ ^ (b j + 2) * a))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ N q z A B T hA hB
    rw [add_mul, smul_mul_assoc, sub_mul, hB, hA, mul_add, mul_smul_comm, mul_sub,
      smul_add, ← smul_sub, smul_comm z q]
  · intro O _ _ N ϖ m hϖ
    exact domain_normal_form ϖ m hϖ
  · intro O _ N ϖ b
    have hs : ciIdeal ϖ (fun i => b i + 2) ≤ RingHom.ker (evalScalar ϖ b) := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      simp [evalScalar, ciRelator, pow_succ, mul_comm]
    have hd : ciIdeal ϖ (fun i => b i + 2) ≤ RingHom.ker (evalDiag ϖ b) := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      simp [evalDiag, ciRelator, pow_succ]
    refine ⟨fun _ hf => hs hf, fun _ hf => hd hf, ?_⟩
    intro i j a
    simp only [evalScalar, evalDiag, map_mul, eval₂Hom_X', eval₂Hom_C, RingHom.id_apply,
      pow_succ]
    constructor <;> ring

end Rank2CMPurity
