-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span

/-!
# Core Definitions for Rank-Two CM Purity from Projective Frobenius Traces

Defines the mathematical primitives, algebraic constructions, and explicit
external-literature interfaces for formalizing:
* Lemma 2.1 (projective Frobenius traces and CM Galois intersection criterion),
* Lemma 2.2 (signed-digit rigidity, opposite-sum parity, and Sym^a dual-jump matching),
* Sections 2.4 & 5 / Proposition 5.1 (weight-zero induction shifts and Laurent multiset recovery),
* Sections 3.2 & 3.4 (parity-corrected alternating polarization and G_N homomorphism),
* Section 6.1 / Lemma 6.2 (complete-intersection domain and Frobenius-monodromy interpolation),
* Sections 6.3–6.4 / Propositions 6.1 & 6.3 (parahoric index, Bruhat matrices, partition dominance),
* Section 7 / Theorems A & B (Deligne–Langlands power-limit purity, potential automorphy, Sato–Tate),
* Section 8 / Theorem C (Brauer positivity, trace-zero adjoint reality descent, single-member bootstrap).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Rank2CMPurity

/-! ### Section 1 & 2.1: Projective Frobenius Traces -/

/-- Projective Frobenius trace `(α + β)^2 / (α * β)` of a quadratic Frobenius polynomial
with roots `α, β ∈ ℂ`. -/
noncomputable def projTrace (α β : ℂ) : ℂ :=
  (α + β) ^ 2 / (α * β)

/-! ### Section 2.2–2.3: Signed-Digit Indexing and Inertia Sums -/

/-- Cyclic predecessor index on `{0, ..., f - 1}`: `0 ↦ f - 1` and `j + 1 ↦ j`. -/
def prevIdx (f j : ℕ) : ℕ :=
  if j = 0 then f - 1 else j - 1

/-- Base-`p` signed-digit sum `∑_{j=0}^{f-1} d(j) p^j`. -/
def signedDigitSum (p f : ℕ) (d : ℕ → ℤ) : ℤ :=
  ∑ j ∈ Finset.range f, d j * (p : ℤ) ^ j

/-! ### Section 2.4 & 5: Weight-Zero Shifts and Multiset Sums -/

/-- Labelled Hodge–Tate multiset `{a * h + i * m : 0 ≤ i ≤ a}` of `Sym^a` for a rank-two
representation with labels `{h, h + m}`. -/
def symLabels (a : ℕ) (h m : ℤ) : Multiset ℤ :=
  (((List.range (a + 1)).map (fun i => (a : ℤ) * h + (i : ℤ) * m)) : Multiset ℤ)

/-- Lower-half induction shifts `k_{i₀, b} = i₀ * (a + 1) * m + b - a * h` for
`0 ≤ i₀ < d / m` and `0 ≤ b < m`. -/
def lowerShifts (a d m : ℕ) (h : ℤ) : Multiset ℤ :=
  ((((List.range (d / m)).flatMap (fun i0 =>
      (List.range m).map (fun b =>
        ((i0 * (a + 1) * m + b : ℕ) : ℤ) - (a : ℤ) * h)))) : Multiset ℤ)

/-- Upper-half complementary induction shifts `N - 1 - a * w - k_{i₀, b}` with `N = 2 d (a + 1)`. -/
def upperShifts (a d m : ℕ) (h w : ℤ) : Multiset ℤ :=
  (lowerShifts a d m h).map (fun s => ((2 * d * (a + 1) - 1 : ℕ) : ℤ) - (a : ℤ) * w - s)

/-- Pairwise sum of two multisets of integers (multiplicative convolution in the Laurent ring). -/
def multisetAdd (A B : Multiset ℤ) : Multiset ℤ :=
  (A.product B).map (fun p => p.1 + p.2)

/-- Consecutive integer block `{offset, offset + 1, ..., offset + len - 1}` as a multiset. -/
def intBlock (offset len : ℕ) : Multiset ℤ :=
  (((List.range len).map (fun r => ((offset + r : ℕ) : ℤ))) : Multiset ℤ)

/-! ### Section 3.2: Parity Exponent for Alternating Polarization -/

/-- Parity correction exponent `b_a`: `0` when `a` is odd, `1` when `a` is even. -/
def bParity (a : ℕ) : ℕ :=
  if a % 2 = 1 then 0 else 1

/-! ### Section 6.1: Complete-Intersection Ring for Local Lattice Interpolation -/

/-- The `i`-th defining relation `t_i u_i - ϖ^{m_i}` in `O[t_1, ..., t_N, u_1, ..., u_N]`. -/
noncomputable def ciRelator {O : Type*} [CommRing O] {N : ℕ}
    (ϖ : O) (m : Fin N → ℕ) (i : Fin N) : MvPolynomial (Fin N ⊕ Fin N) O :=
  MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i) - MvPolynomial.C (ϖ ^ m i)

/-- The ideal `(t_i u_i - ϖ^{m_i} : 1 ≤ i ≤ N)` inside `O[t_i, u_i]`. -/
noncomputable def ciIdeal {O : Type*} [CommRing O] {N : ℕ}
    (ϖ : O) (m : Fin N → ℕ) : Ideal (MvPolynomial (Fin N ⊕ Fin N) O) :=
  Ideal.span (Set.range (ciRelator ϖ m))

/-- A polynomial in `O[t_i, u_i]` is pair-free if no monomial in its support contains
both `t_i` and `u_i` for any index `i`. -/
def isPairFree {O : Type*} [CommRing O] {N : ℕ}
    (g : MvPolynomial (Fin N ⊕ Fin N) O) : Prop :=
  ∀ d ∈ g.support, ∀ i : Fin N, d (Sum.inl i) = 0 ∨ d (Sum.inr i) = 0

/-- Scalar specialization homomorphism `(t_i, u_i) ↦ (ϖ, ϖ^{b_i + 1})`. -/
noncomputable def evalScalar {O : Type*} [CommRing O] {N : ℕ}
    (ϖ : O) (b : Fin N → ℕ) : MvPolynomial (Fin N ⊕ Fin N) O →+* O :=
  MvPolynomial.eval₂Hom (RingHom.id O) (fun v =>
    match v with
    | Sum.inl _ => ϖ
    | Sum.inr i => ϖ ^ (b i + 1))

/-- Diagonal lattice-change specialization homomorphism `(t_i, u_i) ↦ (ϖ^{b_i + 1}, ϖ)`. -/
noncomputable def evalDiag {O : Type*} [CommRing O] {N : ℕ}
    (ϖ : O) (b : Fin N → ℕ) : MvPolynomial (Fin N ⊕ Fin N) O →+* O :=
  MvPolynomial.eval₂Hom (RingHom.id O) (fun v =>
    match v with
    | Sum.inl i => ϖ ^ (b i + 1)
    | Sum.inr _ => ϖ)

/-! ### Section 6.3–6.4: Parahoric Index and Partition Dominance -/

/-- Index `[P_j : I] = ∏_{i=1}^j (1 + q + ... + q^{i-1})` of an Iwahori subgroup inside the
standard parahoric subgroup of block type `(j, 1, ..., 1)`. -/
def parahoricIndex (q j : ℕ) : ℕ :=
  ∏ i ∈ Finset.range j, ∑ r ∈ Finset.range (i + 1), q ^ r

/-- Decreasing-order dominance relation `λ ⊴ μ` on partitions represented as lists of positive
integers: equal total sum and every prefix sum of `λ` is at most that of `μ`. -/
def partitionDominated (lam mu : List ℕ) : Prop :=
  lam.Pairwise (· ≥ ·) ∧
  mu.Pairwise (· ≥ ·) ∧
  (∀ x ∈ lam, 1 ≤ x) ∧
  (∀ x ∈ mu, 1 ≤ x) ∧
  lam.sum = mu.sum ∧
  (∀ k : ℕ, (lam.take k).sum ≤ (mu.take k).sum)

/-! ### Explicit Paper-Level Interfaces for Conditional Main-Theorem Assemblies -/

/-- Minimal data of a CM number field `F₀` with Galois CM normal closure `D ⊆ L`, central
complex conjugation `c`, and a rank-two regular very weakly compatible system `R` with good
places `GoodPlace`, Frobenius roots `(α_v, β_v)` (under each complex embedding `ι`), residue
cardinalities `q_v > 1`, and labelled Hodge–Tate weights `{h_τ, h_τ + m_τ}` (`m_τ > 0`). -/
structure Rank2CMSystem where
  Emb : Type
  conjEmb : Emb → Emb
  conjEmb_invol : ∀ τ, conjEmb (conjEmb τ) = τ
  hLabel : Emb → ℤ
  mGap : Emb → ℕ
  mGap_pos : ∀ τ, 0 < mGap τ
  GoodPlace : Type
  qCard : GoodPlace → ℝ
  qCard_gt_one : ∀ v, 1 < qCard v
  CoeffEmb : Type
  alpha : CoeffEmb → GoodPlace → ℂ
  beta : CoeffEmb → GoodPlace → ℂ
  alpha_ne_zero : ∀ ι v, alpha ι v ≠ 0
  beta_ne_zero : ∀ ι v, beta ι v ≠ 0
  LField : Type
  [LFieldInst : Field LField]
  DSub : Subfield LField
  KSub : Subfield LField
  cAut : LField ≃+* LField
  cAut_preserves_D : ∀ x ∈ DSub, cAut x ∈ DSub
  cAut_central_on_D : ∀ σ : LField ≃+* LField, (∀ x ∈ DSub, σ x ∈ DSub) →
    ∀ x ∈ DSub, cAut (σ x) = σ (cAut x)
  /-- Every generator `projTrace (α_v, β_v)` of `K` embeds into `KSub`, and real embeddings of
  `KSub` match reality of the complex projective traces. -/
  kTotallyReal : Prop
  kTotallyReal_iff_traces_real :
    kTotallyReal ↔ ∀ ι v, (projTrace (alpha ι v) (beta ι v)).im = 0
  kTotallyReal_implies_hasRealEmb :
    kTotallyReal →
      ∃ σ₀ : LField ≃+* LField, (∀ x ∈ DSub, σ₀ x ∈ DSub) ∧
        ∀ x ∈ KSub, σ₀ x ∈ DSub → cAut (σ₀ x) = σ₀ x

attribute [instance] Rank2CMSystem.LFieldInst

/-- Purity of weight `w : ℤ` in the sense of Section 1.1: at every good place `v` and every
complex embedding `ι`, both Frobenius roots have modulus `q_v^{w/2}`, and opposite Hodge–Tate
labels satisfy `h_τ + h_{cτ} + m_τ = w` with equal opposite gaps `m_{cτ} = m_τ`. -/
def Rank2CMSystem.IsPureOfWeight (sys : Rank2CMSystem) (w : ℤ) : Prop :=
  (∀ ι v, ‖sys.alpha ι v‖ = sys.qCard v ^ ((w : ℝ) / 2) ∧
          ‖sys.beta ι v‖ = sys.qCard v ^ ((w : ℝ) / 2)) ∧
  (∀ τ, sys.mGap (sys.conjEmb τ) = sys.mGap τ ∧
        sys.hLabel τ + sys.hLabel (sys.conjEmb τ) + (sys.mGap τ : ℤ) = w)

/-- Purity of `sys` for some integer weight `w`. -/
def Rank2CMSystem.IsPure (sys : Rank2CMSystem) : Prop :=
  ∃ w : ℤ, sys.IsPureOfWeight w

/-- `K ∩ D` is totally fixed by complex conjugation `c` across all automorphisms preserving `D`. -/
def Rank2CMSystem.KInterDTotallyReal (sys : Rank2CMSystem) : Prop :=
  ∀ σ : sys.LField ≃+* sys.LField, (∀ x ∈ sys.DSub, σ x ∈ sys.DSub) →
    ∀ x ∈ sys.KSub ⊓ sys.DSub, sys.cAut (σ x) = σ x

/-- `K` has at least one real embedding on `K ∩ D`. -/
def Rank2CMSystem.KHasOneRealEmbOnD (sys : Rank2CMSystem) : Prop :=
  ∃ σ₀ : sys.LField ≃+* sys.LField, (∀ x ∈ sys.DSub, σ₀ x ∈ sys.DSub) ∧
    ∀ x ∈ sys.KSub, σ₀ x ∈ sys.DSub → sys.cAut (σ₀ x) = σ₀ x

/-- Abstract single-representation datum for degree `a ≥ 1` (Section 1.2 & Sections 2–6),
collecting the Hodge–Tate parameters `(a, d, m, h, h', w)` and the numerical prime threshold
`p > max(13, 2 a C + 1, 2 (2 d (a + 1) + 1))`. -/
structure SingleRepDatum where
  a : ℕ
  a_pos : 1 ≤ a
  C : ℕ
  d : ℕ
  d_pos : 1 ≤ d
  d_even : Even d
  m : ℕ
  m_pos : 1 ≤ m
  m_dvd_d : m ∣ d
  p : ℕ
  p_prime : Nat.Prime p
  p_gt_13 : 13 < p
  p_gt_2aC : 2 * a * C + 1 < p
  p_gt_2N : 2 * (2 * d * (a + 1) + 1) < p
  hLow : ℤ
  hUp : ℤ
  w : ℤ
  complementary : hLow + hUp + (m : ℤ) = w

/-- Explicit external-literature interface for Propositions 4.1 & 5.1:
* `[BLGGT]` Theorems 3.1.2, 4.2.1, 4.3.1, Lemma A.2.1, Appendix A.2 (ordinary residual automorphy,
  polarized lifting, algebraic determinant weight),
* `[BCGNT]` Theorem 3.2.1 & Remark 3.2.2 (automorphy lifting in weight zero),
* `[AC]`/`[Hen]`/`[He]`/`[BH]`/`[HLTT]`/`[JS]` (solvable cyclic base change, local direct sum,
  and strong multiplicity one producing extracted infinity-label multisets `B_low`, `B_up`
  occupying distinct positions in `{0, ..., 2 d (a + 1) - 1}` with determinant-prescribed sums). -/
structure LiftingAndExtractionInputs (dat : SingleRepDatum) where
  weightZeroLifted : Prop
  splitAtPrescribedPrimes : Prop
  extractedCuspExists : Prop
  B_low : Multiset ℤ
  B_up : Multiset ℤ
  h_lift : weightZeroLifted ∧ splitAtPrescribedPrimes
  h_extract : weightZeroLifted →
    extractedCuspExists ∧
    B_low.card = dat.a + 1 ∧
    B_low.sum = (symLabels dat.a dat.hLow dat.m).sum ∧
    (multisetAdd (lowerShifts dat.a dat.d dat.m dat.hLow) B_low).Nodup ∧
    (∀ x ∈ multisetAdd (lowerShifts dat.a dat.d dat.m dat.hLow) B_low,
      0 ≤ x ∧ x < (2 * dat.d * (dat.a + 1) : ℤ)) ∧
    B_up.card = dat.a + 1 ∧
    B_up.sum = (symLabels dat.a dat.hUp dat.m).sum ∧
    (multisetAdd (upperShifts dat.a dat.d dat.m dat.hLow dat.w) B_up).Nodup ∧
    (∀ x ∈ multisetAdd (upperShifts dat.a dat.d dat.m dat.hLow dat.w) B_up,
      0 ≤ x ∧ x < (2 * dat.d * (dat.a + 1) : ℤ))

/-- Explicit external-literature interface for Propositions 6.1 & 6.3:
* `[MT]` Theorem 7.6 & Section 8, `[ACC]` Theorem 2.4.10 & Section 6.4, `[BCGNT]` Theorem 3.2.5
  (parahoric projector patching and single-component support transfer when `p ∤ [P_j : I]`),
* `[Va]` Theorems 1–2 (local-global monodromy dominance `galPartition r ⊴ autPartition r` on each
  of the `2 d` extracted orbit summands), with trivial monodromy (`galPartition idIdx = replicate (a+1) 1`)
  at the unramified tested place `v ∤ p`. -/
structure ParahoricAndSphericalInputs (dat : SingleRepDatum) where
  qNu : ℕ
  qNu_mod : qNu ≡ 1 [MOD dat.p]
  OrbitIdx : Type
  [orbitFin : Fintype OrbitIdx]
  idIdx : OrbitIdx
  galPartition : OrbitIdx → List ℕ
  autPartition : OrbitIdx → List ℕ
  h_varma : ∀ r : OrbitIdx, partitionDominated (galPartition r) (autPartition r)
  h_unram_id : galPartition idIdx = List.replicate (dat.a + 1) 1
  totalGalStrings_lt_p : (∑ r : OrbitIdx, (galPartition r).length) < dat.p
  parahoricFixedTransfer : Prop
  /-- Patching + Lemma 6.5 gives `P_j`-fixed vector transfer whenever `p ∤ [P_j : I]`,
  yielding at least `j = ∑_r len(galPartition r)` total automorphic strings. -/
  h_patch : ¬ (dat.p ∣ parahoricIndex qNu (∑ r : OrbitIdx, (galPartition r).length)) →
    parahoricFixedTransfer ∧
    (∑ r : OrbitIdx, (galPartition r).length) ≤ (∑ r : OrbitIdx, (autPartition r).length)

attribute [instance] ParahoricAndSphericalInputs.orbitFin

/-- Explicit external-literature interface for Theorems A & B on a rank-two CM system `sys`:
* `[ACC]` Lemma 7.1.3 & Chebotarev (Lemma 2.1(iii): positive-density supply of single-representation
  primes when `K ∩ D` is totally real, giving opposite-gap equality and determinant weight `2 w`),
* Propositions 4.1, 5.1, 6.1 + `[Va]` Theorem 1 + `[JS]` Part I Corollary 2.5 (for every `a ≥ 1`,
  `ι`, `v`, spherical symmetric-power realization giving the Jacquet–Shalika bound `≤ q_v^{f/2}`),
* `[ACC]` Proposition 6.5.13(2), `[Clo]` Théorème 3.13, `[SeR]` Theorems 19–20, `[Co]` Theorems 4.2–4.3,
  `[JSN]` Theorem 1.3, `[TaU]` Theorem A, `[SeA]` Ch. I Appendix Theorems 1–2 (potential cuspidal
  automorphy of every `Sym^a` with prescribed CM overfield and Sato–Tate in every Frobenius class). -/
structure FamilyPurityAndSatoTateInputs (sys : Rank2CMSystem) where
  w : ℤ
  potAutomorphyAllSym : Prop
  satoTateAllClasses : Prop
  h_det_and_labels : sys.KInterDTotallyReal →
    (∀ ι v, ‖sys.alpha ι v * sys.beta ι v‖ = sys.qCard v ^ (w : ℝ)) ∧
    (∀ τ, sys.mGap (sys.conjEmb τ) = sys.mGap τ ∧
          sys.hLabel τ + sys.hLabel (sys.conjEmb τ) + (sys.mGap τ : ℤ) = w)
  h_spherical_js_bound : sys.KInterDTotallyReal →
    ∀ ι v, ∀ a : ℕ, 1 ≤ a →
      ∃ f : ℕ, 1 ≤ f ∧ ∀ i : ℕ, i ≤ a →
        ‖((sys.alpha ι v * ((sys.qCard v ^ (-(w : ℝ) / 2) : ℝ) : ℂ)) ^ (a - i) *
          (sys.beta ι v * ((sys.qCard v ^ (-(w : ℝ) / 2) : ℝ) : ℂ)) ^ i) ^ f‖ ≤
          sys.qCard v ^ ((f : ℝ) / 2)
  h_thm_B : sys.IsPure → potAutomorphyAllSym ∧ satoTateAllClasses

/-- Explicit external-literature interface for Theorem C (single-representation bootstrap):
* Brauer induction `[SeR]` + solvable descent `[ACC]` Prop 6.5.13(2) producing virtual classes
  `C_ℓ` of norm `1` and dimension `2` in the Grothendieck group of irreducible `ℓ`-adic
  representations,
* Proposition 6.1 + `[Va]` Theorems 1–2 keeping all good places `v ∤ p` unramified,
* Trace-zero adjoint twist character `χ : G →* ℂˣ` with `χ^3 = 1` (determinant) and `χ^2 = 1`
  (self-duality), whose triviality forces a real embedding of `K` on `K ∩ D` so Theorem A applies. -/
structure SingleMemberBootstrapInputs (sys : Rank2CMSystem) where
  SimpleRep : Type
  repDim : SimpleRep → ℕ
  repDim_pos : ∀ s, 0 < repDim s
  brauerClass : SimpleRep →₀ ℤ
  h_brauer_norm : brauerClass.sum (fun _ c => c ^ 2) = 1
  h_brauer_dim : brauerClass.sum (fun s c => c * (repDim s : ℤ)) = 2
  GalG : Type
  [galGGroup : Group GalG]
  adjTwist : GalG →* ℂˣ
  h_adj_cube : ∀ g, adjTwist g ^ 3 = 1
  h_adj_sq : ∀ g, adjTwist g ^ 2 = 1
  allPrimeToPGoodUnramified : Prop
  semisimplifiedWeilAgreement : Prop
  h_local_compat : (∃! s₀ : SimpleRep, brauerClass = Finsupp.single s₀ 1 ∧ repDim s₀ = 2) →
    allPrimeToPGoodUnramified ∧ semisimplifiedWeilAgreement
  h_real_emb_from_adjoint : (∀ g, adjTwist g = 1) → sys.KHasOneRealEmbOnD

attribute [instance] SingleMemberBootstrapInputs.galGGroup

end Rank2CMPurity
