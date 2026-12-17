-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.RepresentationTheory.Induction.Brauer.Induction
public import TauCeti.RepresentationTheory.Induction.Brauer.Characterization
public import TauCeti.RepresentationTheory.Induction.Monomial
public import TauCeti.RepresentationTheory.Compact.Intertwiner.Dimension
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Solvable

/-!
# TauCeti Deepening: Integral Brauer Induction (§7.4, §8.1) and Compact-Group Haar Vanishing (§7.3–7.4)

Discharges two major external representation-theoretic inputs of
*Purity, potential automorphy and Sato–Tate in rank two over CM fields from projective Frobenius traces*
from Lean's three standard foundations via `TauCeti`:

1. **Integral Brauer Induction (`[SeR, §10.5, Theorems 19–20]`):** For any finite Galois group `G`
   over an algebraically closed field of characteristic zero, every finite-dimensional character
   (including the trivial character `1_G` in Section 8.1 and every irreducible factor of a conjugacy-class
   indicator in Section 7.4) lies in the integer span of characters induced from elementary subgroups,
   every elementary subgroup is nilpotent (hence solvable), and every irreducible character of an
   elementary subgroup is monomial (induced from a one-dimensional linear character of a subgroup).
2. **Compact-Group Haar Fiber Orthogonality (Sections 7.3–7.4):** On any compact topological group `G`
   (such as `SU(2)`), the normalized Haar integral of the character of any continuous finite-dimensional
   complex representation vanishes if and only if the representation has no nonzero `G`-invariants,
   while the `L²` pairing against any unitary character counts continuous intertwiners and the constant
   character integrates to `1`.
-/

public section

open MeasureTheory TauCeti

namespace Rank2CMPurityTauCeti

universe u

/-- Sections 7.4 & 8.1 (`[SeR, §10.5, Theorems 19–20]`): Integral Brauer induction into elementary
subgroups, solvability of every elementary subgroup (via nilpotency), monomiality of every
irreducible character of an elementary subgroup (induction from a linear character of a subgroup),
and Brauer's characterization of virtual characters on finite groups over an algebraically closed
field of characteristic zero. -/
theorem tauceti_brauer_induction_solvable_monomial
    {k G : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [Finite G] :
    (∀ V : FDRep k G,
      V.character ∈ ClassFunction.indCharacterSpanInt k G (fun E => IsElementary E)) ∧
    (ClassFunction.indVirtualCharacters k G (fun E => IsElementary E) =
      virtualCharacters k G) ∧
    (∀ E : Subgroup G, IsElementary E → Group.IsNilpotent E ∧ Group.IsSolvable E) ∧
    (∀ (E : Subgroup G), IsElementary E →
      ∀ (W : FDRep k E) [CategoryTheory.Simple W],
        ∃ (H : Subgroup E) (χ : H →* kˣ),
          W.character = Subgroup.indClassFun H (fun h => (χ h : k))) ∧
    (∀ {f : G → k}, f ∈ ClassFunction k G →
      (f ∈ virtualCharacters k G ↔
        ∀ E : Subgroup G, IsElementary E → (fun e : E => f e) ∈ virtualCharacters k E)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V
    exact ClassFunction.character_mem_indCharacterSpanInt_isElementary V
  · exact ClassFunction.indVirtualCharacters_eq_virtualCharacters_isElementary
  · intro E hE
    have : Group.IsNilpotent E := hE.isNilpotent
    exact ⟨this, inferInstance⟩
  · intro E hE W _
    have : Group.IsNilpotent E := hE.isNilpotent
    exact FDRep.exists_character_eq_indClassFun_of_isNilpotent W
  · intro f hf
    exact mem_virtualCharacters_iff_forall_comp_subtype_isElementary hf

/-- Sections 7.3–7.4 (Sato–Tate compact-group Haar fiber orthogonality): For any compact
topological group `G` (e.g. `SU(2)`) with normalized Haar probability measure `haarProb G`:
(1) the Haar integral of the character of a continuous finite-dimensional complex representation
vanishes if and only if its space of `G`-invariants is trivial (killing every nontrivial
irreducible `Sym^a`, `a ≥ 1`, on each determinant fiber);
(2) for any unitary continuous representation `π` and continuous `ρ`, the `L²` Haar pairing
`∫ conj(χ_π) · χ_ρ d(haarProb G)` equals `dim Hom_G(π, ρ)`;
(3) the constant character `1` (degree `a = 0`) integrates to `1`. -/
theorem tauceti_sato_tate_compact_haar_fiber_orthogonality
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    (∀ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
      (ρ : ContRepresentation ℂ G W) (hρ : Continuous ρ),
      (∫ g, ContRepresentation.character ρ hρ g ∂haarProb G = 0) ↔
        ContRepresentation.invariants ρ = ⊥) ∧
    (∀ {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
      [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
      (π : ContRepresentation ℂ G V) (ρ : ContRepresentation ℂ G W)
      (hπ : Continuous π) (hρ : Continuous ρ),
      ContRepresentation.IsUnitary π →
      ∫ g, (starRingEnd ℂ) (ContRepresentation.character π hπ g) *
        ContRepresentation.character ρ hρ g ∂haarProb G =
        (Module.finrank ℂ (ContIntertwiningMap π ρ) : ℂ)) ∧
    (∫ _g : G, (1 : ℂ) ∂haarProb G = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro W _ _ _ ρ hρ
    exact ContRepresentation.integral_character_eq_zero_iff ρ hρ
  · intro V W _ _ _ _ _ _ π ρ hπ hρ hunit
    exact ContRepresentation.integral_star_character_mul_eq_finrank_contIntertwiningMap
      π ρ hπ hρ hunit
  · simp

end Rank2CMPurityTauCeti
