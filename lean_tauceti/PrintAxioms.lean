-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import Rank2CMPurityTauCeti

-- Module 1: Chebotarev CM Prime Supply (Lemma 2.1(i)-(iii))
#check @Rank2CMPurityTauCeti.projective_real
#print axioms Rank2CMPurityTauCeti.projective_real
#check @Rank2CMPurityTauCeti.trace_field_totally_real
#print axioms Rank2CMPurityTauCeti.trace_field_totally_real
#check @Rank2CMPurityTauCeti.cm_subfield_real
#print axioms Rank2CMPurityTauCeti.cm_subfield_real
#check @Rank2CMPurityTauCeti.cm_intersection_real
#print axioms Rank2CMPurityTauCeti.cm_intersection_real
#check @Rank2CMPurityTauCeti.cm_frobenius_lift
#print axioms Rank2CMPurityTauCeti.cm_frobenius_lift
#check @Rank2CMPurityTauCeti.inertia_one_of_fixed
#print axioms Rank2CMPurityTauCeti.inertia_one_of_fixed
#check @Rank2CMPurityTauCeti.density_filtered
#print axioms Rank2CMPurityTauCeti.density_filtered
#check @Rank2CMPurityTauCeti.reduction_fixed
#print axioms Rank2CMPurityTauCeti.reduction_fixed
#check @Rank2CMPurityTauCeti.cm_prime_supply
#print axioms Rank2CMPurityTauCeti.cm_prime_supply
#check @Rank2CMPurityTauCeti.cm_prime_selection
#print axioms Rank2CMPurityTauCeti.cm_prime_selection

-- Module 1b: Coefficients-Only Lemma 2.1(i)-(ii) Generalization
#check @Rank2CMPurityTauCeti.trace_field_of_polynomials
#print axioms Rank2CMPurityTauCeti.trace_field_of_polynomials
#check @Rank2CMPurityTauCeti.cm_intersection_embedding
#print axioms Rank2CMPurityTauCeti.cm_intersection_embedding
#check @Rank2CMPurityTauCeti.cm_intersection_iff_lift
#print axioms Rank2CMPurityTauCeti.cm_intersection_iff_lift

-- Module 2: Finite Residual Chebotarev Transfer (§2.1(iii) -> §2.2)
#check @Rank2CMPurityTauCeti.conjugate_trace_ratio
#print axioms Rank2CMPurityTauCeti.conjugate_trace_ratio
#check @Rank2CMPurityTauCeti.residual_projective_transfer
#print axioms Rank2CMPurityTauCeti.residual_projective_transfer
#check @Rank2CMPurityTauCeti.residual_ratio_equation
#print axioms Rank2CMPurityTauCeti.residual_ratio_equation

-- Module 3: Integral Brauer Induction & Compact-Group Haar Vanishing (§7.3-7.4, §8.1)
#check @Rank2CMPurityTauCeti.tauceti_brauer_induction_solvable_monomial
#print axioms Rank2CMPurityTauCeti.tauceti_brauer_induction_solvable_monomial
#check @Rank2CMPurityTauCeti.tauceti_sato_tate_compact_haar_fiber_orthogonality
#print axioms Rank2CMPurityTauCeti.tauceti_sato_tate_compact_haar_fiber_orthogonality

-- Module 4: Brauer Frobenius Reciprocity & Circle/Finite Haar Moments (§7.3-7.4, §8.1)
#check @Rank2CMPurityTauCeti.tauceti_brauer_frobenius_reciprocity_sum
#print axioms Rank2CMPurityTauCeti.tauceti_brauer_frobenius_reciprocity_sum
#check @Rank2CMPurityTauCeti.tauceti_sato_tate_circle_and_finite_moments
#print axioms Rank2CMPurityTauCeti.tauceti_sato_tate_circle_and_finite_moments
