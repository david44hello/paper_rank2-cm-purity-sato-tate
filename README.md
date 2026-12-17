# Sato–Tate Breaks Free of Geometry over CM Fields with One Field Test

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v201` (December 17, 2026)  
**Zenodo Concept DOI:** [10.5281/zenodo.25317707](https://doi.org/10.5281/zenodo.25317707)  
**Hexagon:** [hexagon:2612.03298](https://hexagonmath.org/2612.03298)

This repository contains the frozen manuscript (`v201`), public LaTeX source, pure-Mathlib Lean 4 formalization companion (`lean/` and `comparator/`), and `TauCeti` deepening companion (`lean_tauceti/`) for *Sato–Tate Breaks Free of Geometry over CM Fields with One Field Test*.

## Summary

For a strongly irreducible regular very weakly compatible system of rank two over a CM number field `F`, we establish a field criterion for purity in arbitrary weight: the system is pure if and only if the intersection of its projective Frobenius trace field `K` with the normal closure of `F` is totally real (in particular, a single real embedding of `K` suffices). Under this criterion we prove potential cuspidal automorphy of every symmetric power and the Sato–Tate law in every Frobenius class of every finite Galois CM extension, without imposing parallel weight, parity, ordinarity, conjugate self-duality, or a geometric/automorphic origin.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/rank2_cm_purity_sato_tate_v201.pdf` | Frozen `v201` manuscript PDF (26 pages) |
| `paper/rank2_cm_purity_sato_tate.tex` | Public LaTeX source for `v201` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`Rank2CMPurity`, `14` mapped declarations: `8` unconditional core engines + `2` consistency witnesses + `4` conditional assemblies, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `lean_tauceti/` | `TauCeti` (`rev 040e460d`) deepening companion (`Rank2CMPurityTauCeti`, `20` unconditional declarations discharging Chebotarev CM prime supply, coefficients-only trace field, residual transfer, Brauer induction/Frobenius reciprocity, and Haar Sato–Tate moments, `0` custom axioms) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

| Companion / Category | Declarations | Status |
| --- | ---: | --- |
| `lean/` — Unconditional Pure-Mathlib Core Engines | 8 | `PROVED` (Lean's three standard axioms alone) |
| `lean/` — Constructive Consistency Witnesses | 2 | `PROVED` (non-vacuity on nontrivial `ℚ(i) ⊆ ℂ` model) |
| `lean/` — Conditional Main-Theorem & Pipeline Assemblies | 4 | `PROVED GIVEN` explicit typed arithmetic-geometry and automorphic interfaces |
| `lean_tauceti/` — `TauCeti` Deepening Companion | 20 | `PROVED` (Lean's three standard axioms alone, over `TauCeti` rev `040e460d`) |

The pure-Mathlib core (`lean/`) formalizes the paper's self-contained algebraic, number-theoretic, commutative-algebraic, and combinatorial engines (projective Frobenius traces and CM Galois intersection, signed-digit inertia rigidity and `Sym^a` dual-jump matching, weight-zero induction shifts and Laurent-polynomial extremal multiset recovery, parity-corrected `G_N` alternating polarization, complete-intersection domain and Frobenius-monodromy interpolation, parahoric index nonvanishing and finite Bruhat / partition-dominance string counting, Deligne–Langlands power-limit purity, and Grothendieck-group Brauer positivity with trace-zero adjoint reality descent). The four conditional assemblies wire these engines into explicit typed interfaces encapsulating the cited automorphy-lifting, base-change, local-global compatibility, and analytic steps of the paper. The `lean_tauceti/` deepening companion additionally discharges the `NumberField`/`IsCMField` Chebotarev prime supply, coefficients-only trace field, finite residual transfer, integral Brauer induction, Frobenius reciprocity, and compact/circle Haar Sato–Tate moment steps.

See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), [`comparator/README.md`](comparator/README.md), and [`lean_tauceti/README.md`](lean_tauceti/README.md) for verification instructions and theorem-by-theorem scope disclosures.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && lake build Rank2CMPurity && lake env lean PrintAxioms.lean)
(cd lean_tauceti && lake build Rank2CMPurityTauCeti && lake env lean PrintAxioms.lean)
```

For the sandboxed comparator check (`nanoda 0.4.32`), see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, `TauCeti` deepening companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, `lean_tauceti/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
