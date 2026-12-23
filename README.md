# Sato–Tate Breaks Free of Geometry over CM Fields with One Field Test

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Version:** v2
**Permanent record:** https://mathpreprints.org/SIVBH.WNEAA
**Zenodo DOI (v2):** https://doi.org/10.5281/zenodo.25548883
**Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25317707
**Hexagon preprint:** https://hexagonmath.org/2612.03298
**Timestamp proofs:** https://github.com/david44hello/paper_rank2-cm-purity-sato-tate/tree/main/timestamps

[Read the v2 paper](paper/rank2_cm_purity_sato_tate_v2.pdf) · [v2 LaTeX source](paper/rank2_cm_purity_sato_tate_v2.tex)

## Abstract

Let F be a CM number field and let R be a strongly irreducible regular very weakly compatible system of rank two over F. We give a field criterion for purity in arbitrary weight. Let K be generated over the rationals by the squared traces of the good Frobenius elements divided by their determinants. Then R is pure if and only if the intersection of K with the normal closure of F is totally real. In this case K itself is totally real. In particular a single real embedding of K suffices. Under this criterion we prove potential cuspidal automorphy of every symmetric power and the Sato–Tate law in every Frobenius class of every finite Galois CM extension. We impose no parallel weight, parity, ordinarity or conjugate self-duality hypothesis. The systems need not come from geometry or automorphic forms. The argument starts from a single regular crystalline representation at a sufficiently large unramified prime acting by complex conjugation on the ground field. If the residual image contains the special linear group over the prime field and the projective traces on inertia above the prime lie in the prime field, we obtain potential automorphy, companions at every coefficient prime and purity of the good Frobenius polynomials. The key is that the inertia ratios determine signed differences of labelled weights. Frobenius symmetry of the ratios forces the local duality needed for automorphy lifting before any purity or compatible family is known.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_rank2-cm-purity-sato-tate/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 10 of 14 checked statements are proved unconditionally (8 core algebraic, signed-digit, Laurent-polynomial, complete-intersection, parahoric, power-limit, and Brauer/adjoint engines across Lemma 2.1, Lemma 2.2, Sections 2.4–3.4, Proposition 5.1, Lemma 6.2, Sections 6.3–6.4, Section 7.1, and Section 8, plus 2 interface-consistency witnesses), and 4 (conditional assemblies of Propositions 4.1, 5.1, 6.1, 6.3 and Theorems A–C) are proved conditionally from explicit interfaces containing both cited automorphy-lifting, base-change, local-global compatibility, and analytic inputs and unformalized steps of this paper (including lifting/extraction, fixed-vector/projector patching, the Theorem B implication, and local-compatibility constructions from Sections 4–8) passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems A–C and Propositions 4.1, 5.1, 6.1, and 6.3 themselves are not formalized in Lean as stated.

## License

- **Manuscript and LaTeX source (`paper/`):** All rights reserved.
- **Lean 4 formalization (`lean/`):** Licensed under the Apache License, Version 2.0 (see `LICENSE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:21:12 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981263** (`2026-12-23 02:36:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
