# Normal and commensurated subgroups of CAT(0) groups, stationary Busemann rigidity, and flat rank three

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Preprint (MathPreprints):** [https://mathpreprints.org/WHJLN.ZSFBH](https://mathpreprints.org/WHJLN.ZSFBH)
**Zenodo (v1):** [https://doi.org/10.5281/zenodo.25561546](https://doi.org/10.5281/zenodo.25561546) (all versions: [https://doi.org/10.5281/zenodo.25561545](https://doi.org/10.5281/zenodo.25561545))
**GitHub (v1):** [https://github.com/david44hello/paper_subcommensurated-stationary-busemann-rank3/tree/v1](https://github.com/david44hello/paper_subcommensurated-stationary-busemann-rank3/tree/v1)
**Companions:** [Paper 1](https://mathpreprints.org/TNMLC.MDGSW) ([doi:10.5281/zenodo.25537969](https://doi.org/10.5281/zenodo.25537969)) · [Paper 2](https://mathpreprints.org/JMRKW.NVWBM) ([doi:10.5281/zenodo.25542040](https://doi.org/10.5281/zenodo.25542040)) · [Paper 3](https://mathpreprints.org/TBRBP.SXVCL) ([doi:10.5281/zenodo.25545945](https://doi.org/10.5281/zenodo.25545945)) · [Paper 4](https://mathpreprints.org/BRQGQ.SMPJC) ([doi:10.5281/zenodo.25552526](https://doi.org/10.5281/zenodo.25552526))

## Abstract

We advance the strong Tits alternative for subgroups of CAT(0) groups in three directions. First, for an arbitrary CAT(0) group Gamma acting geometrically on a proper CAT(0) space X of arbitrary flat rank (not assumed geodesically complete), we prove that every subgroup H <= Gamma (not assumed finitely generated) connected to Gamma — or to any convex-cocompact subgroup of Gamma, such as the centralizer of a finite subset — by a finite commensurated chain H = H_0 < H_1 < ... < H_r is virtually abelian or contains a nonabelian free subgroup F_2. In particular, every normal subgroup, every finite-subnormal subgroup, and every commensurated subgroup of any CAT(0) group satisfies the Tits alternative. The proof combines a nondiscrete commensurated inheritance lemma for rank-one isometries with our metric-current-free mixed-factor product reduction and nondiscrete boundary alternative on non-rank-one factors (with a completely Cavallucci-Lytchak-Stadler-free version whenever non-rank-one factors have admissible Tits components), and we show by an explicit PSL_2(R) example that nondiscrete inheritance fails for s-normal subgroups even when all conjugate intersections are unbounded. Second, we prove a metric-current-free and Cavallucci-Lytchak-Stadler-free stationary Busemann rigidity theorem in arbitrary flat rank: for a minimal closed convex carrier V subset X with finite geometric Tits dimension and no fixed point in the boundary of V, every nonatomic mu-stationary probability measure lambda supported on a visually compact pairwise angularly antipodal subset K of the boundary has nonnegative averaged Busemann drift kappa_mu(lambda) >= 0, with equality if and only if the Busemann function b_{w,o}|_V vanishes identically on supp(lambda), yielding an exact isometric half-line embedding V x [0, infinity) -> X and dropping moving-basepoint asymptotic-cone compact dimension by at least one; moreover, if K has no finite H-orbit and F_2 is not contained in H, then the limit set of H is orthogonal to K and kappa_mu(lambda) = 0 hold automatically. Third, in flat rank at most three, this yields the strong Tits alternative for every subgroup preserving any nonempty visually compact pairwise angularly antipodal boundary subset K and completely eliminates the equatorial-pole branch (K_0 nonempty), forcing K_0 = empty and a strict global angular circumradius gap rho_S > pi/2 unconditionally. In the sole surviving regime (K_0 = empty), we exclude rank-one joining lines between support points, prove uniform positivity of asymptotic slopes and properness of the nu-averaged Busemann potential F_nu, establish the exact equivariant sublevel boundary and canonical midpoint for non-joined antipodal pairs, and establish a one-dimensional broken-development circle envelope for finite-shape 2-dimensional spherical polyhedral boundaries together with sharpness examples.

## Contents

- `paper/subcommensurated_stationary_busemann_rank3_v1.pdf`: compiled PDF (`26` pages, v1).
- `paper/subcommensurated_stationary_busemann_rank3.tex`: standalone LaTeX source (self-contained bibliography, no external figures).
- `timestamps/`: cryptographic timestamp proofs (RFC 3161 + OpenTimestamps) committed immediately upon publication.
- `CITATION.cff` and `SHA256SUMS`: citation metadata and file checksums.

## Build

```bash
cd paper
pdflatex -interaction=nonstopmode subcommensurated_stationary_busemann_rank3.tex
pdflatex -interaction=nonstopmode subcommensurated_stationary_busemann_rank3.tex
pdflatex -interaction=nonstopmode subcommensurated_stationary_busemann_rank3.tex
```

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 10:29:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

## Acknowledgments

This work was done overwhelmingly by AI models, under author's supervision and steer, variously using Anthropic's Claude, OpenAI's ChatGPT and Google's Gemini. The author assumes full responsibility for the correctness of this manuscript.

## Rights

All rights reserved. Copyright (C) 2026 Dave Goel.
