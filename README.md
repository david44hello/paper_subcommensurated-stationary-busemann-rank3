# The Tits Alternative Holds for Normal and Commensurated Subgroups of CAT(0) Groups

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/WHJLN.ZSFBH  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25643327  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25561545

## Abstract

We advance the strong Tits alternative for subgroups of CAT(0) groups in three directions. First, for an arbitrary CAT(0) group Gamma acting geometrically on a proper CAT(0) space X of arbitrary flat rank (not assumed geodesically complete), we prove that every subgroup H <= Gamma (not assumed finitely generated) connected to Gamma — or to any convex-cocompact subgroup of Gamma, such as the centralizer of a finite subset — by a finite commensurated chain H = H_0 < H_1 < ... < H_r is virtually abelian or contains a nonabelian free subgroup F_2. In particular, every normal subgroup, every finite-subnormal subgroup, and every commensurated subgroup of any CAT(0) group satisfies the Tits alternative. The proof combines a nondiscrete commensurated inheritance lemma for rank-one isometries with our metric-current-free mixed-factor product reduction and nondiscrete boundary alternative on non-rank-one factors (with a completely Cavallucci-Lytchak-Stadler-free version whenever non-rank-one factors have admissible Tits components), and we show by an explicit PSL_2(R) example that nondiscrete inheritance fails for s-normal subgroups even when all conjugate intersections are unbounded. Second, we prove a metric-current-free and Cavallucci-Lytchak-Stadler-free stationary Busemann rigidity theorem in arbitrary flat rank: for a minimal closed convex carrier V subset X with finite geometric Tits dimension and no fixed point in the boundary of V, every nonatomic mu-stationary probability measure lambda supported on a visually compact pairwise angularly antipodal subset K of the boundary has nonnegative averaged Busemann drift kappa_mu(lambda) >= 0, with equality if and only if the Busemann function b_{w,o}|_V vanishes identically on supp(lambda), yielding an exact isometric half-line embedding V x [0, infinity) -> X and dropping moving-basepoint asymptotic-cone compact dimension by at least one; moreover, if K has no finite H-orbit and F_2 is not contained in H, then the limit set of H is orthogonal to K and kappa_mu(lambda) = 0 hold automatically. Third, in flat rank at most three, this yields the strong Tits alternative for every subgroup preserving any nonempty visually compact pairwise angularly antipodal boundary subset K and completely eliminates the equatorial-pole branch (K_0 nonempty), forcing K_0 = empty and a strict global angular circumradius gap rho_S > pi/2 unconditionally. In the sole surviving regime (K_0 = empty), we exclude rank-one joining lines between support points, prove uniform positivity of asymptotic slopes and properness of the nu-averaged Busemann potential F_nu, establish the exact equivariant sublevel boundary and canonical midpoint for non-joined antipodal pairs, and establish a one-dimensional broken-development circle envelope for finite-shape 2-dimensional spherical polyhedral boundaries together with sharpness examples.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_subcommensurated-stationary-busemann-rank3/tree/main/lean (7 compared statements checked with lake comparator and nanoda 0.4.32). Using only Lean's three standard axioms (with no custom axioms and no native_decide), 7 compared declarations in `RegistryChallenge.lean` and `comparator.json`—Theorem 1.1(1)–(2), Theorem 1.2(1)–(2) (with both cocompact flat-rank specializations), and Theorem 1.3(1)—together with Theorem 1.3(2)–(3) (with `theorem_1_3_parts2_and_3` decoupled from assuming a minimal carrier before the colon and proving its existence via Lemma 3.1), Propositions 4.1–4.3 and 4.5(1)–(3), and Corollary 2.5(1)–(3) in `CatZeroRigidity/Paper/Theorem13.lean` and `Theorem11.lean` (16 mapped declarations total) are proved conditionally from cited external literature (Ballmann, Adams–Ballmann, Caprace, Tits, Bridson–Haefliger, Hurewicz–Wallman, Kleiner) and published companion results (`[WTA26]`, `[STA26]`, `[STA26b]`, `[MCF26]`) passed as explicit named theorem parameters (`Bal95VisibilityInput`, `AB98CapraceInput`, `TitsLinearInput`, `BH99TitsCAT1Input`, `HurewiczWallmanInput`, `KleinerFlatRankInput`, `WTA26CoreInput`, `WTA26CLSRecognitionInput`, `MCF26JungCenterInput`, `MCF26ProductEngineInput`, `STA26bNoFiniteOrbitRank3Input`, `MCF26LowRankCarrierInput`, `STA26RandomWalkData`, `MCF26EquatorialPoleInput`, and `MCF26FiniteShapePolyhedralInput`, whose proofs are not formalized here), together with eight short steps of this paper assumed through those parameters. `BH99TitsCAT1Input.piConvex_idealBoundary` assumes the paper’s π-convexity argument for the ideal boundary of a closed convex subset. `KleinerFlatRankInput.geomTitsDim_finite` assumes its passage from the ambient dimension bound to each closed convex carrier under the stated cocompactness and flat-rank conditions. The other six steps are `ProductReductionState.flatDim_le` (`flatDim i <= d_fac i` on unbounded factors indexed by `I_B` in returned states in `MCF26ProductEngineInput` for Theorem 1.1(1)–(2) and Corollary 2.5), the finite vertex-free development library (`GalleryType`, `galleryType_finite`, `vertex_free_develop`) and bounded distance-additive vertex subdivision (`vertex_decomposition`) in library-only `MCF26FiniteShapePolyhedralInput` (Theorem 1.3(3)(d) and Proposition 4.5, outside `RegistryChallenge.lean`), and one-line standard interface bridges in `TitsLinearInput`, `WTA26CLSRecognitionInput`, and library-only `MCF26EquatorialPoleInput`. Not formalized: proofs of the external literature and companion inputs, Examples 4.4 and 4.6, and Proposition 2.6.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_subcommensurated-stationary-busemann-rank3/

## Contents

- `paper/subcommensurated_stationary_busemann_rank3.pdf`: the paper (v2, 26 pages).
- `paper/subcommensurated_stationary_busemann_rank3.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_subcommensurated-stationary-busemann-rank3/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_subcommensurated-stationary-busemann-rank3/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 10:29:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_subcommensurated-stationary-busemann-rank3/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_subcommensurated-stationary-busemann-rank3/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 00:25:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981618** (`2026-12-26 00:45:07 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
