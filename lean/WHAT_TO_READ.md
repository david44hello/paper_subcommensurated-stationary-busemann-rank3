# What to Read — CatZeroRigidity (version 1)

Theorem numbers follow version 1 of *Normal and commensurated subgroups of CAT(0) groups, stationary Busemann rigidity, and flat rank three* ([doi:10.5281/zenodo.25561546](https://doi.org/10.5281/zenodo.25561546)).

## Library comments

The comments above the compared theorems summarize their hypotheses. The binders give the full scope. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## 1. Entry points

- `RegistryChallenge.lean`: standalone Mathlib-only file containing the seven compared declarations checked by `lake comparator` (`theorem_1_1_part1`, `theorem_1_1_part2`, `theorem_1_2_part1`, `theorem_1_2_part2`, `theorem_1_2_part1_cocompact_flatRank`, `theorem_1_2_part2_cocompact_flatRank`, `theorem_1_3_part1`).
- `RegistrySolution.lean` and `CatZeroRigidity.lean`: root imports exporting all proved theorems.
- `CatZeroRigidity/Defs/Core.lean`, `Subcomm.lean`, `Rank3.lean`: pure-Mathlib definitions and explicit named external-input structures.
- `CatZeroRigidity/Paper/Theorem11.lean`, `Theorem12.lean`, `Theorem13.lean`: proved public theorems (including Corollary 2.5(1)–(3) and individual Propositions 4.1–4.3 and 4.5(1)–(3)).
- `CatZeroRigidity/Paper/Consistency12.lean` and `Consistency11_13.lean`: consistency witnesses for selected hypotheses on $\mathbb{R}$ with the infinite dihedral group and a vertex-only polyhedral witness on $\partial\mathbb{R}$.

## 2. Internal proof modules

- `CatZeroRigidity/External/CAT0/`: Apache-2.0 CAT(0) metric, geodesic, comparison-angle, and ultralimit foundations adapted from `cslib_frontier`.
- `CatZeroRigidity/Proofs/Bridge.lean`: convex projection, Flat Quadrilateral / rectangle distance identity, unique circumcenter, and bounded-orbit fixed points.
- `CatZeroRigidity/Proofs/Boundary.lean`: geodesic rays, visual compactification (compact Hausdorff second-countable), visual lower semicontinuity of angular distance, basepoint independence, and isometry action on the visual boundary.
- `CatZeroRigidity/Proofs/HalfLineSplit.lean`: exact $L^2$ half-line embedding $V \times [0, \infty) \hookrightarrow X$, moving-basepoint asymptotic cone embedding, compact covering dimension drop, and cocompact moving-to-fixed cone recentering.
- `CatZeroRigidity/Proofs/MinimalCarrier.lean`: Lemmas 3.1 and 3.3 and the ambient-isometry consequence of Lemma 3.2 (minimal carrier existence via Zorn's lemma, decreasing convex sublevel canonical center, and constancy of bounded-below convex harmonic functions).
- `CatZeroRigidity/Proofs/Busemann.lean`: Busemann existence, convexity, cocycle identity, joint visual continuity, asymptotic ray slopes, and direct proof of moving-sequence $\pi$-convergence (`pi_convergence_of_moving_seq`).
- `CatZeroRigidity/Proofs/Dynamics.lean`: two-point avoidance via Mathlib’s coset-cover theorem, 4-set Ping-Pong criterion, topological support properties, nonatomicity of stationary measures without finite orbits, and Krylov–Bogoliubov stationary existence.
- `CatZeroRigidity/Proofs/RandomWalk.lean`: internal proofs of finite-prefix expectation sums, reversed-block symmetry, disjoint-block independence, Markov-operator expectation identity, pushforward integrals, and carrier support inclusion using measurable i.i.d. increments and the assumed convergence and hitting law.
- `CatZeroRigidity/Proofs/Theorem11Core.lean`: Lemmas 2.1–2.3 (rank-one isolation, nondiscrete limit-set extraction, commensurated inheritance), the specialization of Proposition 2.4 to `ProductSplittingData` in Theorem 1.1, Theorem 1.1(1)–(2), and Corollary 2.5(1)–(3).
- `CatZeroRigidity/Proofs/Theorem12Core.lean`: Proposition 3.4, Theorem 1.2(1)–(2), and both cocompact flat-rank specializations.
- `CatZeroRigidity/Proofs/Theorem13Geom.lean`: Theorem 1.3(1), Theorem 1.3(2), Proposition 4.2 (Theorem 1.3(3)(b), including $1$-Lipschitzness and geodesic convexity of $F_\nu$), and Proposition 4.3 (Theorem 1.3(3)(c)).
- `CatZeroRigidity/Proofs/Theorem13DualPoly.lean`: Proposition 4.1 (Theorem 1.3(3)(a)), finite intersection of distinct spherical circles on $S^2$, internal Weierstrass-substitution proof of the spherical-circle/great-circle edge dichotomy, and Proposition 4.5(1)–(3) (Theorem 1.3(3)(d), including internal proof of the finite angular distance spectrum from the finite-shape polyhedral development interface `MCF26FiniteShapePolyhedralInput`).

## 3. External inputs

The following assumptions are explicit theorem arguments. The eight steps of this paper listed in the README include two applications used in the carrier arguments. `BH99TitsCAT1Input.piConvex_idealBoundary` assumes the paper’s π-convexity argument for the ideal boundary of a closed convex subset. `KleinerFlatRankInput.geomTitsDim_finite` assumes its passage from the ambient dimension bound to each closed convex carrier under the stated cocompactness and flat-rank conditions.

- **Virtual abelianness of amenable subgroups (`AB98CapraceInput`, used in Theorems 1.1(1)–(2) and 1.3(1)):** supplied by Adams–Ballmann (`[AB98, Cor. B]`, *Math. Ann.* 312 (1998), 183–195, `doi:10.1007/s002080050218`) and Caprace (`[Cap09, Cor. 1.4]`, *Comment. Math. Helv.* 84 (2009), 437–455, `doi:10.4171/CMH/168`), matching paper item (E3). In Lean, `[CompleteCAT0Space X]`, `[ProperSpace X]`, and `Nonempty X` give a nonempty proper complete CAT(0) space; `IsGeometricAction ρ` gives a properly discontinuous cocompact isometric action (whose kernel is finite since point stabilizers are finite, so virtual abelianness of the finitely generated quotient image lifts back to `H`); and `IsAmenable H` gives a left-invariant mean on bounded real functions on `H` (not assumed finitely generated).
- **Theorem 1.1(2)** assumes an unbounded $L$-invariant closed convex $L$-cocompact subset $Y \subseteq X$ equipped with `ProductSplittingData` in which every factor without a rank-one isometry in $L_0$ has every Tits component of diameter at least $\pi$ admissible (`hAdm`), together with `Bal95VisibilityInput` on each factor, `AB98CapraceInput`, `TitsLinearInput` (bundling `[Tit72, Thm. 1]` with the one-line standard passage from virtual solvability to amenability for finitely generated subgroups of $\operatorname{Is}(\mathbb{R}^m)$), `WTA26CoreInput`, and `MCF26ProductEngineInput` (whose returned states carry the Kleiner dimension bound `ProductReductionState.flatDim_le`: `flatDim i ≤ d_fac i` when `i ∈ I_B` and factor $W_i$ is unbounded; no `WTA26CLSRecognitionInput`, no `[CLS26a, CLS26b]`, no `[KL20]`).
- **Theorem 1.1(1)** additionally uses `WTA26CLSRecognitionInput` (`[WTA26, Thm. 1.4 & Lem. 4.3]`, bundling the one-line standard observation that a thick spherical building is a single admissible component of class (iii)). Its visibility hypothesis ranges over every proper complete CAT(0) space and basepoint.
- **Theorem 1.2(1)–(2)** use `BH99TitsCAT1Input`, `MCF26JungCenterInput`, and `HurewiczWallmanInput` (plus `KleinerFlatRankInput` for the cocompact flat-rank specializations). Moving-sequence $\pi$-convergence is proved directly.
- **Theorem 1.3(1)–(3)** use `BH99TitsCAT1Input`, `MCF26JungCenterInput` for every subset V of X, `HurewiczWallmanInput`, `KleinerFlatRankInput`, `AB98CapraceInput`, `STA26bNoFiniteOrbitRank3Input`, `MCF26LowRankCarrierInput`, `WTA26CoreInput`, `STA26RandomWalkData` (measurable i.i.d. increments, positive drift, a stationary law supported in one component, almost-everywhere antipodality, almost-sure boundary and drift convergence with the specified hitting law, and the constancy-angle condition), `MCF26EquatorialPoleInput` (`[MCF26, Thm. 5.3]` stated for `HasFlatRankLE X 3`, incorporating the one-line vacuous extension to flat rank $\le 2$), and library-only `MCF26FiniteShapePolyhedralInput` (which requires chart compatibility and finite sets of vertex distances below π and packages `[MCF26, Thm. 5.6]`'s bounded gallery length and vertex-count bounds as a finite library of vertex-free spherical gallery developments `GalleryType` / `galleryType_finite` / `vertex_free_develop` into $S^2$ and a bounded distance-additive subdivision into vertex-free segments `vertex_decomposition`, with zero `[CLS26a, CLS26b]`, zero `[KL20]`, and no visual continuity or visual-Borel assumption on $\tau$).

## 4. Differences from the printed text

- `CatZeroRigidity/Paper/Theorem13.lean` proves `theorem_1_3_part2` and `theorem_1_3_parts2_and_3` without a supplied carrier for H. Only the bundle additionally proves existence of a minimal carrier for H using Lemma 3.1. The standalone proof uses Part (1), whose carrier argument concerns a subgroup. These results and the individual Propositions 4.1–4.3 and 4.5(1)–(3) are listed in `CLAIM_MAP.tsv` outside the comparison.
- Corollary 2.5(1)–(3) is proved in `CatZeroRigidity/Paper/Theorem11.lean` and listed in `CLAIM_MAP.tsv` rather than duplicated as separate entries in `RegistryChallenge.lean`.
- Examples 4.4 and 4.6 and Proposition 2.6 are not formalized.
