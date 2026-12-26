<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems are proved given the cited results and eight short steps of this paper’s own arguments listed below. The library declares no custom axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs check in Lean's own kernel | passed |
| nanoda | an independent proof checker | passed |
| Comparator | The seven selected Lean statements match their solutions. | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_subcommensurated-stationary-busemann-rank3/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Normal and Commensurated Subgroups of CAT(0) Groups, Stationary Busemann Rigidity, and Flat Rank Three

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_subcommensurated-stationary-busemann-rank3).

This folder proves all three main theorems of the paper: Theorem 1.1 (Parts (1) and (2)), Theorem 1.2 (Parts (1) and (2), together with both cocompact flat-rank specializations), and Theorem 1.3 (Parts (1), (2), and (3)(a)–(d), including Propositions 4.1–4.3 and 4.5(1)–(3)), as well as Corollary 2.5(1)–(3). Seven compared declarations in `RegistryChallenge.lean` cover Theorems 1.1(1)–(2), 1.2(1)–(2) (with both cocompact flat-rank specializations), and 1.3(1); Theorem 1.3(2)–(3) (including Propositions 4.1–4.3 and 4.5(1)–(3)) and Corollary 2.5(1)–(3) are proved in the library (`CatZeroRigidity/Paper/Theorem13.lean` and `Theorem11.lean`, checked by `./scripts/check.sh` and listed in `CLAIM_MAP.tsv`) and are not compared in `RegistryChallenge.lean`. All seven compared declarations are proved conditional on explicitly stated inputs, including the steps of this paper described below (0 unconditional main theorems, 7 conditional compared declarations, 0 custom Lean axioms).

- **Eight short steps assumed in the proofs.** `BH99TitsCAT1Input.piConvex_idealBoundary` assumes the paper’s π-convexity argument for the ideal boundary of a closed convex subset. `KleinerFlatRankInput.geomTitsDim_finite` assumes its passage from the ambient dimension bound to each closed convex carrier under the stated cocompactness and flat-rank conditions. The other six are (i) the Kleiner dimension bound `ProductReductionState.flatDim_le` (`flatDim i ≤ d_fac i` on unbounded factors indexed by `I_B` in returned states) inside `MCF26ProductEngineInput` (Theorem 1.1(1)–(2) and Corollary 2.5); (ii) the finite combinatorial gallery library (`GalleryType`, `galleryType_finite`, `vertex_free_develop`) and bounded distance-additive internal-vertex subdivision (`vertex_decomposition`) inside library-only `MCF26FiniteShapePolyhedralInput` (Theorem 1.3(3)(d) and Proposition 4.5, omitted from `RegistryChallenge.lean`); and (iii) one-line standard interface bridges in `TitsLinearInput` (virtual solvability implies amenability for finitely generated subgroups of $\operatorname{Is}(\mathbb{R}^m)$), `WTA26CLSRecognitionInput` (single admissible class-(iii) component, used only in Theorem 1.1(1) and Corollary 2.5), and library-only `MCF26EquatorialPoleInput` (vacuous lower-rank extension to flat rank $\le 3$). Moving-sequence $\pi$-convergence, the specialization of Proposition 2.4 to `ProductSplittingData` in Theorem 1.1, all random-walk finite-prefix expectation identities, the spherical-circle/great-circle edge dichotomy, all broken-development circle envelope constructions, and the finite angular distance spectrum are proved internally in Lean.
- **Cited literature and companion-paper inputs** stand explicitly as named theorem-parameter structures in the Lean statements (zero custom `axiom` declarations): `Bal95VisibilityInput`, `AB98CapraceInput`, `TitsLinearInput`, `BH99TitsCAT1Input`, `HurewiczWallmanInput`, `KleinerFlatRankInput`, `WTA26CoreInput`, `WTA26CLSRecognitionInput` (used only in unrestricted Theorem 1.1(1) and Corollary 2.5; absent from Theorem 1.1(2), Theorem 1.2, and Theorem 1.3), `MCF26JungCenterInput`, `MCF26ProductEngineInput`, `STA26bNoFiniteOrbitRank3Input`, `MCF26LowRankCarrierInput`, `STA26RandomWalkData`, `MCF26EquatorialPoleInput`, and `MCF26FiniteShapePolyhedralInput`. The [guide](WHAT_TO_READ.md) lists the structures and identifies selected sources.
- **No visual regularity assumed on $\tau$:** the polyhedral chart coordinate map $\tau$ in Theorem 1.3(3)(d) and Proposition 4.5 is a plain function with no visual continuity or visual-Borel measurability hypothesis.
- The proofs use only Lean’s three standard kernel axioms, together with the mathematical hypotheses stated in each declaration.
- The one file with open proofs is `RegistryChallenge.lean`, a standalone Mathlib-only file stating the seven compared declarations for independent checking with Comparator.
- The files in `CatZeroRigidity/External/CAT0` are adapted from the Apache-2.0 library `cslib_frontier`; `../NOTICE` gives full attribution.
- Not formalized: Examples 4.4 and 4.6 (explicit Riemannian warped-surface and tree-product counterexamples) and Proposition 2.6 (sharpness of the commensuration hypothesis in Lemma 2.3).

Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). `CLAIM_MAP.tsv` lists 16 mapped public declarations and their scope.

## How to verify

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
lake comparator --config comparator.json
```

Expected output: `PASS Build, source scan and mapped declaration audit.` followed by `Your solution is okay!`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
