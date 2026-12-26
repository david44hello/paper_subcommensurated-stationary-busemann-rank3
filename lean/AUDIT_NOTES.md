# Audit Notes — CatZeroRigidity (version 1)

- **Lean toolchain:** `leanprover/lean4:v4.35.0` with Mathlib `v4.35.0`.
- **Axioms.** The mapped library proofs use only `[propext, Classical.choice, Quot.sound]` as kernel axioms. The theorem parameters include the assumptions listed in the README. `PrintAxioms.lean` probes the library, and `lake comparator` checks the seven selected declarations.
- **Sorry-free library:** Zero `sorry`, `admit`, or custom `axiom` declarations appear anywhere outside `RegistryChallenge.lean` (a standalone Mathlib-only file holding the seven compared challenge statements; Theorem 1.3(2)–(3) and Corollary 2.5 are proved in the library and audited in `CLAIM_MAP.tsv` and `AUDIT.md`).
- **Consistency:** `CatZeroRigidity/Paper/Consistency12.lean` and `Consistency11_13.lean` give partial consistency witnesses for the ambient CAT(0), boundary, flat-rank, geometric-action, commensurated-chain, `BH99TitsCAT1Input`, `MCF26JungCenterInput`, `Bal95VisibilityInput`, `IsSphericalJoin`, and `MCF26FiniteShapePolyhedralInput` interfaces, including a vertex-only polyhedral example, on $\mathbb{R}$ and $\partial\mathbb{R}$.
- **Dependency isolation:** `theorem_1_1_part2`, all of `Theorem12.lean`, and all of `Theorem13.lean` are completely independent of `WTA26CLSRecognitionInput` (`[CLS26a, CLS26b]`) and `[KL20]`.
- **Non-Borel chart map $\tau$:** `Polyhedral2Model`, `IsCompatibleChartMap`, `MCF26FiniteShapePolyhedralInput`, and `theorem_1_3_part3d_and_prop_4_5` treat $\tau$ as a plain function without visual continuity or visual-Borel measurability.
