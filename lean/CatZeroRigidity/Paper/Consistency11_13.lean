-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CatZeroRigidity.Defs.Rank3
public import CatZeroRigidity.Paper.Consistency12

/-!
# Joint consistency witnesses for flat rank, cocompactness, and Theorem 1.1 / 1.3 definitions

Proves from Lean's three standard axioms only that on the concrete proper complete CAT(0) space
`X = ℝ` with the infinite dihedral action `infDihedralAct : InfDihedral →* (ℝ ≃ᵢ ℝ)`:
- `IsCocompactFullIso ℝ` (compact fundamental domain `[0, 1]`),
- `IsGeometricAction infDihedralAct` (properly discontinuous and cocompact on `ℝ`),
- `IsConvexCocompact infDihedralAct ⊤` and `IsCommensuratedChain ⊤ ⊤`,
- `HasFlatRankLE ℝ 1` and `HasFlatRankLE ℝ 3` (no isometric embedding of `ℝ²` or `ℝ⁴` into `ℝ`,
  via an explicit equilateral triangle obstruction),
- `Bal95VisibilityInput (0 : ℝ)` (vacuous rank-one north–south & visibility on `∂ℝ = {+∞, -∞}`),
- concrete `Polyhedral2Model` witness on `C = {posInf, negInf}` with `IsFiniteSaturatedEnvelope`.
-/

@[expose] public section

namespace CatZeroRigidity.Consistency11_13

open Set Filter Topology CatZeroRigidity.Consistency12
open scoped ENNReal BigOperators Classical

/-- `Is(ℝ)` acts cocompactly on `ℝ` with compact fundamental domain `[0, 1]`. -/
theorem isCocompactFullIso_real : IsCocompactFullIso ℝ := by
  refine ⟨Set.Icc 0 1, isCompact_Icc, fun x => ?_⟩
  let g : ℝ ≃ᵢ ℝ :=
    { toFun := fun t => t - (⌊x⌋ : ℝ)
      invFun := fun t => t + (⌊x⌋ : ℝ)
      left_inv := fun t => by ring
      right_inv := fun t => by ring
      isometry_toFun := Isometry.of_dist_eq fun a b => by simp [Real.dist_eq] }
  refine ⟨g, ?_, ?_⟩
  · change 0 ≤ x - (⌊x⌋ : ℝ); linarith [Int.floor_le x]
  · change x - (⌊x⌋ : ℝ) ≤ 1; linarith [Int.lt_floor_add_one x]

/-- `ℝ` has flat rank at most `D` for every `D ≥ 1`: no isometric embedding of `ℝ^{D+1}` into `ℝ`
exists because `ℝ²` contains an equilateral triangle of side length `1` while `ℝ` does not. -/
theorem hasFlatRankLE_real {D : ℕ} (hD : 1 ≤ D) : HasFlatRankLE ℝ D := by
  rintro ⟨f, hf⟩
  let i0 : Fin (D + 1) := ⟨0, by omega⟩
  let i1 : Fin (D + 1) := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let p0 : EuclideanSpace ℝ (Fin (D + 1)) := (WithLp.equiv 2 _).symm (fun _ => (0 : ℝ))
  let p1 : EuclideanSpace ℝ (Fin (D + 1)) :=
    (WithLp.equiv 2 _).symm (fun i => if i = i0 then (1 : ℝ) else 0)
  let p2 : EuclideanSpace ℝ (Fin (D + 1)) :=
    (WithLp.equiv 2 _).symm (fun i => if i = i0 then (1 / 2 : ℝ) else if i = i1 then Real.sqrt 3 / 2 else 0)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsum_two : ∀ (a b : ℝ),
      (∑ x : Fin (D + 1), if x = i0 then a else if x = i1 then b else 0) = a + b := by
    intro a b
    have hsplit : (∑ x : Fin (D + 1), if x = i0 then a else if x = i1 then b else 0) =
        (∑ x : Fin (D + 1), if x = i0 then a else 0) +
        (∑ x : Fin (D + 1), if x = i1 then b else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x = i0
      · subst hx; simp [hne]
      · by_cases hx1 : x = i1 <;> simp [hx, hx1, hne.symm]
    rw [hsplit]; simp
  have hd01 : dist p0 p1 = 1 := by
    rw [EuclideanSpace.dist_eq]
    have h1 : ∀ i : Fin (D + 1), dist (p0 i) (p1 i) ^ 2 = if i = i0 then (1 : ℝ) else 0 := by
      intro i; by_cases h0 : i = i0 <;> simp [p0, p1, h0]
    simp_rw [h1]
    simp
  have hd02 : dist p0 p2 = 1 := by
    rw [EuclideanSpace.dist_eq]
    have h1 : ∀ i : Fin (D + 1), dist (p0 i) (p2 i) ^ 2 =
        if i = i0 then (1 / 2 : ℝ) ^ 2 else if i = i1 then (Real.sqrt 3 / 2 : ℝ) ^ 2 else 0 := by
      intro i
      by_cases h0 : i = i0
      · simp [p0, p2, h0]
      · by_cases h1 : i = i1
        · simp [p0, p2, h1, hne.symm, Real.dist_eq]
        · simp [p0, p2, h0, h1]
    simp_rw [h1, hsum_two]
    have hval : (1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2 : ℝ) ^ 2 = 1 := by nlinarith
    rw [hval, Real.sqrt_one]
  have hd12 : dist p1 p2 = 1 := by
    rw [EuclideanSpace.dist_eq]
    have h1 : ∀ i : Fin (D + 1), dist (p1 i) (p2 i) ^ 2 =
        if i = i0 then (1 / 2 : ℝ) ^ 2 else if i = i1 then (Real.sqrt 3 / 2 : ℝ) ^ 2 else 0 := by
      intro i
      by_cases h0 : i = i0
      · simp [p1, p2, h0, Real.dist_eq]; norm_num
      · by_cases h1 : i = i1
        · simp [p1, p2, h1, hne.symm, Real.dist_eq]
        · simp [p1, p2, h0, h1]
    simp_rw [h1, hsum_two]
    have hval : (1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2 : ℝ) ^ 2 = 1 := by nlinarith
    rw [hval, Real.sqrt_one]
  have hf01 : |f p0 - f p1| = 1 := by simpa [Real.dist_eq, hd01] using hf.dist_eq p0 p1
  have hf02 : |f p0 - f p2| = 1 := by simpa [Real.dist_eq, hd02] using hf.dist_eq p0 p2
  have hf12 : |f p1 - f p2| = 1 := by simpa [Real.dist_eq, hd12] using hf.dist_eq p1 p2
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hf01 with h01 | h01 <;>
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hf02 with h02 | h02 <;>
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hf12 with h12 | h12 <;>
  linarith

/-- `infDihedralAct` is a geometric action on `ℝ` (properly discontinuous and cocompact). -/
theorem isGeometricAction_infDihedral : IsGeometricAction infDihedralAct := by
  constructor
  · intro K hK
    rcases hK.isBounded.subset_closedBall (0 : ℝ) with ⟨R, hR⟩
    have hsub : { g : InfDihedral | ((fun x => infDihedralAct g x) '' K ∩ K).Nonempty } ⊆
        (Finset.Icc (-(⌈2 * R + 1⌉ : ℤ)) (⌈2 * R + 1⌉ : ℤ) ×ˢ ({false, true} : Finset Bool)).image
          (fun p => InfDihedral.mk p.1 p.2) := by
      intro ⟨k, b⟩ ⟨y, ⟨x, hxK, hxy⟩, hyK⟩
      subst hxy
      have hx : |x| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hxK
      have hy : |infDihedralAct ⟨k, b⟩ x| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hyK
      have hk_abs : |(k : ℝ)| ≤ 2 * R := by
        cases b
        · have hy' : |x + (k : ℝ)| ≤ R := by simpa [infDihedralAct, infDihedralIso] using hy
          rw [abs_le] at hx hy' ⊢; constructor <;> linarith
        · have hy' : |-x + (k : ℝ)| ≤ R := by simpa [infDihedralAct, infDihedralIso] using hy
          rw [abs_le] at hx hy' ⊢; constructor <;> linarith
      have hceil : (2 * R : ℝ) ≤ (⌈2 * R + 1⌉ : ℤ) := by
        have := Int.le_ceil (2 * R + 1)
        linarith
      have hk_le : (-(⌈2 * R + 1⌉ : ℤ) : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (⌈2 * R + 1⌉ : ℤ) := by
        rw [abs_le] at hk_abs; constructor <;> linarith
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(k, b), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩)
      · exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hk_le.1, by exact_mod_cast hk_le.2⟩
      · cases b <;> simp
    exact (Finset.finite_toSet _).subset hsub
  · refine ⟨Set.Icc 0 1, Set.subset_univ _, isCompact_Icc, fun y _ => ?_⟩
    refine ⟨⟨-⌊y⌋, false⟩, ?_, ?_⟩
    · change 0 ≤ y + ((-⌊y⌋ : ℤ) : ℝ)
      push_cast; linarith [Int.floor_le y]
    · change y + ((-⌊y⌋ : ℤ) : ℝ) ≤ 1
      push_cast; linarith [Int.lt_floor_add_one y]

/-- `Bal95VisibilityInput (0 : ℝ)` holds on `ℝ` from Lean's three axioms only. -/
theorem bal95VisibilityInput_real : Bal95VisibilityInput (0 : ℝ) := by
  constructor
  · intro g c τ hτ htrans _
    -- Every geodesic line in `ℝ` has endpoints `{posInf, negInf}` (distinct).
    have hne : c.posEndpoint ≠ c.negEndpoint := by
      intro h
      rcases Quotient.exact h with ⟨C, hC⟩
      have h1 : ∀ t : ℝ, 0 ≤ t → dist (c.toFun t) (c.toFun (-t)) = 2 * t := fun t ht => by
        rw [c.isometric t (-t)]
        have : t - -t = 2 * t := by ring
        rw [this, abs_of_nonneg (by linarith)]
      have h2 := hC (max C 0 + 1) (by linarith [le_max_right C 0])
      change dist (c.toFun _) (c.toFun (-_)) ≤ C at h2
      rw [h1 _ (by linarith [le_max_right C 0])] at h2
      linarith [le_max_left C 0, le_max_right C 0]
    have hfix_pos : isoActBoundary g c.posEndpoint = c.posEndpoint := by
      apply Quotient.sound
      refine ⟨τ, fun t ht => ?_⟩
      change dist (g (c.toFun t)) (c.toFun t) ≤ τ
      rw [htrans t, c.isometric (t + τ) t]
      simp [abs_of_pos hτ]
    have hfix_neg : isoActBoundary g c.negEndpoint = c.negEndpoint := by
      apply Quotient.sound
      refine ⟨τ, fun t ht => ?_⟩
      change dist (g (c.toFun (-t))) (c.toFun (-t)) ≤ τ
      rw [htrans (-t), c.isometric (-t + τ) (-t)]
      simp [abs_of_pos hτ]
    have htwo : ∀ η : VisualBoundary ℝ, η = c.posEndpoint ∨ η = c.negEndpoint := by
      intro η
      rcases real_boundary_eq η with hη | hη <;>
      rcases real_boundary_eq c.posEndpoint with hp | hp <;>
      rcases real_boundary_eq c.negEndpoint with hn | hn
      · exact Or.inl (hη.trans hp.symm)
      · exact Or.inl (hη.trans hp.symm)
      · exact Or.inr (hη.trans hn.symm)
      · exfalso; exact hne (hp.trans hn.symm)
      · exfalso; exact hne (hp.trans hn.symm)
      · exact Or.inr (hη.trans hn.symm)
      · exact Or.inl (hη.trans hp.symm)
      · exact Or.inl (hη.trans hp.symm)
    have hfix_pow : ∀ (n : ℕ), isoActBoundary (g ^ n) c.posEndpoint = c.posEndpoint ∧
        isoActBoundary (g ^ n) c.negEndpoint = c.negEndpoint := by
      intro n
      induction n with
      | zero =>
        constructor <;> apply Quotient.sound <;> exact ⟨0, fun t _ => by simp [GeodesicRay.mapIso]⟩
      | succ n ih =>
        have hcomp : ∀ (a b : ℝ ≃ᵢ ℝ) (ξ : VisualBoundary ℝ),
            isoActBoundary (a * b) ξ = isoActBoundary a (isoActBoundary b ξ) := by
          intro a b ξ
          refine Quotient.inductionOn ξ fun r => ?_
          apply Quotient.sound
          exact ⟨0, fun t _ => by simp [GeodesicRay.mapIso]⟩
        rw [pow_succ', hcomp, ih.1, hfix_pos, hcomp, ih.2, hfix_neg]
        exact ⟨rfl, rfl⟩
    have hfix_inv_pow : ∀ (n : ℕ), isoActBoundary (g⁻¹ ^ n) c.negEndpoint = c.negEndpoint := by
      intro n
      have hfix_inv : isoActBoundary g⁻¹ c.negEndpoint = c.negEndpoint := by
        have hcomp : ∀ (a b : ℝ ≃ᵢ ℝ) (ξ : VisualBoundary ℝ),
            isoActBoundary (a * b) ξ = isoActBoundary a (isoActBoundary b ξ) := by
          intro a b ξ
          refine Quotient.inductionOn ξ fun r => ?_
          apply Quotient.sound
          exact ⟨0, fun t _ => by simp [GeodesicRay.mapIso]⟩
        have h1 : isoActBoundary g⁻¹ (isoActBoundary g c.negEndpoint) = c.negEndpoint := by
          rw [← hcomp, inv_mul_cancel]
          refine Quotient.inductionOn c.negEndpoint fun r => Quotient.sound ⟨0, fun t _ => by simp [GeodesicRay.mapIso]⟩
        rwa [hfix_neg] at h1
      induction n with
      | zero => apply Quotient.sound; exact ⟨0, fun t _ => by simp [GeodesicRay.mapIso]⟩
      | succ n ih =>
        have hcomp : ∀ (a b : ℝ ≃ᵢ ℝ) (ξ : VisualBoundary ℝ),
            isoActBoundary (a * b) ξ = isoActBoundary a (isoActBoundary b ξ) := by
          intro a b ξ
          refine Quotient.inductionOn ξ fun r => Quotient.sound ⟨0, fun t _ => by simp [GeodesicRay.mapIso]⟩
        rw [pow_succ', hcomp, ih, hfix_inv]
    refine ⟨?_, ?_, ?_⟩
    · intro η hη
      have heq : η = c.negEndpoint := (htwo η).resolve_left hη
      subst heq
      simp_rw [hfix_inv_pow]
      let : TopologicalSpace (VisualBoundary ℝ) := visualBoundaryTopology (0 : ℝ)
      exact tendsto_const_nhds
    · intro η hη
      have heq : η = c.posEndpoint := (htwo η).resolve_right hη
      subst heq
      simp_rw [fun n => (hfix_pow n).1]
      let : TopologicalSpace (VisualBoundary ℝ) := visualBoundaryTopology (0 : ℝ)
      exact tendsto_const_nhds
    · intro _ _ z _; exact htwo z
  · intro ξ η hlt
    have hne : ξ ≠ η := by
      intro h; subst h; rw [titsDist_real_self] at hlt
      exact not_lt_of_ge zero_le hlt
    rcases real_boundary_eq ξ with rfl | rfl <;>
    rcases real_boundary_eq η with rfl | rfl
    · exact absurd rfl hne
    · refine ⟨⟨fun t => t, fun s t => by simp [Real.dist_eq]⟩, rfl, rfl⟩
    · refine ⟨⟨fun t => -t, fun s t => by simp [Real.dist_eq]⟩, ?_, ?_⟩
      · exact Quotient.sound ⟨0, fun t _ => by simp [GeodesicLine.posRay, negRay]⟩
      · exact Quotient.sound ⟨0, fun t _ => by simp [GeodesicLine.negRay, posRay]⟩
    · exact absurd rfl hne

/-- Concrete `Polyhedral2Model` on `∂ℝ` with nonempty `vertices = Set.univ` (`0`-dimensional
complex `{pos, neg}`), constructively witnessing `IsCompatibleChartMap` and
`MCF26FiniteShapePolyhedralInput` (proving `finite_vertex_dists` is finite even when `vertices ≠ ∅`!). -/
noncomputable def polyhedral2Model_real :
    Polyhedral2Model (0 : ℝ) (Set.univ : Set (VisualBoundary ℝ)) where
  numEdges := 0
  numPolys := 0
  edgeLen := Fin.elim0
  edgeLen_pos := fun e => Fin.elim0 e
  edgeLen_lt_pi := fun e => Fin.elim0 e
  polyInterior := Fin.elim0
  polyInterior_open := fun j => Fin.elim0 j
  polyInterior_nonempty := fun j => Fin.elim0 j
  polyAut := fun j => Fin.elim0 j
  polyAut_finite := fun j => Fin.elim0 j
  polyAut_preserves := fun j => Fin.elim0 j
  vertices := Set.univ
  vertices_sub := subset_rfl
  edgeCharts := fun e => Fin.elim0 e
  edgeCharts_isom := fun e => Fin.elim0 e
  polyCharts := fun j => Fin.elim0 j
  polyCharts_isom := fun j => Fin.elim0 j

/-- Concrete witness of `MCF26FiniteShapePolyhedralInput` on `∂ℝ` (nonempty vertex set). -/
noncomputable def mcf26FiniteShapePolyhedralInput_real :
    MCF26FiniteShapePolyhedralInput (0 : ℝ) polyhedral2Model_real (fun _ => Sum.inl ()) where
  tau_compat :=
    ⟨fun _ => ⟨fun _ => trivial, fun _ => rfl⟩,
     fun _ e => Fin.elim0 e,
     fun _ j => Fin.elim0 j⟩
  finite_vertex_dists := by
    intro x _
    refine (Set.finite_singleton (0 : ℝ≥0∞)).subset ?_
    rintro a ⟨ha_lt, v, -, rfl⟩
    simp only [Set.mem_singleton_iff]
    by_cases hxv : x = v
    · subst hxv; exact titsDist_real_self x
    · exfalso
      rw [titsDist_real_ne hxv] at ha_lt
      exact not_top_lt ha_lt
  maxInternalVertices := 0
  vertex_decomposition := by
    intro x q hpos hlt
    exfalso
    by_cases hxq : x.1 = q.1
    · rw [hxq, titsDist_real_self] at hpos; exact lt_irrefl _ hpos
    · rw [titsDist_real_ne hxq] at hlt; exact not_top_lt hlt
  GalleryType := Empty
  galleryType_finite := inferInstance
  devStart := fun γ => Empty.elim γ
  devVertEnd := fun γ => Empty.elim γ
  devEdgeStart := fun γ => Empty.elim γ
  devEdgeDir := fun γ => Empty.elim γ
  devEdge_orth := fun γ => Empty.elim γ
  vertex_free_develop := by
    intro x q hpos hlt _
    exfalso
    by_cases hxq : x.1 = q.1
    · rw [hxq, titsDist_real_self] at hpos; exact lt_irrefl _ hpos
    · rw [titsDist_real_ne hxq] at hlt; exact not_top_lt hlt

/-- Combined joint consistency witness for Theorems 1.1 & 1.3 ambient hypotheses on `ℝ`. -/
theorem consistency_witness_theorems_1_1_and_1_3 :
    IsCocompactFullIso ℝ ∧
    HasFlatRankLE ℝ 1 ∧
    HasFlatRankLE ℝ 3 ∧
    IsGeometricAction infDihedralAct ∧
    IsConvexCocompact infDihedralAct ⊤ ∧
    IsCommensuratedChain (⊤ : Subgroup InfDihedral) ⊤ ∧
    Bal95VisibilityInput (0 : ℝ) ∧
    IsSphericalJoin (0 : ℝ) Set.univ ∅ Set.univ ∧
    Nonempty (MCF26FiniteShapePolyhedralInput (0 : ℝ) polyhedral2Model_real (fun _ => Sum.inl ())) :=
  ⟨isCocompactFullIso_real,
   hasFlatRankLE_real le_rfl,
   hasFlatRankLE_real (by omega),
   isGeometricAction_infDihedral,
   ⟨Set.univ, ⟨0, trivial⟩, isClosed_univ, fun _ _ _ _ _ _ _ _ => trivial,
     fun _ _ _ _ => trivial,
     let ⟨K, hKsub, hKcomp, hKcov⟩ := isGeometricAction_infDihedral.2
     ⟨K, hKsub, hKcomp, fun y hy => let ⟨g, hg⟩ := hKcov y hy; ⟨⟨g, trivial⟩, hg⟩⟩⟩,
   ⟨0, fun _ => ⊤, rfl, rfl, fun i => Fin.elim0 i⟩,
   bal95VisibilityInput_real,
   Or.inl ⟨rfl, rfl⟩,
   ⟨mcf26FiniteShapePolyhedralInput_real⟩⟩

end CatZeroRigidity.Consistency11_13
