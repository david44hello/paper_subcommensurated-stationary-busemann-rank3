-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CatZeroRigidity.Proofs.Boundary

/-!
# Minimal carriers, decreasing convex sublevels, and convex μ-harmonic constancy

Proves Lemmas 3.1, 3.2, and 3.3 of the paper from Lean's three standard axioms only
(taking the basic Busemann properties as hypotheses where needed so this module builds
independently in parallel with `Busemann.lean`):
- `exists_minimalCarrier_of_nofix` (Lemma 3.1): existence of a minimal closed convex
  `H`-invariant carrier `V ⊆ X` from properness alone (Zorn's lemma + `projConvex`).
- `titsComplete_of_visualClosed_of_BH99` & `piConvex_iInter_of_BH99`: deriving Tits-completeness
  of visually closed subsets and `π`-convexity of intersections from atomic `BH99TitsCAT1Input`.
- `decreasing_sublevel_center` (Lemma 3.2): decreasing closed convex sets with empty intersection
  yield nonempty `Z`, `Z*`, and a unique `H`-invariant Jung center `c ∈ ∂V`.
- `const_of_convex_harmonic` (Lemma 3.3): every bounded-below continuous convex `μ`-harmonic
  function on a minimal carrier `V` with finite geometric Tits dimension and no `H`-fixed point
  in `∂_∞ V` is constant.
-/

@[expose] public section

namespace CatZeroRigidity

open Set Filter Topology
open scoped ENNReal BigOperators Classical

/-! ### Private helper lemmas for radial projections, basepoint change, and visual convergence -/

private theorem segPoint_frac_mem_Icc {X : Type*} [MetricSpace X] (o x : X) (r : ℝ) :
    (if dist o x = 0 then (0 : ℝ) else min 1 (max 0 (r / dist o x))) ∈ Set.Icc (0 : ℝ) 1 := by
  split_ifs
  · exact ⟨le_refl 0, zero_le_one⟩
  · exact ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩

private theorem segPoint_mem_of_convex {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    {C : Set X} (hC : IsGeodConvex C) {x y : X} (hx : x ∈ C) (hy : y ∈ C) (r : ℝ) :
    segPoint x y r ∈ C :=
  hC x hx y hy _ (segPoint_frac_mem_Icc x y r) (segPoint x y r) (isPointAt_segPoint x y r)

private theorem segPoint_iso {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    (g : X ≃ᵢ X) (o x : X) (r : ℝ) :
    g (segPoint o x r) = segPoint (g o) (g x) r := by
  have hd : dist (g o) (g x) = dist o x := g.isometry.dist_eq o x
  have hu := segPoint_frac_mem_Icc (g o) (g x) r
  have h₂ := isPointAt_segPoint (g o) (g x) r
  have h₁ : IsPointAt (g o) (g x)
      (if dist (g o) (g x) = 0 then 0 else min 1 (max 0 (r / dist (g o) (g x))))
      (g (segPoint o x r)) := by
    intro z
    have hz := isPointAt_segPoint o x r (g.symm z)
    have hzg : dist z (g (segPoint o x r)) = dist (g.symm z) (segPoint o x r) := by
      conv_lhs => rw [← g.apply_symm_apply z]
      exact g.isometry.dist_eq _ _
    have hzo : dist z (g o) = dist (g.symm z) o := by
      conv_lhs => rw [← g.apply_symm_apply z]
      exact g.isometry.dist_eq _ _
    have hzx : dist z (g x) = dist (g.symm z) x := by
      conv_lhs => rw [← g.apply_symm_apply z]
      exact g.isometry.dist_eq _ _
    simp only [hd, hzg, hzo, hzx]
    exact hz
  exact IsPointAt.unique hu h₁ h₂

private theorem isoActBoundary_one {X : Type*} [PseudoMetricSpace X] (ξ : VisualBoundary X) :
    isoActBoundary (1 : X ≃ᵢ X) ξ = ξ := by
  rcases Quotient.exists_rep ξ with ⟨r, rfl⟩
  cases r
  rfl

private theorem isoActBoundary_mul {X : Type*} [PseudoMetricSpace X]
    (g₁ g₂ : X ≃ᵢ X) (ξ : VisualBoundary X) :
    isoActBoundary (g₁ * g₂) ξ = isoActBoundary g₁ (isoActBoundary g₂ ξ) := by
  rcases Quotient.exists_rep ξ with ⟨r, rfl⟩
  cases r
  rfl

private theorem isoActBoundary_inv_apply {X : Type*} [PseudoMetricSpace X]
    (g : X ≃ᵢ X) (ξ : VisualBoundary X) :
    isoActBoundary g⁻¹ (isoActBoundary g ξ) = ξ := by
  rw [← isoActBoundary_mul, inv_mul_cancel, isoActBoundary_one]

private theorem isoActBoundary_apply_inv {X : Type*} [PseudoMetricSpace X]
    (g : X ≃ᵢ X) (ξ : VisualBoundary X) :
    isoActBoundary g (isoActBoundary g⁻¹ ξ) = ξ := by
  rw [← isoActBoundary_mul, mul_inv_cancel, isoActBoundary_one]

private theorem continuous_segPoint_right {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    (x : X) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun y : X => segPoint x y t) :=
  Metric.continuous_iff.mpr fun y ε hε =>
    ⟨ε, hε, fun y' hy' => (dist_segPoint_le x ht y' y).trans_lt hy'⟩

private theorem segPoint_eq_geod_of_le {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    (x y : X) {t : ℝ} (ht : 0 ≤ t) (htd : t ≤ dist x y) (hd : 0 < dist x y) :
    letI : Cslib.CompleteCAT0Space X := toCslibCAT0
    segPoint x y t = Cslib.CAT0.geod x y (t / dist x y) := by
  letI : Cslib.CompleteCAT0Space X := toCslibCAT0
  have hne : x ≠ y := fun h => by
    subst h
    rw [dist_self] at hd
    exact lt_irrefl 0 hd
  have hray : segPoint x y t = Cslib.CAT0.ray x y (min t (dist x y)) :=
    segPoint_eq_cslib_ray x y ht
  rw [hray, min_eq_left htd, Cslib.CAT0.ray_eq_geod hne htd]

private theorem dist_segPoint_segPoint_le_mul_of_le {X : Type*} [MetricSpace X]
    [CompleteCAT0Space X] (x y₁ y₂ : X) {t R : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) (hR : 0 < R)
    (hy₁ : R ≤ dist x y₁) (hle : dist x y₁ ≤ dist x y₂) :
    dist (segPoint x y₁ t) (segPoint x y₂ t) ≤ 2 * (t / R) * dist y₁ y₂ := by
  letI : Cslib.CompleteCAT0Space X := toCslibCAT0
  have hR₁ : 0 < dist x y₁ := hR.trans_le hy₁
  have hR₂ : 0 < dist x y₂ := hR₁.trans_le hle
  have ht₁ : t ≤ dist x y₁ := htR.trans hy₁
  have ht₂ : t ≤ dist x y₂ := ht₁.trans hle
  have hg₁ : segPoint x y₁ t = Cslib.CAT0.geod x y₁ (t / dist x y₁) :=
    segPoint_eq_geod_of_le x y₁ ht ht₁ hR₁
  have hg₂ : segPoint x y₂ t = Cslib.CAT0.geod x y₂ (t / dist x y₂) :=
    segPoint_eq_geod_of_le x y₂ ht ht₂ hR₂
  rw [hg₁, hg₂]
  have hu₂0 : 0 ≤ t / dist x y₂ := div_nonneg ht hR₂.le
  have hu₂1 : t / dist x y₂ ≤ t / dist x y₁ := div_le_div_of_nonneg_left ht hR₁ hle
  have hu₁R : t / dist x y₁ ≤ t / R := div_le_div_of_nonneg_left ht hR hy₁
  have htR1 : t / R ≤ 1 := (div_le_one hR).mpr htR
  have hu₁0 : 0 ≤ t / dist x y₁ := hu₂0.trans hu₂1
  have hu₁1 : t / dist x y₁ ≤ 1 := hu₁R.trans htR1
  have hd₁ : dist (Cslib.CAT0.geod x y₁ (t / dist x y₁))
      (Cslib.CAT0.geod x y₁ (t / dist x y₂)) ≤ (t / R) * dist y₁ y₂ := by
    rw [dist_comm, Cslib.CAT0.dist_geod_geod_self x y₁ hu₁0 hu₁1 hu₂0 hu₂1]
    have halg : (t / dist x y₁ - t / dist x y₂) * dist x y₁ =
        (t / dist x y₂) * (dist x y₂ - dist x y₁) := by
      rw [sub_mul, mul_sub, div_mul_cancel₀ _ hR₁.ne', div_mul_cancel₀ _ hR₂.ne']
    rw [halg]
    have hsub : dist x y₂ - dist x y₁ ≤ dist y₁ y₂ := by linarith [dist_triangle x y₁ y₂]
    have hnonneg : 0 ≤ dist x y₂ - dist x y₁ := sub_nonneg.mpr hle
    calc (t / dist x y₂) * (dist x y₂ - dist x y₁)
        ≤ (t / R) * (dist x y₂ - dist x y₁) :=
          mul_le_mul_of_nonneg_right (hu₂1.trans hu₁R) hnonneg
      _ ≤ (t / R) * dist y₁ y₂ :=
          mul_le_mul_of_nonneg_left hsub (div_nonneg ht hR.le)
  have hd₂ : dist (Cslib.CAT0.geod x y₁ (t / dist x y₂))
      (Cslib.CAT0.geod x y₂ (t / dist x y₂)) ≤ (t / R) * dist y₁ y₂ := by
    calc dist (Cslib.CAT0.geod x y₁ (t / dist x y₂)) (Cslib.CAT0.geod x y₂ (t / dist x y₂))
        ≤ (t / dist x y₂) * dist y₁ y₂ :=
          Cslib.CAT0.dist_geod_geod_le x y₁ y₂ hu₂0 (hu₂1.trans hu₁1)
      _ ≤ (t / R) * dist y₁ y₂ :=
          mul_le_mul_of_nonneg_right (hu₂1.trans hu₁R) dist_nonneg
  linarith [dist_triangle (Cslib.CAT0.geod x y₁ (t / dist x y₁))
    (Cslib.CAT0.geod x y₁ (t / dist x y₂)) (Cslib.CAT0.geod x y₂ (t / dist x y₂))]

private theorem dist_segPoint_segPoint_le_mul {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    (x y₁ y₂ : X) {t R : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) (hR : 0 < R)
    (hy₁ : R ≤ dist x y₁) (hy₂ : R ≤ dist x y₂) :
    dist (segPoint x y₁ t) (segPoint x y₂ t) ≤ 2 * (t / R) * dist y₁ y₂ := by
  rcases le_total (dist x y₁) (dist x y₂) with hle | hle
  · exact dist_segPoint_segPoint_le_mul_of_le x y₁ y₂ ht htR hR hy₁ hle
  · rw [dist_comm (segPoint x y₁ t), dist_comm y₁ y₂]
    exact dist_segPoint_segPoint_le_mul_of_le x y₂ y₁ ht htR hR hy₂ hle

private theorem dist_segPoint_change_base_le {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    (x o y : X) {r : ℝ} (hr : 0 ≤ r) (hrx : r ≤ dist x y) (hro : r ≤ dist o y) :
    dist (segPoint x y r) (segPoint o y r) ≤ 2 * dist x o := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have h₁ : segPoint x y 0 = x := by
      apply dist_eq_zero.mp
      rw [dist_comm, dist_segPoint_left x y (le_refl 0), min_eq_left dist_nonneg]
    have h₂ : segPoint o y 0 = o := by
      apply dist_eq_zero.mp
      rw [dist_comm, dist_segPoint_left o y (le_refl 0), min_eq_left dist_nonneg]
    rw [h₁, h₂]
    linarith [@dist_nonneg _ _ x o]
  · letI : Cslib.CompleteCAT0Space X := toCslibCAT0
    have hRx : 0 < dist x y := hr_pos.trans_le hrx
    have hRo : 0 < dist o y := hr_pos.trans_le hro
    have hgx : segPoint x y r = Cslib.CAT0.geod x y (r / dist x y) :=
      segPoint_eq_geod_of_le x y hr hrx hRx
    have hgo : segPoint o y r = Cslib.CAT0.geod o y (r / dist o y) :=
      segPoint_eq_geod_of_le o y hr hro hRo
    rw [hgx, hgo]
    have hux0 : 0 ≤ r / dist x y := div_nonneg hr hRx.le
    have hux1 : r / dist x y ≤ 1 := (div_le_one hRx).mpr hrx
    have huo0 : 0 ≤ r / dist o y := div_nonneg hr hRo.le
    have huo1 : r / dist o y ≤ 1 := (div_le_one hRo).mpr hro
    have hd₁ : dist (Cslib.CAT0.geod x y (r / dist x y))
        (Cslib.CAT0.geod o y (r / dist x y)) ≤ dist x o := by
      have hc : dist (Cslib.CAT0.geod x y (r / dist x y))
          (Cslib.CAT0.geod o y (r / dist x y)) ≤
          (1 - r / dist x y) * dist x o + (r / dist x y) * dist y y :=
        dist_geod_geod_convex x y o y hux0 hux1
      rw [dist_self, mul_zero, add_zero] at hc
      exact hc.trans (mul_le_of_le_one_left dist_nonneg (by linarith))
    have hd₂ : dist (Cslib.CAT0.geod o y (r / dist x y))
        (Cslib.CAT0.geod o y (r / dist o y)) ≤ dist x o := by
      rcases le_total (r / dist x y) (r / dist o y) with hle | hle
      · rw [Cslib.CAT0.dist_geod_geod_self o y huo0 huo1 hux0 hle]
        have halg : (r / dist o y - r / dist x y) * dist o y =
            (r / dist x y) * (dist x y - dist o y) := by
          rw [sub_mul, mul_sub, div_mul_cancel₀ _ hRo.ne', div_mul_cancel₀ _ hRx.ne']
        rw [halg]
        have hsub : dist x y - dist o y ≤ dist x o := by linarith [dist_triangle x o y]
        calc (r / dist x y) * (dist x y - dist o y)
            ≤ (r / dist x y) * dist x o := mul_le_mul_of_nonneg_left hsub hux0
          _ ≤ 1 * dist x o := mul_le_mul_of_nonneg_right hux1 dist_nonneg
          _ = dist x o := one_mul _
      · rw [dist_comm, Cslib.CAT0.dist_geod_geod_self o y hux0 hux1 huo0 hle]
        have halg : (r / dist x y - r / dist o y) * dist o y =
            (r / dist x y) * (dist o y - dist x y) := by
          rw [sub_mul, mul_sub, div_mul_cancel₀ _ hRo.ne', div_mul_cancel₀ _ hRx.ne']
        rw [halg]
        have hsub : dist o y - dist x y ≤ dist x o := by
          have htri := dist_triangle o x y
          rw [dist_comm o x] at htri
          linarith
        calc (r / dist x y) * (dist o y - dist x y)
            ≤ (r / dist x y) * dist x o := mul_le_mul_of_nonneg_left hsub hux0
          _ ≤ 1 * dist x o := mul_le_mul_of_nonneg_right hux1 dist_nonneg
          _ = dist x o := one_mul _
    linarith [dist_triangle (Cslib.CAT0.geod x y (r / dist x y))
      (Cslib.CAT0.geod o y (r / dist x y)) (Cslib.CAT0.geod o y (r / dist o y))]

private theorem dist_segPoint_rayFrom_rayFrom_le {X : Type*} [MetricSpace X]
    [CompleteCAT0Space X] [ProperSpace X] (o x : X) (ξ : VisualBoundary X)
    {t R S : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) (hR : 0 < R) (hRS : R + dist o x ≤ S) :
    dist (segPoint x (rayFrom o ξ S) t) (rayFrom x ξ t) ≤ 2 * (t / R) * dist o x := by
  have hS : 0 ≤ S := by linarith [@dist_nonneg _ _ o x]
  have hy₁ : R ≤ dist x (rayFrom o ξ S) := by
    have h₁ : dist o (rayFrom o ξ S) = S := dist_base_rayFrom o ξ hS
    linarith [dist_triangle o x (rayFrom o ξ S)]
  have hy₂ : R ≤ dist x (rayFrom x ξ S) := by
    rw [dist_base_rayFrom x ξ hS]
    linarith [@dist_nonneg _ _ o x]
  have hseg : segPoint x (rayFrom x ξ S) t = rayFrom x ξ t :=
    segPoint_rayFrom x ξ ht (by linarith [@dist_nonneg _ _ o x])
  rw [← hseg]
  calc dist (segPoint x (rayFrom o ξ S) t) (segPoint x (rayFrom x ξ S) t)
      ≤ 2 * (t / R) * dist (rayFrom o ξ S) (rayFrom x ξ S) :=
        dist_segPoint_segPoint_le_mul x _ _ ht htR hR hy₁ hy₂
    _ ≤ 2 * (t / R) * dist o x :=
        mul_le_mul_of_nonneg_left (dist_rayFrom_rayFrom_le o x ξ hS)
          (mul_nonneg zero_le_two (div_nonneg ht hR.le))

private theorem exists_nat_scale_bound (D t C δ : ℝ) (hD : 0 ≤ D) (ht : 0 ≤ t)
    (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < (N : ℝ) - D ∧ t ≤ (N : ℝ) - D ∧
      (t / ((N : ℝ) - D)) * C < δ := by
  have h0 : 0 ≤ t * C / δ := div_nonneg (mul_nonneg ht hC) hδ.le
  have hN : D + t + 1 + t * C / δ ≤ (⌈D + t + 1 + t * C / δ⌉₊ : ℝ) := Nat.le_ceil _
  refine ⟨⌈D + t + 1 + t * C / δ⌉₊, by linarith, by linarith, ?_⟩
  have hR : 0 < (⌈D + t + 1 + t * C / δ⌉₊ : ℝ) - D := by linarith
  have heq : (t / ((⌈D + t + 1 + t * C / δ⌉₊ : ℝ) - D)) * C =
      (t * C) / ((⌈D + t + 1 + t * C / δ⌉₊ : ℝ) - D) := by ring
  rw [heq, div_lt_iff₀ hR]
  have h1 : δ * (1 + t * C / δ) ≤ δ * ((⌈D + t + 1 + t * C / δ⌉₊ : ℝ) - D) :=
    mul_le_mul_of_nonneg_left (by linarith) hδ.le
  rw [mul_add, mul_one, mul_div_cancel₀ _ hδ.ne'] at h1
  linarith

private theorem continuous_rayFrom_eval_base {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o x : X) {t : ℝ} (ht : 0 ≤ t) :
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
    Continuous (fun ξ : VisualBoundary X => rayFrom x ξ t) := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  rw [Metric.continuous_iff']
  intro ξ₀ ε hε
  obtain ⟨N, hR_pos, htR, hbound⟩ :=
    exists_nat_scale_bound (dist o x) t (2 * dist o x) (ε / 3)
      dist_nonneg ht (mul_nonneg zero_le_two dist_nonneg) (by linarith)
  have herr : ∀ ξ : VisualBoundary X,
      dist (segPoint x (rayFrom o ξ (N : ℝ)) t) (rayFrom x ξ t) < ε / 3 := by
    intro ξ
    have hle := dist_segPoint_rayFrom_rayFrom_le (S := (N : ℝ)) o x ξ ht htR hR_pos
      (sub_add_cancel (N : ℝ) (dist o x)).le
    have heq : 2 * (t / ((N : ℝ) - dist o x)) * dist o x =
        (t / ((N : ℝ) - dist o x)) * (2 * dist o x) := by ring
    linarith
  have hfN : Continuous (fun ξ : VisualBoundary X => segPoint x (rayFrom o ξ (N : ℝ)) t) :=
    (continuous_segPoint_right x ht).comp (continuous_rayFrom_eval o (Nat.cast_nonneg N))
  filter_upwards [Metric.tendsto_nhds.mp hfN.continuousAt (ε / 3) (by linarith)] with ξ hξ
  have h₁ := herr ξ
  have h₂ := herr ξ₀
  rw [dist_comm] at h₁
  linarith [dist_triangle (rayFrom x ξ t) (segPoint x (rayFrom o ξ (N : ℝ)) t) (rayFrom x ξ₀ t),
    dist_triangle (segPoint x (rayFrom o ξ (N : ℝ)) t)
      (segPoint x (rayFrom o ξ₀ (N : ℝ)) t) (rayFrom x ξ₀ t)]

private theorem tendsto_inl_inr_iff {X : Type*} [MetricSpace X]
    (o : X) (p : ℕ → X) (ζ : VisualBoundary X) :
    Tendsto (fun k => (Sum.inl (p k) : VisualCompactification X)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr ζ)) ↔
    ∀ n : ℕ, Tendsto (fun k => segPoint o (p k) (n : ℝ)) atTop (𝓝 (rayFrom o ζ (n : ℝ))) := by
  change Tendsto (fun k => (Sum.inl (p k) : VisualCompactification X)) atTop
    (@nhds _ (TopologicalSpace.induced (fun z (n : ℕ) => radialPoint o z (n : ℝ))
      Pi.topologicalSpace) (Sum.inr ζ)) ↔ _
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  rfl

private theorem tendsto_dist_atTop_of_tendsto_inr {X : Type*} [MetricSpace X]
    [CompleteCAT0Space X] [ProperSpace X] {o : X} {p : ℕ → X} {ζ : VisualBoundary X}
    (hp : Tendsto (fun k => (Sum.inl (p k) : VisualCompactification X)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr ζ))) :
    Tendsto (fun k => dist o (p k)) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  let m : ℕ := ⌈max B 0⌉₊ + 1
  have hm_tendsto : Tendsto (fun k => segPoint o (p k) (m : ℝ)) atTop
      (𝓝 (rayFrom o ζ (m : ℝ))) := (tendsto_inl_inr_iff o p ζ).mp hp m
  filter_upwards [Metric.tendsto_nhds.mp hm_tendsto 1 zero_lt_one] with k hk
  have h₁ : (m : ℝ) = dist o (rayFrom o ζ (m : ℝ)) :=
    (dist_base_rayFrom o ζ (Nat.cast_nonneg m)).symm
  have h₂ : dist o (segPoint o (p k) (m : ℝ)) ≤ dist o (p k) := by
    rw [dist_segPoint_left o (p k) (Nat.cast_nonneg m)]
    exact min_le_right _ _
  have h₃ := dist_triangle o (segPoint o (p k) (m : ℝ)) (rayFrom o ζ (m : ℝ))
  have h₄ : B ≤ (m : ℝ) - 1 := by
    have hceil : max B 0 ≤ (⌈max B 0⌉₊ : ℝ) := Nat.le_ceil _
    have hm_cast : (m : ℝ) = (⌈max B 0⌉₊ : ℝ) + 1 := Nat.cast_add_one ⌈max B 0⌉₊
    linarith [le_max_left B 0]
  linarith

private theorem tendsto_segPoint_rayFrom_of_tendsto_inr {X : Type*} [MetricSpace X]
    [CompleteCAT0Space X] [ProperSpace X] {o : X} {p : ℕ → X} {ζ : VisualBoundary X}
    (hp : Tendsto (fun k => (Sum.inl (p k) : VisualCompactification X)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr ζ)))
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k => segPoint o (p k) t) atTop (𝓝 (rayFrom o ζ t)) := by
  let n : ℕ := ⌈t⌉₊
  have htn : t ≤ (n : ℝ) := Nat.le_ceil t
  have h₁ : (fun k => segPoint o (p k) t) =
      (fun y => segPoint o y t) ∘ (fun k => segPoint o (p k) (n : ℝ)) := by
    ext k
    exact (segPoint_segPoint o (p k) ht htn).symm
  rw [h₁, ← segPoint_rayFrom o ζ ht htn]
  exact ((continuous_segPoint_right o ht).tendsto _).comp ((tendsto_inl_inr_iff o p ζ).mp hp n)

private theorem tendsto_inl_inr_of_dist_bdd {X : Type*} [MetricSpace X]
    [CompleteCAT0Space X] [ProperSpace X] {o : X} {p q : ℕ → X} {ζ : VisualBoundary X}
    (hp : Tendsto (fun k => (Sum.inl (p k) : VisualCompactification X)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr ζ)))
    {M : ℝ} (hM : ∀ k, dist (p k) (q k) ≤ M) :
    Tendsto (fun k => (Sum.inl (q k) : VisualCompactification X)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr ζ)) := by
  rw [tendsto_inl_inr_iff]
  intro n
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C : ℝ := max M 0
  have hC0 : 0 ≤ C := le_max_right M 0
  obtain ⟨N, hR_pos, hnR, hbound⟩ :=
    exists_nat_scale_bound 0 (n : ℝ) (2 * C) (ε / 2)
      (le_refl 0) (Nat.cast_nonneg n) (mul_nonneg zero_le_two hC0) (by linarith)
  rw [sub_zero] at hR_pos hnR hbound
  have hdist := tendsto_dist_atTop_of_tendsto_inr hp
  have hp_n := (tendsto_inl_inr_iff o p ζ).mp hp n
  filter_upwards [Filter.tendsto_atTop.mp hdist ((N : ℝ) + C),
    Metric.tendsto_nhds.mp hp_n (ε / 2) (by linarith)] with k hk_dist hk_seg
  have hpk_C : dist (p k) (q k) ≤ C := (hM k).trans (le_max_left M 0)
  have hy₁ : (N : ℝ) ≤ dist o (p k) := by linarith
  have hy₂ : (N : ℝ) ≤ dist o (q k) := by
    have htri := dist_triangle o (q k) (p k)
    rw [dist_comm (q k) (p k)] at htri
    linarith
  have hseg := dist_segPoint_segPoint_le_mul o (p k) (q k) (Nat.cast_nonneg n) hnR hR_pos hy₁ hy₂
  have hseg' : dist (segPoint o (p k) (n : ℝ)) (segPoint o (q k) (n : ℝ)) < ε / 2 := by
    calc dist (segPoint o (p k) (n : ℝ)) (segPoint o (q k) (n : ℝ))
        ≤ 2 * ((n : ℝ) / (N : ℝ)) * dist (p k) (q k) := hseg
      _ ≤ 2 * ((n : ℝ) / (N : ℝ)) * C :=
          mul_le_mul_of_nonneg_left hpk_C
            (mul_nonneg zero_le_two (div_nonneg (Nat.cast_nonneg n) hR_pos.le))
      _ = ((n : ℝ) / (N : ℝ)) * (2 * C) := by ring
      _ < ε / 2 := hbound
  rw [dist_comm] at hseg'
  linarith [dist_triangle (segPoint o (q k) (n : ℝ)) (segPoint o (p k) (n : ℝ))
    (rayFrom o ζ (n : ℝ))]

private theorem tendsto_inl_inr_change_base {X : Type*} [MetricSpace X]
    [CompleteCAT0Space X] [ProperSpace X] {o : X} {p : ℕ → X} {ζ : VisualBoundary X}
    (hp : Tendsto (fun k => (Sum.inl (p k) : VisualCompactification X)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr ζ)))
    (x : X) :
    Tendsto (fun k => (Sum.inl (p k) : VisualCompactification X)) atTop
      (@nhds _ (visualCompactTopology x) (Sum.inr ζ)) := by
  rw [tendsto_inl_inr_iff]
  intro n
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hD0 : 0 ≤ dist o x := dist_nonneg
  obtain ⟨N, hR_pos, hnR, hbound⟩ :=
    exists_nat_scale_bound (dist o x) (n : ℝ) (4 * dist o x) (ε / 3)
      hD0 (Nat.cast_nonneg n) (by linarith) (by linarith)
  let R : ℝ := (N : ℝ) - dist o x
  have hdist := tendsto_dist_atTop_of_tendsto_inr hp
  have hp_N := (tendsto_inl_inr_iff o p ζ).mp hp N
  filter_upwards [Filter.tendsto_atTop.mp hdist ((N : ℝ) + dist o x),
    Metric.tendsto_nhds.mp hp_N (ε / 3) (by linarith)] with k hk_dist hk_seg
  have hNo : (N : ℝ) ≤ dist o (p k) := by linarith
  have hNx : (N : ℝ) ≤ dist x (p k) := by
    have htri := dist_triangle o x (p k)
    linarith
  have hnN : (n : ℝ) ≤ (N : ℝ) := by linarith
  let zk := segPoint x (p k) (N : ℝ)
  let wk := segPoint o (p k) (N : ℝ)
  have hzk_dist : dist x zk = (N : ℝ) := by
    change dist x (segPoint x (p k) (N : ℝ)) = (N : ℝ)
    rw [dist_segPoint_left x (p k) (Nat.cast_nonneg N), min_eq_left hNx]
  have hwk_dist : dist o wk = (N : ℝ) := by
    change dist o (segPoint o (p k) (N : ℝ)) = (N : ℝ)
    rw [dist_segPoint_left o (p k) (Nat.cast_nonneg N), min_eq_left hNo]
  have hzk_R : R ≤ dist x zk := by linarith
  have hwk_R : R ≤ dist x wk := by
    have htri := dist_triangle o x wk
    linarith
  have hzw : dist zk wk ≤ 2 * dist o x := by
    have hchg := dist_segPoint_change_base_le x o (p k) (Nat.cast_nonneg N) hNx hNo
    rwa [dist_comm x o] at hchg
  have hd₁ : dist (segPoint x (p k) (n : ℝ)) (segPoint x wk (n : ℝ)) < ε / 3 := by
    rw [← segPoint_segPoint x (p k) (Nat.cast_nonneg n) hnN]
    calc dist (segPoint x zk (n : ℝ)) (segPoint x wk (n : ℝ))
        ≤ 2 * ((n : ℝ) / R) * dist zk wk :=
          dist_segPoint_segPoint_le_mul x zk wk (Nat.cast_nonneg n) hnR hR_pos hzk_R hwk_R
      _ ≤ 2 * ((n : ℝ) / R) * (2 * dist o x) :=
          mul_le_mul_of_nonneg_left hzw
            (mul_nonneg zero_le_two (div_nonneg (Nat.cast_nonneg n) hR_pos.le))
      _ = ((n : ℝ) / R) * (4 * dist o x) := by ring
      _ < ε / 3 := hbound
  have hd₂ : dist (segPoint x wk (n : ℝ)) (segPoint x (rayFrom o ζ (N : ℝ)) (n : ℝ)) < ε / 3 :=
    (dist_segPoint_le x (Nat.cast_nonneg n) wk (rayFrom o ζ (N : ℝ))).trans_lt hk_seg
  have hd₃ : dist (segPoint x (rayFrom o ζ (N : ℝ)) (n : ℝ)) (rayFrom x ζ (n : ℝ)) < ε / 3 := by
    have hle := dist_segPoint_rayFrom_rayFrom_le (S := (N : ℝ)) o x ζ (Nat.cast_nonneg n) hnR hR_pos
      (sub_add_cancel (N : ℝ) (dist o x)).le
    have h4 : 2 * ((n : ℝ) / R) * dist o x ≤ ((n : ℝ) / R) * (4 * dist o x) := by
      have hdiv : 0 ≤ (n : ℝ) / R := div_nonneg (Nat.cast_nonneg n) hR_pos.le
      nlinarith
    exact hle.trans_lt (h4.trans_lt hbound)
  linarith [dist_triangle (segPoint x (p k) (n : ℝ)) (segPoint x wk (n : ℝ)) (rayFrom x ζ (n : ℝ)),
    dist_triangle (segPoint x wk (n : ℝ)) (segPoint x (rayFrom o ζ (N : ℝ)) (n : ℝ))
      (rayFrom x ζ (n : ℝ))]

private theorem exists_subseq_tendsto_inr_of_dist_atTop {X : Type*} [MetricSpace X]
    [CompleteCAT0Space X] [ProperSpace X] (o : X) (p : ℕ → X)
    (hdist : Tendsto (fun n => dist o (p n)) atTop atTop) :
    ∃ (ζ : VisualBoundary X) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => (Sum.inl (p (φ k)) : VisualCompactification X)) atTop
        (@nhds _ (visualCompactTopology o) (Sum.inr ζ)) := by
  letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
  haveI : CompactSpace (VisualCompactification X) := compactSpace_visualCompactTopology o
  haveI : SecondCountableTopology (VisualCompactification X) :=
    secondCountable_visualCompactTopology o
  obtain ⟨z, φ, hφ, hz⟩ :=
    CompactSpace.tendsto_subseq (fun n => (Sum.inl (p n) : VisualCompactification X))
  cases z with
  | inr ζ => exact ⟨ζ, φ, hφ, hz⟩
  | inl y =>
    exfalso
    let m : ℕ := ⌈dist o y⌉₊ + 1
    have hm_tendsto : Tendsto (fun k => segPoint o (p (φ k)) (m : ℝ)) atTop
        (𝓝 (segPoint o y (m : ℝ))) := by
      have hz' : Tendsto (fun k => (Sum.inl (p (φ k)) : VisualCompactification X)) atTop
          (@nhds _ (TopologicalSpace.induced (fun z (n : ℕ) => radialPoint o z (n : ℝ))
            Pi.topologicalSpace) (Sum.inl y)) := hz
      rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds] at hz'
      exact hz' m
    have hlt : dist o y + 1 ≤ (m : ℝ) := by
      have hceil : dist o y ≤ (⌈dist o y⌉₊ : ℝ) := Nat.le_ceil _
      have hm_cast : (m : ℝ) = (⌈dist o y⌉₊ : ℝ) + 1 := Nat.cast_add_one ⌈dist o y⌉₊
      linarith
    have hym : dist o y ≤ (m : ℝ) := by linarith
    rw [segPoint_eq_self_of_dist_le hym] at hm_tendsto
    have hev₁ := (Filter.tendsto_atTop.mp (hdist.comp hφ.tendsto_atTop)) (m : ℝ)
    have hev₂ := Metric.tendsto_nhds.mp hm_tendsto (1 / 2) (by linarith)
    rw [Filter.eventually_atTop] at hev₁ hev₂
    obtain ⟨k₁, hk₁⟩ := hev₁
    obtain ⟨k₂, hk₂⟩ := hev₂
    let k := max k₁ k₂
    have hmk₁ : (m : ℝ) ≤ dist o (p (φ k)) := hk₁ k (le_max_left k₁ k₂)
    have hmk₂ : dist (segPoint o (p (φ k)) (m : ℝ)) y < 1 / 2 := hk₂ k (le_max_right k₁ k₂)
    have hmk_eq : dist o (segPoint o (p (φ k)) (m : ℝ)) = (m : ℝ) := by
      rw [dist_segPoint_left o (p (φ k)) (Nat.cast_nonneg m), min_eq_left hmk₁]
    have htri := dist_triangle o y (segPoint o (p (φ k)) (m : ℝ))
    rw [dist_comm y (segPoint o (p (φ k)) (m : ℝ))] at htri
    linarith

private theorem SymmetricFinSuppGenProb.induction {H : Type*} [Group H]
    (μ : SymmetricFinSuppGenProb H) {P : H → Prop}
    (hone : P 1)
    (hmul : ∀ g₁ g₂ : H, P g₁ → P g₂ → P (g₁ * g₂))
    (hsupp : ∀ h ∈ μ.support, P h) :
    ∀ g : H, P g := by
  let K : Subgroup H :=
    { carrier := { g : H | P g ∧ P g⁻¹ }
      one_mem' := ⟨hone, by simpa only [inv_one] using hone⟩
      mul_mem' := fun ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩ =>
        ⟨hmul _ _ h₁ h₂, by rw [mul_inv_rev]; exact hmul _ _ h₂' h₁'⟩
      inv_mem' := fun ⟨h₁, h₂⟩ => ⟨h₂, by rwa [inv_inv]⟩ }
  have hle : (⊤ : Subgroup H) ≤ K := by
    rw [← μ.generates, Subgroup.closure_le]
    intro h hh
    have hh' : h⁻¹ ∈ μ.support :=
      (μ.mem_support_iff h⁻¹).mpr (by rw [μ.symm]; exact (μ.mem_support_iff h).mp hh)
    exact ⟨hsupp h hh, hsupp h⁻¹ hh'⟩
  exact fun g => (hle (Subgroup.mem_top g)).1

/-! ### Main theorems -/

/-- **Lemma 3.1** (Existence of minimal carriers from properness):
If `X` is a nonempty proper complete CAT(0) space and `H` acts by isometries with no fixed point
in `∂X`, then `X` contains a minimal nonempty closed geodesically convex `H`-invariant subspace. -/
theorem exists_minimalCarrier_of_nofix {X H : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] [Nonempty X] [Group H] (ρ : H →* (X ≃ᵢ X))
    (hnofix : ∀ ξ : VisualBoundary X, ∃ h : H, isoActBoundary (ρ h) ξ ≠ ξ) :
    ∃ V : Set X, IsMinimalCarrier ρ V := by
  obtain ⟨o⟩ := ‹Nonempty X›
  let S : Set (Set X) :=
    {C : Set X | C.Nonempty ∧ IsClosed C ∧ IsGeodConvex C ∧ ∀ h : H, ∀ v ∈ C, ρ h v ∈ C}
  have huniv : (Set.univ : Set X) ∈ S :=
    ⟨⟨o, Set.mem_univ o⟩, isClosed_univ, fun _ _ _ _ _ _ _ _ => Set.mem_univ _,
      fun _ _ _ => Set.mem_univ _⟩
  obtain ⟨V, -, hVmin⟩ := zorn_superset_nonempty S (fun c hcS hc_chain hc_ne => by
    refine ⟨⋂₀ c, ⟨?_, isClosed_sInter fun C hC => (hcS hC).2.1,
      fun x hx y hy t ht b hb => Set.mem_sInter.mpr fun C hC =>
        (hcS hC).2.2.1 x (Set.mem_sInter.mp hx C hC) y (Set.mem_sInter.mp hy C hC) t ht b hb,
      fun h v hv => Set.mem_sInter.mpr fun C hC =>
        (hcS hC).2.2.2 h v (Set.mem_sInter.mp hv C hC)⟩,
      fun C hC => Set.sInter_subset_of_mem hC⟩
    by_contra h_empty
    have h_eq_empty : ⋂₀ c = ∅ := Set.not_nonempty_iff_eq_empty.mp h_empty
    obtain ⟨C₀, hC₀⟩ := hc_ne
    haveI : Nonempty c := ⟨⟨C₀, hC₀⟩⟩
    have hdir : Directed (· ⊇ ·) (fun i : c => (i : Set X)) := by
      rintro ⟨A, hA⟩ ⟨B, hB⟩
      by_cases hAB : A = B
      · subst hAB
        exact ⟨⟨A, hA⟩, Subset.rfl, Subset.rfl⟩
      · rcases hc_chain hA hB hAB with h | h
        · exact ⟨⟨A, hA⟩, Subset.rfl, h⟩
        · exact ⟨⟨B, hB⟩, h, Subset.rfl⟩
    have hex_disj : ∀ n : ℕ, ∃ C ∈ c, Disjoint (Metric.closedBall o (n : ℝ)) C := by
      intro n
      have hdisj_all : Disjoint (Metric.closedBall o (n : ℝ)) (⋂ i : c, (i : Set X)) := by
        rw [← Set.sInter_eq_iInter, h_eq_empty]
        exact Set.disjoint_iff.mpr fun _ hx => hx.2
      obtain ⟨i, hi⟩ := (isCompact_closedBall o (n : ℝ)).elim_directed_family_closed
        (fun i : c => (i : Set X)) (fun i => (hcS i.2).2.1) hdisj_all hdir
      exact ⟨i.1, i.2, hi⟩
    choose C hCc hCdisj using hex_disj
    have hCS : ∀ n, C n ∈ S := fun n => hcS (hCc n)
    let p : ℕ → X := fun n => projConvex (hCS n).2.1 (hCS n).1 (hCS n).2.2.1 o
    have hdist : Tendsto (fun n => dist o (p n)) atTop atTop := by
      refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
      have hp_mem : p n ∈ C n := projConvex_mem (hCS n).2.1 (hCS n).1 (hCS n).2.2.1 o
      have hp_not_ball : p n ∉ Metric.closedBall o (n : ℝ) :=
        Set.disjoint_right.mp (hCdisj n) hp_mem
      rw [Metric.mem_closedBall, dist_comm] at hp_not_ball
      linarith
    obtain ⟨ζ, φ, _, hζ⟩ := exists_subseq_tendsto_inr_of_dist_atTop o p hdist
    obtain ⟨h, hne⟩ := hnofix ζ
    have hp_proj : ∀ n : ℕ,
        ρ h (p n) = projConvex (hCS n).2.1 (hCS n).1 (hCS n).2.2.1 (ρ h o) := by
      intro n
      refine eq_projConvex_of_dist_le (hCS n).2.1 (hCS n).1 (hCS n).2.2.1
        ((hCS n).2.2.2 h (p n) (projConvex_mem (hCS n).2.1 (hCS n).1 (hCS n).2.2.1 o)) ?_
      intro q hq
      have hq' : ρ h (ρ h⁻¹ q) = q := by
        change (ρ h * ρ h⁻¹) q = q
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      calc dist (ρ h o) (ρ h (p n))
          = dist o (p n) := (ρ h).isometry.dist_eq o (p n)
        _ ≤ dist o (ρ h⁻¹ q) :=
            dist_projConvex_le (hCS n).2.1 (hCS n).1 (hCS n).2.2.1 o ((hCS n).2.2.2 h⁻¹ q hq)
        _ = dist (ρ h o) (ρ h (ρ h⁻¹ q)) := ((ρ h).isometry.dist_eq o (ρ h⁻¹ q)).symm
        _ = dist (ρ h o) q := by rw [hq']
    have hbdd : ∀ k : ℕ, dist (p (φ k)) (ρ h (p (φ k))) ≤ dist o (ρ h o) := by
      intro k
      rw [hp_proj (φ k)]
      exact dist_projConvex_projConvex_le (hCS (φ k)).2.1 (hCS (φ k)).1 (hCS (φ k)).2.2.1 o (ρ h o)
    have ht₁ : Tendsto (fun k => (Sum.inl (ρ h (p (φ k))) : VisualCompactification X)) atTop
        (@nhds _ (visualCompactTopology o) (Sum.inr ζ)) :=
      tendsto_inl_inr_of_dist_bdd hζ hbdd
    have ht₂_go : Tendsto (fun k => (Sum.inl (ρ h (p (φ k))) : VisualCompactification X)) atTop
        (@nhds _ (visualCompactTopology (ρ h o)) (Sum.inr (isoActBoundary (ρ h) ζ))) := by
      rw [tendsto_inl_inr_iff]
      intro m
      have hm := (tendsto_inl_inr_iff o (fun k => p (φ k)) ζ).mp hζ m
      have hgm : Tendsto (fun k => ρ h (segPoint o (p (φ k)) (m : ℝ))) atTop
          (𝓝 (ρ h (rayFrom o ζ (m : ℝ)))) :=
        ((ρ h).isometry.continuous.tendsto _).comp hm
      simp_rw [segPoint_iso (ρ h) o _ (m : ℝ),
        ← rayFrom_isoAct (ρ h) o ζ (Nat.cast_nonneg m)] at hgm
      exact hgm
    have ht₂ : Tendsto (fun k => (Sum.inl (ρ h (p (φ k))) : VisualCompactification X)) atTop
        (@nhds _ (visualCompactTopology o) (Sum.inr (isoActBoundary (ρ h) ζ))) :=
      tendsto_inl_inr_change_base ht₂_go o
    letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
    haveI : T2Space (VisualCompactification X) := t2Space_visualCompactTopology o
    have heq : (Sum.inr (isoActBoundary (ρ h) ζ) : VisualCompactification X) = Sum.inr ζ :=
      tendsto_nhds_unique ht₂ ht₁
    exact hne (Sum.inr.inj heq)) Set.univ huniv
  exact ⟨V, hVmin.prop.1, hVmin.prop.2.1, hVmin.prop.2.2.1, hVmin.prop.2.2.2,
    fun W hWV hW_ne hW_closed hW_conv hW_inv =>
      hVmin.eq_of_subset ⟨hW_ne, hW_closed, hW_conv, hW_inv⟩ hWV⟩

/-- Every visually closed subset `Z ⊆ ∂X` is Tits-complete (derived directly from
`BH99.tits_complete` and `BH99.tits_tendsto_visual`). -/
theorem titsComplete_of_visualClosed_of_BH99 {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) (hBH99 : BH99TitsCAT1Input o)
    {Z : Set (VisualBoundary X)} (hZ : @IsClosed _ (visualBoundaryTopology o) Z) :
    IsTitsComplete o Z := by
  intro u hu hCauchy
  obtain ⟨z, -, hz⟩ := hBH99.tits_complete u (fun n => Set.mem_univ (u n)) hCauchy
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  have hvis : Tendsto u atTop (𝓝 z) := hBH99.tits_tendsto_visual u z hz
  exact ⟨z, hZ.mem_of_tendsto hvis (Eventually.of_forall hu), hz⟩

/-- An arbitrary intersection of `π`-convex subsets of `∂X` is `π`-convex (derived directly from
`BH99.unique_tits_geodesic`). -/
theorem piConvex_iInter_of_BH99 {X ι : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) (hBH99 : BH99TitsCAT1Input o)
    {S : ι → Set (VisualBoundary X)} (hS : ∀ i, IsPiConvex o (S i)) :
    IsPiConvex o (⋂ i, S i) := by
  intro ξ hξ η hη hlt
  have huniv_conv : IsPiConvex o (idealBoundary (Set.univ : Set X)) :=
    hBH99.piConvex_idealBoundary Set.univ isClosed_univ (fun _ _ _ _ _ _ _ _ => Set.mem_univ _)
  have hξ_univ : ξ ∈ idealBoundary (Set.univ : Set X) :=
    ⟨rayFromRay o ξ, fun _ _ => Set.mem_univ _, rayFromRay_mk o ξ⟩
  have hη_univ : η ∈ idealBoundary (Set.univ : Set X) :=
    ⟨rayFromRay o η, fun _ _ => Set.mem_univ _, rayFromRay_mk o η⟩
  obtain ⟨γ, hγ0, hγ1, -, hγiso⟩ := huniv_conv ξ hξ_univ η hη_univ hlt
  refine ⟨γ, hγ0, hγ1, fun t ht => Set.mem_iInter.mpr fun i => ?_, hγiso⟩
  obtain ⟨γi, hγi0, hγi1, hγi_mem, hγi_iso⟩ :=
    hS i ξ (Set.mem_iInter.mp hξ i) η (Set.mem_iInter.mp hη i) hlt
  rw [hBH99.unique_tits_geodesic ξ η hlt γ γi hγ0 hγ1 hγiso hγi0 hγi1 hγi_iso t ht]
  exact hγi_mem t ht

private theorem piConvex_inter_of_BH99 {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) (hBH99 : BH99TitsCAT1Input o)
    {A B : Set (VisualBoundary X)} (hA : IsPiConvex o A) (hB : IsPiConvex o B) :
    IsPiConvex o (A ∩ B) := by
  have heq : A ∩ B = ⋂ b : Bool, if b then A else B := by
    ext ξ
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun ⟨h₁, h₂⟩ b => by cases b <;> assumption, fun h => ⟨h true, h false⟩⟩
  rw [heq]
  exact piConvex_iInter_of_BH99 o hBH99 fun b => by cases b <;> assumption

/-- The ideal boundary `∂_∞ C` of a closed geodesically convex subset `C ⊆ X` is visually closed. -/
theorem isClosed_idealBoundary {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) {C : Set X} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : IsGeodConvex C) :
    @IsClosed _ (visualBoundaryTopology o) (idealBoundary C) := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  obtain ⟨x, hx⟩ := hC_ne
  have heq : idealBoundary C = ⋂ n : ℕ, (fun ξ : VisualBoundary X => rayFrom x ξ (n : ℝ)) ⁻¹' C := by
    ext ξ
    simp only [Set.mem_iInter, Set.mem_preimage]
    refine ⟨fun hξ n => rayFrom_mem_of_mem_idealBoundary hC_closed hC_conv hx hξ (Nat.cast_nonneg n),
      fun h => ⟨rayFromRay x ξ, fun t ht => ?_, rayFromRay_mk x ξ⟩⟩
    rw [← rayFrom_eq_rayFromRay, ← segPoint_rayFrom x ξ ht (Nat.le_ceil t)]
    exact segPoint_mem_of_convex hC_conv hx (h ⌈t⌉₊) t
  rw [heq]
  exact isClosed_iInter fun n =>
    hC_closed.preimage (continuous_rayFrom_eval_base o x (Nat.cast_nonneg n))

/-- **Lemma 3.2** (Decreasing closed convex sets with empty intersection):
Let `V ⊆ X` be nonempty, closed, geodesically convex with `o ∈ V` and `HasFiniteGeomTitsDim o V`,
and let `C : ℕ → Set X` be antitone with each `C n ⊆ V` nonempty, closed, geodesically convex,
and `⋂ n, C n = ∅`. Set `Z := ⋂ n, idealBoundary (C n)` and
`Zstar := {α ∈ Z | ∀ η ∈ Z, angDist o α η ≤ π / 2}`. Then `Z` and `Zstar` are nonempty,
Tits-complete, and `π`-convex, `Zstar` has Tits diameter `≤ π / 2`, and `Zstar` admits a unique
angular circumcenter `c ∈ Zstar ⊆ idealBoundary V` fixed by every isometry preserving `Z`. -/
theorem decreasing_sublevel_center {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] {V : Set X} {o : X} (ho : o ∈ V)
    (hV_closed : IsClosed V) (hV_conv : IsGeodConvex V)
    (hV_dim : HasFiniteGeomTitsDim o V)
    (hBH99 : BH99TitsCAT1Input o) (hJung : MCF26JungCenterInput o V)
    (C : ℕ → Set X) (hC_sub : ∀ n, C n ⊆ V)
    (hC_ne : ∀ n, (C n).Nonempty) (hC_closed : ∀ n, IsClosed (C n))
    (hC_conv : ∀ n, IsGeodConvex (C n)) (hC_anti : Antitone C)
    (hC_empty : (⋂ n, C n) = ∅)
    -- Busemann helper properties (supplied from `Busemann.lean` at call site):
    (hbus_tendsto : ∀ (p : X) (ξ : VisualBoundary X) (x : X),
      Tendsto (fun t : ℝ => dist x (rayFrom p ξ t) - t) atTop (𝓝 (busemann p ξ x)))
    (hbus_change : ∀ (p q : X) (ξ : VisualBoundary X) (x : X),
      busemann p ξ x = busemann q ξ x - busemann q ξ p)
    (hbus_self : ∀ (p : X) (ξ : VisualBoundary X), busemann p ξ p = 0)
    (hbus_convex : ∀ (p : X) (ξ : VisualBoundary X) {x y b : X} {u : ℝ},
      u ∈ Set.Icc (0 : ℝ) 1 → IsPointAt x y u b →
      busemann p ξ b ≤ (1 - u) * busemann p ξ x + u * busemann p ξ y)
    (hbus_lip : ∀ (p : X) (ξ : VisualBoundary X) (x y : X),
      |busemann p ξ x - busemann p ξ y| ≤ dist x y)
    (hbus_slope : ∀ (p : X) (ξ η : VisualBoundary X),
      Tendsto (fun t : ℝ => busemann p ξ (rayFrom p η t) / t) atTop
        (𝓝 (-Real.cos (angDist p ξ η)))) :
    let Z : Set (VisualBoundary X) := ⋂ n, idealBoundary (C n)
    let Zstar : Set (VisualBoundary X) := {α ∈ Z | ∀ η ∈ Z, angDist o α η ≤ Real.pi / 2}
    Z.Nonempty ∧ Zstar.Nonempty ∧
    ∃ c ∈ Zstar, c ∈ idealBoundary V ∧
      ∀ g : X ≃ᵢ X, (∀ ξ, ξ ∈ Z ↔ isoActBoundary g ξ ∈ Z) → isoActBoundary g c = c := by
  have _ := ho
  intro Z Zstar
  let p : ℕ → X := fun n => projConvex (hC_closed n) (hC_ne n) (hC_conv n) o
  have hdist : Tendsto (fun n => dist o (p n)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    have hdir : Directed (· ⊇ ·) C := fun i j =>
      ⟨max i j, hC_anti (le_max_left i j), hC_anti (le_max_right i j)⟩
    have hdisj_all : Disjoint (Metric.closedBall o R) (⋂ n, C n) := by
      rw [hC_empty]
      exact Set.disjoint_iff.mpr fun _ hx => hx.2
    obtain ⟨N, hN⟩ := (isCompact_closedBall o R).elim_directed_family_closed
      C hC_closed hdisj_all hdir
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have hp_mem : p n ∈ C N :=
      hC_anti hn (projConvex_mem (hC_closed n) (hC_ne n) (hC_conv n) o)
    have hp_not_ball : p n ∉ Metric.closedBall o R :=
      Set.disjoint_right.mp hN hp_mem
    rw [Metric.mem_closedBall, dist_comm] at hp_not_ball
    linarith
  obtain ⟨ζ, φ, hφ, hζ⟩ := exists_subseq_tendsto_inr_of_dist_atTop o p hdist
  have hζZ : ζ ∈ Z := by
    refine Set.mem_iInter.mpr fun m => ?_
    obtain ⟨x, hx⟩ := hC_ne m
    have hζx := tendsto_inl_inr_change_base hζ x
    refine ⟨rayFromRay x ζ, fun t ht => ?_, rayFromRay_mk x ζ⟩
    rw [← rayFrom_eq_rayFromRay]
    have htend := tendsto_segPoint_rayFrom_of_tendsto_inr hζx ht
    refine (hC_closed m).mem_of_tendsto htend ?_
    rw [Filter.eventually_atTop]
    refine ⟨m, fun k hk => ?_⟩
    have hpk_mem : p (φ k) ∈ C m :=
      hC_anti (hk.trans (hφ.id_le k))
        (projConvex_mem (hC_closed (φ k)) (hC_ne (φ k)) (hC_conv (φ k)) o)
    exact segPoint_mem_of_convex (hC_conv m) hx hpk_mem t
  have hζ_star : ζ ∈ Zstar := by
    refine ⟨hζZ, fun η hη => ?_⟩
    have hbus_pk : ∀ k : ℕ, busemann o η (p (φ k)) ≤ 0 := by
      intro k
      have hη_k : η ∈ idealBoundary (C (φ k)) := Set.mem_iInter.mp hη (φ k)
      have hpk_mem : p (φ k) ∈ C (φ k) :=
        projConvex_mem (hC_closed (φ k)) (hC_ne (φ k)) (hC_conv (φ k)) o
      have hnonneg : 0 ≤ busemann (p (φ k)) η o := by
        refine ge_of_tendsto (hbus_tendsto (p (φ k)) η o) ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hray_mem : rayFrom (p (φ k)) η t ∈ C (φ k) :=
          rayFrom_mem_of_mem_idealBoundary (hC_closed (φ k)) (hC_conv (φ k)) hpk_mem hη_k ht
        have hsq := dist_projConvex_sq_add_sq_le (hC_closed (φ k)) (hC_ne (φ k)) (hC_conv (φ k))
          o hray_mem
        have hbase : dist (p (φ k)) (rayFrom (p (φ k)) η t) = t :=
          dist_base_rayFrom (p (φ k)) η ht
        rw [hbase] at hsq
        have hd0 : 0 ≤ dist o (rayFrom (p (φ k)) η t) := dist_nonneg
        nlinarith [sq_nonneg (dist o (p (φ k)))]
      have hchg := hbus_change (p (φ k)) o η o
      rw [hbus_self o η] at hchg
      linarith
    have hbus_ray : ∀ t : ℝ, 0 ≤ t → busemann o η (rayFrom o ζ t) ≤ 0 := by
      intro t ht
      have hseg_le : ∀ k : ℕ, busemann o η (segPoint o (p (φ k)) t) ≤ 0 := by
        intro k
        have hu := segPoint_frac_mem_Icc o (p (φ k)) t
        have hconv := hbus_convex o η hu (isPointAt_segPoint o (p (φ k)) t)
        rw [hbus_self o η, mul_zero, zero_add] at hconv
        exact hconv.trans (mul_nonpos_of_nonneg_of_nonpos hu.1 (hbus_pk k))
      have hseg_tend := tendsto_segPoint_rayFrom_of_tendsto_inr hζ ht
      have hbus_k_tend : Tendsto (fun k => busemann o η (segPoint o (p (φ k)) t)) atTop
          (𝓝 (busemann o η (rayFrom o ζ t))) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [Metric.tendsto_nhds.mp hseg_tend ε hε] with k hk
        rw [Real.dist_eq]
        exact (hbus_lip o η _ _).trans_lt hk
      exact le_of_tendsto' hbus_k_tend hseg_le
    have hslope_le : -Real.cos (angDist o η ζ) ≤ 0 := by
      refine le_of_tendsto (hbus_slope o η ζ) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact div_nonpos_of_nonpos_of_nonneg (hbus_ray t ht.le) ht.le
    have hcos_nonneg : 0 ≤ Real.cos (angDist o ζ η) := by
      rw [angDist_symm o ζ η]
      linarith
    by_contra hgt
    have hgt' : Real.pi / 2 < angDist o ζ η := lt_of_not_ge hgt
    have hle_pi : angDist o ζ η ≤ Real.pi := angDist_le_pi o ζ η
    have hcos_neg : Real.cos (angDist o ζ η) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hgt' (by linarith [Real.pi_pos])
    linarith
  have hZ_ne : Z.Nonempty := ⟨ζ, hζZ⟩
  have hZstar_ne : Zstar.Nonempty := ⟨ζ, hζ_star⟩
  have hZ_sub_V : Z ⊆ idealBoundary V := by
    intro α hα
    obtain ⟨r, hr, hmk⟩ := Set.mem_iInter.mp hα 0
    exact ⟨r, fun t ht => hC_sub 0 (hr t ht), hmk⟩
  have hZstar_sub_V : Zstar ⊆ idealBoundary V := fun _ hα => hZ_sub_V hα.1
  have hZstar_eq : Zstar =
      Z ∩ ⋂ (η : Z), (fun α : VisualBoundary X => angDist o α η.1) ⁻¹' Set.Iic (Real.pi / 2) := by
    ext α
    exact ⟨fun ⟨hα, h⟩ => ⟨hα, Set.mem_iInter.mpr fun ⟨η, hη⟩ => h η hη⟩,
      fun ⟨hα, h⟩ => ⟨hα, fun η hη => Set.mem_iInter.mp h ⟨η, hη⟩⟩⟩
  have hZstar_closed : @IsClosed _ (visualBoundaryTopology o) Zstar := by
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
    have hZ_closed : IsClosed Z :=
      isClosed_iInter fun n => isClosed_idealBoundary o (hC_ne n) (hC_closed n) (hC_conv n)
    rw [hZstar_eq]
    exact hZ_closed.inter (isClosed_iInter fun η =>
      (lowerSemicontinuous_angDist_left o η.1).isClosed_preimage (Real.pi / 2))
  have hZstar_comp : IsTitsComplete o Zstar :=
    titsComplete_of_visualClosed_of_BH99 o hBH99 hZstar_closed
  have hZstar_piconv : IsPiConvex o Zstar := by
    have hZ_piconv : IsPiConvex o Z :=
      piConvex_iInter_of_BH99 o hBH99 fun n =>
        hBH99.piConvex_idealBoundary (C n) (hC_closed n) (hC_conv n)
    rw [hZstar_eq]
    exact piConvex_inter_of_BH99 o hBH99 hZ_piconv
      (piConvex_iInter_of_BH99 o hBH99 fun η => hBH99.piConvex_closedTitsBall_halfPi η.1)
  have hZstar_diam : ∀ α ∈ Zstar, ∀ β ∈ Zstar,
      titsDist o α β ≤ ENNReal.ofReal (Real.pi / 2) := by
    intro α hα β hβ
    have hang_le : angDist o α β ≤ Real.pi / 2 := hα.2 β hβ.1
    have hang_lt : angDist o α β < Real.pi := by linarith [Real.pi_pos]
    rw [hBH99.titsDist_eq_angDist_of_lt_pi α β hang_lt]
    exact ENNReal.ofReal_le_ofReal hang_le
  obtain ⟨c, ⟨hc_mem, hc_min⟩, hc_uniq⟩ :=
    hJung.existsUnique_circumcenter hV_closed hV_conv hV_dim
      Zstar hZstar_ne hZstar_sub_V hZstar_comp hZstar_piconv hZstar_diam
  refine ⟨hZ_ne, hZstar_ne, c, hc_mem, hZstar_sub_V hc_mem, fun g hgZ => ?_⟩
  have hgZ_inv : ∀ ξ, ξ ∈ Z ↔ isoActBoundary g⁻¹ ξ ∈ Z := by
    intro ξ
    have h1 := hgZ (isoActBoundary g⁻¹ ξ)
    rw [isoActBoundary_apply_inv] at h1
    exact h1.symm
  have hZstar_map : ∀ (e : X ≃ᵢ X), (∀ ξ, ξ ∈ Z ↔ isoActBoundary e ξ ∈ Z) →
      (∀ ξ, ξ ∈ Z ↔ isoActBoundary e⁻¹ ξ ∈ Z) →
      ∀ α ∈ Zstar, isoActBoundary e α ∈ Zstar := by
    intro e he he_inv α hα
    refine ⟨(he α).mp hα.1, fun η hη => ?_⟩
    have hη' : isoActBoundary e⁻¹ η ∈ Z := (he_inv η).mp hη
    calc angDist o (isoActBoundary e α) η
        = angDist o (isoActBoundary e α) (isoActBoundary e (isoActBoundary e⁻¹ η)) := by
          rw [isoActBoundary_apply_inv]
      _ = angDist o α (isoActBoundary e⁻¹ η) := angDist_isoAct o e α _
      _ ≤ Real.pi / 2 := hα.2 _ hη'
  have hg_star : ∀ α ∈ Zstar, isoActBoundary g α ∈ Zstar :=
    hZstar_map g hgZ hgZ_inv
  have hginv_star : ∀ α ∈ Zstar, isoActBoundary g⁻¹ α ∈ Zstar :=
    hZstar_map g⁻¹ hgZ_inv (by simpa only [inv_inv] using hgZ)
  refine hc_uniq (isoActBoundary g c) ⟨hg_star c hc_mem, fun x hx r hxr z hz => ?_⟩
  have hx' : isoActBoundary g⁻¹ x ∈ Zstar := hginv_star x hx
  have hz' : isoActBoundary g⁻¹ z ∈ Zstar := hginv_star z hz
  have hx'_le : ∀ w ∈ Zstar, angDist o (isoActBoundary g⁻¹ x) w ≤ r := by
    intro w hw
    calc angDist o (isoActBoundary g⁻¹ x) w
        = angDist o (isoActBoundary g (isoActBoundary g⁻¹ x)) (isoActBoundary g w) :=
          (angDist_isoAct o g _ w).symm
      _ = angDist o x (isoActBoundary g w) := by rw [isoActBoundary_apply_inv]
      _ ≤ r := hxr _ (hg_star w hw)
  calc angDist o (isoActBoundary g c) z
      = angDist o (isoActBoundary g c) (isoActBoundary g (isoActBoundary g⁻¹ z)) := by
        rw [isoActBoundary_apply_inv]
    _ = angDist o c (isoActBoundary g⁻¹ z) := angDist_isoAct o g c _
    _ ≤ r := hc_min _ hx' r hx'_le _ hz'

/-- **Lemma 3.3** (Bounded-below convex `μ`-harmonic functions on a minimal carrier are constant):
Let `V` be a minimal carrier with `o ∈ V`, `HasFiniteGeomTitsDim o V`, and no `H`-fixed point in
`idealBoundary V`. Any continuous, geodesically convex, bounded-below, `μ`-harmonic function
`F : X → ℝ` on `V` is constant on `V`. -/
theorem const_of_convex_harmonic {X H : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] [Group H] (ρ : H →* (X ≃ᵢ X)) (μ : SymmetricFinSuppGenProb H)
    {V : Set X} {o : X} (ho : o ∈ V)
    (hV_min : IsMinimalCarrier ρ V)
    (hV_dim : HasFiniteGeomTitsDim o V)
    (hV_nofix : ∀ ξ ∈ idealBoundary V, ∃ h : H, isoActBoundary (ρ h) ξ ≠ ξ)
    (hBH99 : BH99TitsCAT1Input o) (hJung : MCF26JungCenterInput o V)
    (F : X → ℝ)
    (hF_cont : ContinuousOn F V)
    (hF_conv : ∀ x ∈ V, ∀ y ∈ V, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ b : X, IsPointAt x y u b →
      F b ≤ (1 - u) * F x + u * F y)
    (hF_bdd : ∃ m : ℝ, ∀ x ∈ V, m ≤ F x)
    (hF_harm : ∀ x ∈ V, ∑ h ∈ μ.support, μ.prob h * F (ρ h x) = F x)
    -- Busemann helper properties (supplied from `Busemann.lean` at call site):
    (hbus_tendsto : ∀ (p : X) (ξ : VisualBoundary X) (x : X),
      Tendsto (fun t : ℝ => dist x (rayFrom p ξ t) - t) atTop (𝓝 (busemann p ξ x)))
    (hbus_change : ∀ (p q : X) (ξ : VisualBoundary X) (x : X),
      busemann p ξ x = busemann q ξ x - busemann q ξ p)
    (hbus_self : ∀ (p : X) (ξ : VisualBoundary X), busemann p ξ p = 0)
    (hbus_convex : ∀ (p : X) (ξ : VisualBoundary X) {x y b : X} {u : ℝ},
      u ∈ Set.Icc (0 : ℝ) 1 → IsPointAt x y u b →
      busemann p ξ b ≤ (1 - u) * busemann p ξ x + u * busemann p ξ y)
    (hbus_lip : ∀ (p : X) (ξ : VisualBoundary X) (x y : X),
      |busemann p ξ x - busemann p ξ y| ≤ dist x y)
    (hbus_slope : ∀ (p : X) (ξ η : VisualBoundary X),
      Tendsto (fun t : ℝ => busemann p ξ (rayFrom p η t) / t) atTop
        (𝓝 (-Real.cos (angDist p ξ η)))) :
    ∀ x ∈ V, F x = F o := by
  obtain ⟨_, hV_closed, hV_conv, hV_inv, hV_minimal⟩ := hV_min
  let m₀ : ℝ := sInf (F '' V)
  have hFV_ne : (F '' V).Nonempty := ⟨F o, Set.mem_image_of_mem F ho⟩
  obtain ⟨m_lb, hm_lb⟩ := hF_bdd
  have hFV_bdd : BddBelow (F '' V) := ⟨m_lb, by rintro _ ⟨x, hx, rfl⟩; exact hm_lb x hx⟩
  have hm₀_le : ∀ x ∈ V, m₀ ≤ F x := fun x hx => csInf_le hFV_bdd (Set.mem_image_of_mem F hx)
  have hharm_le : ∀ y ∈ V, ∀ h ∈ μ.support, μ.prob h * (F (ρ h y) - m₀) ≤ F y - m₀ := by
    intro y hy h hh
    have hsum : ∑ g ∈ μ.support, μ.prob g * (F (ρ g y) - m₀) = F y - m₀ := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, hF_harm y hy, ← Finset.sum_mul, μ.sum_eq_one, one_mul]
    rw [← hsum]
    exact Finset.single_le_sum
      (fun g _ => mul_nonneg (μ.prob_nonneg g) (sub_nonneg.mpr (hm₀_le (ρ g y) (hV_inv g y hy))))
      hh
  let W : ℕ → Set X := fun n => {x ∈ V | F x ≤ m₀ + 1 / ((n : ℝ) + 1)}
  have hW_sub : ∀ n, W n ⊆ V := fun _ _ hx => hx.1
  have hW_ne : ∀ n, (W n).Nonempty := by
    intro n
    have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) :=
      one_div_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hFV_ne (lt_add_of_pos_right m₀ hn_pos)
    exact ⟨x, hx, hlt.le⟩
  have hW_closed : ∀ n, IsClosed (W n) := fun n =>
    hF_cont.preimage_isClosed_of_isClosed hV_closed isClosed_Iic
  have hW_conv : ∀ n, IsGeodConvex (W n) := by
    intro n x hx y hy u hu b hb
    refine ⟨hV_conv x hx.1 y hy.1 u hu b hb, ?_⟩
    have hFb := hF_conv x hx.1 y hy.1 u hu b hb
    nlinarith [hu.1, hu.2, hx.2, hy.2]
  have hW_anti : Antitone W := by
    intro m n hmn x hx
    refine ⟨hx.1, hx.2.trans ?_⟩
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    linarith [div_le_div_of_nonneg_left zero_le_one hm_pos hmn']
  by_cases hW_inter : (⋂ n, W n).Nonempty
  · let V₀ : Set X := ⋂ n, W n
    have hV₀_sub : V₀ ⊆ V := (Set.iInter_subset W 0).trans (hW_sub 0)
    have hV₀_closed : IsClosed V₀ := isClosed_iInter hW_closed
    have hV₀_conv : IsGeodConvex V₀ :=
      fun x hx y hy u hu b hb => Set.mem_iInter.mpr fun n =>
        hW_conv n x (Set.mem_iInter.mp hx n) y (Set.mem_iInter.mp hy n) u hu b hb
    have hV₀_eq : ∀ x, x ∈ V₀ ↔ x ∈ V ∧ F x = m₀ := by
      intro x
      refine ⟨fun hx => ?_, fun ⟨hxV, hFx⟩ => Set.mem_iInter.mpr fun n => ⟨hxV, ?_⟩⟩
      · have hxV : x ∈ V := hV₀_sub hx
        refine ⟨hxV, ?_⟩
        by_contra hne
        have hlt : m₀ < F x := lt_of_le_of_ne (hm₀_le x hxV) (Ne.symm hne)
        have hpos : 0 < F x - m₀ := sub_pos.mpr hlt
        let n : ℕ := ⌈1 / (F x - m₀)⌉₊
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hceil : 1 / (F x - m₀) < (n : ℝ) + 1 :=
          lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
        have hmul : 1 < ((n : ℝ) + 1) * (F x - m₀) := (div_lt_iff₀ hpos).mp hceil
        have hdiv : 1 / ((n : ℝ) + 1) < F x - m₀ := (div_lt_iff₀' hn_pos).mpr hmul
        have hxn : F x ≤ m₀ + 1 / ((n : ℝ) + 1) := (Set.mem_iInter.mp hx n).2
        linarith
      · have hn_nonneg : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_nonneg.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
    have hV₀_supp : ∀ h ∈ μ.support, ∀ v ∈ V₀, ρ h v ∈ V₀ := by
      intro h hh v hv
      obtain ⟨hvV, hFv⟩ := (hV₀_eq v).mp hv
      have hp_pos : 0 < μ.prob h := (μ.mem_support_iff h).mp hh
      have hhvV : ρ h v ∈ V := hV_inv h v hvV
      have hle₁ : m₀ ≤ F (ρ h v) := hm₀_le (ρ h v) hhvV
      have hle₂ : μ.prob h * (F (ρ h v) - m₀) ≤ F v - m₀ := hharm_le v hvV h hh
      rw [hFv, sub_self] at hle₂
      exact (hV₀_eq (ρ h v)).mpr ⟨hhvV, by nlinarith⟩
    have hV₀_inv : ∀ g : H, ∀ v ∈ V₀, ρ g v ∈ V₀ :=
      μ.induction
        (fun v hv => by simpa only [map_one, IsometryEquiv.coe_one, id_eq] using hv)
        (fun g₁ g₂ hg₁ hg₂ v hv => by
          rw [map_mul, IsometryEquiv.mul_apply]
          exact hg₁ _ (hg₂ v hv))
        hV₀_supp
    have hV₀_eq_V : V₀ = V := hV_minimal V₀ hV₀_sub hW_inter hV₀_closed hV₀_conv hV₀_inv
    have hFo : F o = m₀ := ((hV₀_eq o).mp (hV₀_eq_V.symm ▸ ho)).2
    intro x hx
    rw [((hV₀_eq x).mp (hV₀_eq_V.symm ▸ hx)).2, hFo]
  · exfalso
    have hW_empty : (⋂ n, W n) = ∅ := Set.not_nonempty_iff_eq_empty.mp hW_inter
    let Z : Set (VisualBoundary X) := ⋂ n, idealBoundary (W n)
    have hZ_supp : ∀ h ∈ μ.support, ∀ η ∈ Z, isoActBoundary (ρ h) η ∈ Z := by
      intro h hh η hη
      have hp_pos : 0 < μ.prob h := (μ.mem_support_iff h).mp hh
      refine Set.mem_iInter.mpr fun k => ?_
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      let n : ℕ := ⌈((k : ℝ) + 1) / μ.prob h⌉₊
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hn_div : 1 / ((n : ℝ) + 1) ≤ μ.prob h / ((k : ℝ) + 1) := by
        have hceil : ((k : ℝ) + 1) / μ.prob h ≤ (n : ℝ) + 1 :=
          (Nat.le_ceil _).trans (by linarith)
        have hmul : (k : ℝ) + 1 ≤ ((n : ℝ) + 1) * μ.prob h := (div_le_iff₀ hp_pos).mp hceil
        rw [div_le_div_iff₀ hn_pos hk_pos]
        linarith
      obtain ⟨r, hr, hmk⟩ := Set.mem_iInter.mp hη n
      refine ⟨GeodesicRay.mapIso (ρ h) r, fun t ht => ?_, by rw [← hmk]; rfl⟩
      have hrt : r.toFun t ∈ W n := hr t ht
      refine ⟨hV_inv h _ hrt.1, ?_⟩
      change F (ρ h (r.toFun t)) ≤ m₀ + 1 / ((k : ℝ) + 1)
      have h₁ := hharm_le (r.toFun t) hrt.1 h hh
      have h₂ : F (r.toFun t) - m₀ ≤ 1 / ((n : ℝ) + 1) := by linarith [hrt.2]
      have h₃ : μ.prob h * (F (ρ h (r.toFun t)) - m₀) ≤ μ.prob h * (1 / ((k : ℝ) + 1)) :=
        (h₁.trans (h₂.trans hn_div)).trans_eq (div_eq_mul_one_div (μ.prob h) ((k : ℝ) + 1))
      have h₄ : F (ρ h (r.toFun t)) - m₀ ≤ 1 / ((k : ℝ) + 1) :=
        le_of_mul_le_mul_left h₃ hp_pos
      linarith
    have hZ_inv : ∀ g : H, ∀ η ∈ Z, isoActBoundary (ρ g) η ∈ Z :=
      μ.induction
        (fun η hη => by simpa only [map_one, isoActBoundary_one] using hη)
        (fun g₁ g₂ hg₁ hg₂ η hη => by
          rw [map_mul, isoActBoundary_mul]
          exact hg₁ _ (hg₂ η hη))
        hZ_supp
    have hZ_iff : ∀ g : H, ∀ ξ : VisualBoundary X, ξ ∈ Z ↔ isoActBoundary (ρ g) ξ ∈ Z := by
      intro g ξ
      refine ⟨hZ_inv g ξ, fun hξ => ?_⟩
      have hinv := hZ_inv g⁻¹ _ hξ
      rwa [map_inv, isoActBoundary_inv_apply] at hinv
    obtain ⟨_, _, c, _, hcV, hc_fix⟩ :=
      decreasing_sublevel_center ho hV_closed hV_conv hV_dim hBH99 hJung
        W hW_sub hW_ne hW_closed hW_conv hW_anti hW_empty
        hbus_tendsto hbus_change hbus_self hbus_convex hbus_lip hbus_slope
    obtain ⟨h, hne⟩ := hV_nofix c hcV
    exact hne (hc_fix (ρ h) (hZ_iff h))

end CatZeroRigidity
