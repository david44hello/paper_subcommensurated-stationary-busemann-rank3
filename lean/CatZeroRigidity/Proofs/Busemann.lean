-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CatZeroRigidity.Proofs.Boundary

/-!
# Normalized Busemann functions and moving-sequence π-convergence in proper CAT(0) spaces

Proves from Lean's three standard axioms only (using `CatZeroRigidity.Proofs.Bridge` and
`CatZeroRigidity.Proofs.Boundary`):
- Existence of the Busemann limit `b_{ξ,o}(x) = lim_{t → ∞} (d(x, r_{o,ξ}(t)) - t)`,
- Normalization `b_{ξ,o}(o) = 0`, bound `|b_{ξ,o}(x)| ≤ d(o, x)`, and 1-Lipschitzness,
- Convexity of `b_{ξ,o}` along CN geodesics,
- Basepoint change, cocycle identity, and value `-t` along the ray `r_{o,ξ}(t)`,
- Visual continuity of `ξ ↦ b_{ξ,o}(x)` and joint continuity on `∂X × X`,
- Asymptotic ray slope `lim_{t → ∞} b_{ξ,o}(r_{p,η}(t)) / t = -cos ∠_T(ξ, η)`,
- Direct proof of moving-sequence `π`-convergence (`∠_T(x, v) ≤ π - ∠_T(x', u)`).
-/

@[expose] public section

namespace CatZeroRigidity

open Set Filter Topology
open scoped Classical

/-- For `0 ≤ s ≤ t`, `d(x, r_{o,ξ}(t)) - t ≤ d(x, r_{o,ξ}(s)) - s`. -/
theorem busemann_expr_antitone {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (ξ : VisualBoundary X) (x : X) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    dist x (rayFrom o ξ t) - t ≤ dist x (rayFrom o ξ s) - s := by
  have ht : 0 ≤ t := hs.trans hst
  have htri := dist_triangle x (rayFrom o ξ s) (rayFrom o ξ t)
  rw [rayFrom_isometric o ξ hs ht, abs_of_nonpos (sub_nonpos.mpr hst)] at htri
  linarith

/-- For `0 ≤ t`, `|d(x, r_{o,ξ}(t)) - t| ≤ d(o, x)`. -/
theorem abs_busemann_expr_le {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (ξ : VisualBoundary X) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    |dist x (rayFrom o ξ t) - t| ≤ dist o x := by
  have h1 := dist_triangle x o (rayFrom o ξ t)
  have h2 := dist_triangle o x (rayFrom o ξ t)
  rw [dist_comm x o, dist_base_rayFrom o ξ ht] at h1
  rw [dist_base_rayFrom o ξ ht] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Genuine convergence of the Busemann limit in a proper complete CAT(0) space. -/
theorem tendsto_busemann {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (ξ : VisualBoundary X) (x : X) :
    Tendsto (fun t : ℝ => dist x (rayFrom o ξ t) - t) atTop (𝓝 (busemann o ξ x)) := by
  let f : ℝ → ℝ := fun t => dist x (rayFrom o ξ t) - t
  let g : ℝ → ℝ := fun t => f (max 0 t)
  have hanti : Antitone g := fun s t hst =>
    busemann_expr_antitone o ξ x (le_max_left 0 s) (max_le_max_left 0 hst)
  have hbdd : BddBelow (Set.range g) :=
    ⟨-dist o x, by
      rintro _ ⟨t, rfl⟩
      have h := abs_le.mp (abs_busemann_expr_le o ξ x (le_max_left 0 t))
      linarith⟩
  have hg : Tendsto g atTop (𝓝 (⨅ t : ℝ, g t)) := tendsto_atTop_ciInf hanti hbdd
  have hgf : g =ᶠ[atTop] f :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht => by
      dsimp only [g, f]
      rw [max_eq_right ht]
  have hf : Tendsto f atTop (𝓝 (⨅ t : ℝ, g t)) := hg.congr' hgf
  rwa [busemann, hf.limUnder_eq]

/-- Normalization `b_{ξ,o}(o) = 0`. -/
theorem busemann_self {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (ξ : VisualBoundary X) : busemann o ξ o = 0 := by
  have h0 : Tendsto (fun t : ℝ => dist o (rayFrom o ξ t) - t) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' <|
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht => by
        change 0 = dist o (rayFrom o ξ t) - t
        rw [dist_base_rayFrom o ξ ht, sub_self]
  exact tendsto_nhds_unique (tendsto_busemann o ξ o) h0

/-- Bound `|b_{ξ,o}(x)| ≤ d(o, x)`. -/
theorem abs_busemann_le {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (ξ : VisualBoundary X) (x : X) : |busemann o ξ x| ≤ dist o x := by
  exact le_of_tendsto (tendsto_busemann o ξ x).abs
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht => abs_busemann_expr_le o ξ x ht)

/-- 1-Lipschitz property `|b_{ξ,o}(x) - b_{ξ,o}(y)| ≤ d(x, y)`. -/
theorem abs_busemann_sub_le {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (ξ : VisualBoundary X) (x y : X) :
    |busemann o ξ x - busemann o ξ y| ≤ dist x y := by
  refine le_of_tendsto' (((tendsto_busemann o ξ x).sub (tendsto_busemann o ξ y)).abs) fun t => ?_
  have h : (dist x (rayFrom o ξ t) - t) - (dist y (rayFrom o ξ t) - t) =
      dist x (rayFrom o ξ t) - dist y (rayFrom o ξ t) := by ring
  rw [h]
  exact abs_dist_sub_le x y (rayFrom o ξ t)

/-- Convexity of `b_{ξ,o}` along CN geodesic interpolation points. -/
theorem busemann_convex {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (ξ : VisualBoundary X) {x y b : X} {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hb : IsPointAt x y u b) :
    busemann o ξ b ≤ (1 - u) * busemann o ξ x + u * busemann o ξ y := by
  have hu0 : 0 ≤ u := hu.1
  have hu1 : u ≤ 1 := hu.2
  have hdist_conv : ∀ z : X, dist z b ≤ (1 - u) * dist z x + u * dist z y := by
    intro z
    have hcn := hb z
    have h1 : 0 ≤ dist x y - (dist z x - dist z y) := by
      have htri := dist_triangle z y x
      rw [dist_comm y x] at htri
      linarith
    have h2 : 0 ≤ dist x y + (dist z x - dist z y) := by
      linarith [dist_triangle z x y]
    have hu_nn : 0 ≤ u * (1 - u) := mul_nonneg hu0 (sub_nonneg.mpr hu1)
    have hdiff : 0 ≤ u * (1 - u) * (dist x y - (dist z x - dist z y)) *
        (dist x y + (dist z x - dist z y)) :=
      mul_nonneg (mul_nonneg hu_nn h1) h2
    have hid : ((1 - u) * dist z x + u * dist z y) ^ 2 -
        ((1 - u) * dist z x ^ 2 + u * dist z y ^ 2 - u * (1 - u) * dist x y ^ 2) =
        u * (1 - u) * (dist x y - (dist z x - dist z y)) *
          (dist x y + (dist z x - dist z y)) := by ring
    have hsq : dist z b ^ 2 ≤ ((1 - u) * dist z x + u * dist z y) ^ 2 := by
      linarith
    have hrhs_nn : 0 ≤ (1 - u) * dist z x + u * dist z y :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hu1) dist_nonneg) (mul_nonneg hu0 dist_nonneg)
    exact le_of_sq_le_sq hsq hrhs_nn
  refine le_of_tendsto_of_tendsto' (tendsto_busemann o ξ b)
    (((tendsto_busemann o ξ x).const_mul (1 - u)).add ((tendsto_busemann o ξ y).const_mul u))
    fun t => ?_
  have hz := hdist_conv (rayFrom o ξ t)
  rw [dist_comm (rayFrom o ξ t) b, dist_comm (rayFrom o ξ t) x,
    dist_comm (rayFrom o ξ t) y] at hz
  have hring : (1 - u) * (dist x (rayFrom o ξ t) - t) + u * (dist y (rayFrom o ξ t) - t) =
      (1 - u) * dist x (rayFrom o ξ t) + u * dist y (rayFrom o ξ t) - t := by ring
  rw [hring]
  linarith

/-- Value of `b_{ξ,o}` along the ray `rayFrom o ξ`: `b_{ξ,o}(r_{o,ξ}(t)) = -t` for `t ≥ 0`. -/
theorem busemann_rayFrom_self {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (ξ : VisualBoundary X) {t : ℝ} (ht : 0 ≤ t) :
    busemann o ξ (rayFrom o ξ t) = -t := by
  have h : Tendsto (fun s : ℝ => dist (rayFrom o ξ t) (rayFrom o ξ s) - s) atTop (𝓝 (-t)) :=
    tendsto_const_nhds.congr' <|
      (eventually_ge_atTop t).mono fun s hts => by
        change -t = dist (rayFrom o ξ t) (rayFrom o ξ s) - s
        rw [rayFrom_isometric o ξ ht (ht.trans hts), abs_of_nonpos (sub_nonpos.mpr hts)]
        ring
  exact tendsto_nhds_unique (tendsto_busemann o ξ (rayFrom o ξ t)) h

private theorem isPointAt_rayFrom {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (ξ : VisualBoundary X) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) :
    IsPointAt o (rayFrom o ξ t) (s / t) (rayFrom o ξ s) := by
  letI : Cslib.CompleteCAT0Space X := toCslibCAT0
  have hu0 : 0 ≤ s / t := div_nonneg hs ht.le
  have hu1 : s / t ≤ 1 := (div_le_one ht).mpr hst
  refine isPointAt_iff_cslib.mpr (Cslib.CAT0.isPointAt_of_dist hu0 hu1 ?_ ?_)
  · rw [dist_base_rayFrom o ξ hs, dist_base_rayFrom o ξ ht.le, div_mul_cancel₀ _ ht.ne']
  · rw [rayFrom_isometric o ξ hs ht.le, abs_of_nonpos (sub_nonpos.mpr hst),
      dist_base_rayFrom o ξ ht.le, sub_mul, one_mul, div_mul_cancel₀ _ ht.ne']
    ring

private theorem dist_rayFrom_sq_le_busemann
    {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o p : X) (ξ : VisualBoundary X) (x : X) {s : ℝ} (hs : 0 < s) :
    busemann o ξ x - busemann o ξ p ≤ dist x (rayFrom p ξ s) - s ∧
      dist x (rayFrom p ξ s) ^ 2 ≤
        dist x p ^ 2 + 2 * s * (busemann o ξ x - busemann o ξ p) + s ^ 2 := by
  letI : Cslib.CompleteCAT0Space X := toCslibCAT0
  let r_o : ℝ → X := rayFrom o ξ
  let r_p : ℝ → X := rayFrom p ξ
  let D : ℝ → ℝ := fun T => dist p (r_o T)
  let y : ℝ → X := fun T => segPoint p (r_o T) s
  have hD_atTop : Tendsto D atTop atTop := by
    refine Filter.tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (max (0 : ℝ) (b + dist o p))] with T hT
    have hT0 : 0 ≤ T := (le_max_left _ _).trans hT
    have hbT : b + dist o p ≤ T := (le_max_right _ _).trans hT
    have htri := dist_triangle o p (r_o T)
    rw [dist_base_rayFrom o ξ hT0] at htri
    dsimp only [D]
    linarith
  let T₀ : ℝ := s + dist o p + 1
  have hT₀_props : ∀ {T : ℝ}, T₀ ≤ T → 0 < T ∧ s ≤ D T ∧ 0 < D T := by
    intro T hT
    have hdn : 0 ≤ dist o p := dist_nonneg
    have hT_pos : 0 < T := by dsimp only [T₀] at hT; linarith
    have htri := dist_triangle o p (r_o T)
    rw [dist_base_rayFrom o ξ hT_pos.le] at htri
    dsimp only [T₀, D] at hT ⊢
    exact ⟨hT_pos, by linarith, by linarith⟩
  have hy_pt : ∀ {T : ℝ}, T₀ ≤ T → IsPointAt p (r_o T) (s / D T) (y T) := by
    intro T hT
    obtain ⟨_, hsDT, hDT_pos⟩ := hT₀_props hT
    have hu0 : 0 ≤ s / D T := div_nonneg hs.le hDT_pos.le
    have hu1 : s / D T ≤ 1 := (div_le_one hDT_pos).mpr hsDT
    have hseg := isPointAt_segPoint p (r_o T) s
    change IsPointAt p (r_o T) (if D T = 0 then 0 else min 1 (max 0 (s / D T))) (y T) at hseg
    rwa [if_neg hDT_pos.ne', max_eq_right hu0, min_eq_right hu1] at hseg
  have hy_tendsto : Tendsto y atTop (𝓝 (r_p s)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hmaj : Tendsto (fun T : ℝ => (s / D T) * dist o p + |s * ((T - D T) / D T)|)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ => (s / D T) * dist o p) atTop (𝓝 0) := by
        simpa using (hD_atTop.const_div_atTop s).mul_const (dist o p)
      have hsub_div : Tendsto (fun T : ℝ => (T - D T) / D T) atTop (𝓝 0) :=
        tendsto_bdd_div_atTop_nhds_zero (b := -dist o p) (B := dist o p)
          ((eventually_ge_atTop (0 : ℝ)).mono fun T hT => by
            have h := abs_le.mp (abs_busemann_expr_le o ξ p hT)
            dsimp only [D, r_o]
            linarith)
          ((eventually_ge_atTop (0 : ℝ)).mono fun T hT => by
            have h := abs_le.mp (abs_busemann_expr_le o ξ p hT)
            dsimp only [D, r_o]
            linarith)
          hD_atTop
      have h2 : Tendsto (fun T : ℝ => |s * ((T - D T) / D T)|) atTop (𝓝 0) := by
        simpa using (hsub_div.const_mul s).abs
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
      (Eventually.of_forall fun _ => dist_nonneg)
      ((eventually_ge_atTop T₀).mono fun T hT => ?_)
    obtain ⟨hT_pos, hsDT, hDT_pos⟩ := hT₀_props hT
    let u : ℝ := s / D T
    have hu0 : 0 ≤ u := div_nonneg hs.le hDT_pos.le
    have hu1 : u ≤ 1 := (div_le_one hDT_pos).mpr hsDT
    have hy_eq : y T = Cslib.CAT0.geod p (r_o T) u :=
      IsPointAt.unique ⟨hu0, hu1⟩ (hy_pt hT)
        (isPointAt_iff_cslib.mpr (Cslib.CAT0.isPointAt_geod p (r_o T) hu0 hu1))
    have huT0 : 0 ≤ u * T := mul_nonneg hu0 hT_pos.le
    have huT1 : u * T ≤ T := mul_le_of_le_one_left hT_pos.le hu1
    have hrp_pt : IsPointAt p (r_p T) u (r_p (u * T)) := by
      have hpt := isPointAt_rayFrom p ξ huT0 huT1 hT_pos
      rwa [mul_div_cancel_right₀ u hT_pos.ne'] at hpt
    have hrp_eq : r_p (u * T) = Cslib.CAT0.geod p (r_p T) u :=
      IsPointAt.unique ⟨hu0, hu1⟩ hrp_pt
        (isPointAt_iff_cslib.mpr (Cslib.CAT0.isPointAt_geod p (r_p T) hu0 hu1))
    have hgeod_le : dist (y T) (r_p (u * T)) ≤ (s / D T) * dist o p := by
      rw [hy_eq, hrp_eq]
      exact (Cslib.CAT0.dist_geod_geod_le p (r_o T) (r_p T) hu0 hu1).trans
        (mul_le_mul_of_nonneg_left (dist_rayFrom_rayFrom_le o p ξ hT_pos.le) hu0)
    have hiso : dist (r_p (u * T)) (r_p s) = |s * ((T - D T) / D T)| := by
      rw [rayFrom_isometric p ξ huT0 hs.le]
      congr 1
      dsimp only [u]
      rw [sub_div, div_self hDT_pos.ne']
      ring
    exact (dist_triangle (y T) (r_p (u * T)) (r_p s)).trans (by rw [hiso]; linarith)
  have hy_dist : Tendsto (fun T : ℝ => dist x (y T)) atTop (𝓝 (dist x (r_p s))) :=
    ((continuous_const.dist continuous_id).tendsto (r_p s)).comp hy_tendsto
  refine ⟨?_, ?_⟩
  · refine le_of_tendsto_of_tendsto
      ((tendsto_busemann o ξ x).sub (tendsto_busemann o ξ p))
      (hy_dist.sub tendsto_const_nhds)
      ((eventually_ge_atTop T₀).mono fun T hT => ?_)
    obtain ⟨_, hsDT, hDT_pos⟩ := hT₀_props hT
    have hu0 : 0 ≤ s / D T := div_nonneg hs.le hDT_pos.le
    have hu1 : s / D T ≤ 1 := (div_le_one hDT_pos).mpr hsDT
    have hright : dist (y T) (r_o T) = D T - s := by
      rw [(isPointAt_iff_cslib.mp (hy_pt hT)).dist_right hu0 hu1]
      dsimp only [D]
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hDT_pos.ne']
    have htri := dist_triangle x (y T) (r_o T)
    rw [hright] at htri
    dsimp only [D, r_o] at htri ⊢
    linarith
  · have hlim1 : Tendsto (fun T : ℝ => (1 - s / D T) * dist x p ^ 2)
        atTop (𝓝 ((1 - 0) * dist x p ^ 2)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hD_atTop.const_div_atTop s)).mul_const
        (dist x p ^ 2)
    have hlim2 : Tendsto
        (fun T : ℝ => s * ((dist x (r_o T) - T) - (D T - T)))
        atTop (𝓝 (s * (busemann o ξ x - busemann o ξ p))) :=
      ((tendsto_busemann o ξ x).sub (tendsto_busemann o ξ p)).const_mul s
    have hlim3 : Tendsto
        (fun T : ℝ => 2 + (dist x (r_o T) - D T) / D T)
        atTop (𝓝 (2 + 0)) :=
      (tendsto_const_nhds (x := (2 : ℝ))).add <|
        tendsto_bdd_div_atTop_nhds_zero (b := -dist x p) (B := dist x p)
          (Eventually.of_forall fun T => by
            have h := abs_le.mp (abs_dist_sub_le x p (r_o T))
            dsimp only [D]
            linarith)
          (Eventually.of_forall fun T => by
            have h := abs_le.mp (abs_dist_sub_le x p (r_o T))
            dsimp only [D]
            linarith)
          hD_atTop
    have hrhs_tendsto : Tendsto
        (fun T : ℝ =>
          (1 - s / D T) * dist x p ^ 2 +
            s * ((dist x (r_o T) - T) - (D T - T)) *
              (2 + (dist x (r_o T) - D T) / D T) + s ^ 2)
        atTop
        (𝓝 (dist x p ^ 2 + 2 * s * (busemann o ξ x - busemann o ξ p) + s ^ 2)) := by
      have h := (hlim1.add (hlim2.mul hlim3)).add (tendsto_const_nhds (x := s ^ 2))
      have heq : (1 - (0 : ℝ)) * dist x p ^ 2 +
          s * (busemann o ξ x - busemann o ξ p) * (2 + 0) + s ^ 2 =
          dist x p ^ 2 + 2 * s * (busemann o ξ x - busemann o ξ p) + s ^ 2 := by ring
      rwa [heq] at h
    refine le_of_tendsto_of_tendsto (hy_dist.pow 2) hrhs_tendsto
      ((eventually_ge_atTop T₀).mono fun T hT => ?_)
    obtain ⟨_, _, hDT_pos⟩ := hT₀_props hT
    have hcn : dist x (y T) ^ 2 ≤
        (1 - s / D T) * dist x p ^ 2 + (s / D T) * dist x (r_o T) ^ 2 -
          (s / D T) * (1 - s / D T) * D T ^ 2 := hy_pt hT x
    have hinv : (D T)⁻¹ * D T = 1 := inv_mul_cancel₀ hDT_pos.ne'
    have hid : (1 - s / D T) * dist x p ^ 2 + (s / D T) * dist x (r_o T) ^ 2 -
        (s / D T) * (1 - s / D T) * D T ^ 2 =
        (1 - s / D T) * dist x p ^ 2 +
          s * ((dist x (r_o T) - T) - (D T - T)) *
            (2 + (dist x (r_o T) - D T) / D T) + s ^ 2 := by
      simp only [div_eq_mul_inv]
      calc (1 - s * (D T)⁻¹) * dist x p ^ 2 + s * (D T)⁻¹ * dist x (r_o T) ^ 2 -
            s * (D T)⁻¹ * (1 - s * (D T)⁻¹) * D T ^ 2
          = (1 - s * (D T)⁻¹) * dist x p ^ 2 + s * (D T)⁻¹ * dist x (r_o T) ^ 2 -
              s * ((D T)⁻¹ * D T) * D T + s ^ 2 * ((D T)⁻¹ * D T) ^ 2 := by ring
        _ = (1 - s * (D T)⁻¹) * dist x p ^ 2 + s * (D T)⁻¹ * dist x (r_o T) ^ 2 -
              s * 1 * D T + s ^ 2 * 1 ^ 2 := by rw [hinv]
        _ = (1 - s * (D T)⁻¹) * dist x p ^ 2 +
              (2 * s * dist x (r_o T) * ((D T)⁻¹ * D T - 1) -
                s * D T * ((D T)⁻¹ * D T - 1) +
                s * ((dist x (r_o T) - T) - (D T - T)) *
                  (2 + (dist x (r_o T) - D T) * (D T)⁻¹)) + s ^ 2 := by ring
        _ = (1 - s * (D T)⁻¹) * dist x p ^ 2 +
              s * ((dist x (r_o T) - T) - (D T - T)) *
                (2 + (dist x (r_o T) - D T) * (D T)⁻¹) + s ^ 2 := by
            rw [hinv]; ring
    rwa [hid] at hcn

private theorem busemann_change_basepoint_approx
    {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o p : X) (ξ : VisualBoundary X) (x : X) {s : ℝ} (hs : 0 < s) :
    busemann o ξ x - busemann o ξ p ≤ dist x (rayFrom p ξ s) - s ∧
      dist x (rayFrom p ξ s) - s ≤
        busemann o ξ x - busemann o ξ p + dist x p ^ 2 / (2 * s) := by
  obtain ⟨h1, h2⟩ := dist_rayFrom_sq_le_busemann o p ξ x hs
  refine ⟨h1, ?_⟩
  have h2s : 0 < 2 * s := by positivity
  have hsq : (dist x (rayFrom p ξ s) - s) * (2 * s) ≤ dist x (rayFrom p ξ s) ^ 2 - s ^ 2 := by
    have hid : dist x (rayFrom p ξ s) ^ 2 - s ^ 2 -
        (dist x (rayFrom p ξ s) - s) * (2 * s) =
        (dist x (rayFrom p ξ s) - s) ^ 2 := by ring
    linarith [sq_nonneg (dist x (rayFrom p ξ s) - s)]
  refine (mul_le_mul_iff_left₀ h2s).mp ?_
  rw [add_mul, div_mul_cancel₀ _ h2s.ne']
  have hcomm : (busemann o ξ x - busemann o ξ p) * (2 * s) =
      2 * s * (busemann o ξ x - busemann o ξ p) := by ring
  linarith

/-- Change of basepoint formula: `b_{ξ,p}(x) = b_{ξ,o}(x) - b_{ξ,o}(p)`. -/
theorem busemann_change_basepoint {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o p : X) (ξ : VisualBoundary X) (x : X) :
    busemann p ξ x = busemann o ξ x - busemann o ξ p := by
  have hlow : busemann o ξ x - busemann o ξ p ≤ busemann p ξ x :=
    ge_of_tendsto (tendsto_busemann p ξ x)
      ((eventually_gt_atTop (0 : ℝ)).mono fun s hs =>
        (busemann_change_basepoint_approx o p ξ x hs).1)
  have hhigh : busemann p ξ x ≤ busemann o ξ x - busemann o ξ p := by
    have hrhs : Tendsto
        (fun s : ℝ => busemann o ξ x - busemann o ξ p + dist x p ^ 2 / (2 * s))
        atTop (𝓝 (busemann o ξ x - busemann o ξ p + 0)) :=
      tendsto_const_nhds.add <|
        (Filter.tendsto_atTop.2 fun b =>
          (eventually_ge_atTop (b / 2)).mono fun s hs => by linarith).const_div_atTop
          (dist x p ^ 2)
    have hle := le_of_tendsto_of_tendsto (tendsto_busemann p ξ x) hrhs
      ((eventually_gt_atTop (0 : ℝ)).mono fun s hs =>
        (busemann_change_basepoint_approx o p ξ x hs).2)
    linarith
  linarith

private theorem isoActBoundary_inv_self {X : Type*} [PseudoMetricSpace X]
    (g : X ≃ᵢ X) (ξ : VisualBoundary X) :
    isoActBoundary g⁻¹ (isoActBoundary g ξ) = ξ := by
  refine Quotient.inductionOn ξ fun r => ?_
  change Quotient.mk (asymptoticSetoid X)
      (GeodesicRay.mapIso g⁻¹ (GeodesicRay.mapIso g r)) =
    Quotient.mk (asymptoticSetoid X) r
  apply Quotient.sound
  exact ⟨0, fun t _ => by simp [GeodesicRay.mapIso]⟩

/-- Busemann cocycle identity: `b_{ξ,o}(g x) = b_{g⁻¹ ξ, o}(x) + b_{ξ,o}(g o)`. -/
theorem busemann_cocycle {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (ξ : VisualBoundary X) (g : X ≃ᵢ X) (x : X) :
    busemann o ξ (g x) = busemann o (isoActBoundary g⁻¹ ξ) x + busemann o ξ (g o) := by
  have hshift : busemann (g o) ξ (g x) = busemann o (isoActBoundary g⁻¹ ξ) x := by
    refine tendsto_nhds_unique (tendsto_busemann (g o) ξ (g x))
      ((tendsto_busemann o (isoActBoundary g⁻¹ ξ) x).congr' ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hray := rayFrom_isoAct g⁻¹ (g o) ξ ht
    rw [IsometryEquiv.inv_apply_self] at hray
    rw [hray, ← (g⁻¹).isometry.dist_eq (g x) (rayFrom (g o) ξ t),
      IsometryEquiv.inv_apply_self]
  have hbase := busemann_change_basepoint o (g o) ξ (g x)
  linarith

/-- Visual continuity of `ξ ↦ b_{ξ,o}(x)` for fixed `o, x : X`. -/
theorem continuous_busemann_boundary {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o x : X) :
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
    Continuous (fun ξ : VisualBoundary X => busemann o ξ x) := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  let F : ℕ → VisualBoundary X → ℝ :=
    fun n ξ => dist x (rayFrom o ξ ((n : ℝ) + 1)) - ((n : ℝ) + 1)
  have hF_cont : ∀ n : ℕ, Continuous (F n) := fun n =>
    (continuous_const.dist (continuous_rayFrom_eval o (by positivity))).sub continuous_const
  have hunif : TendstoUniformly F (fun ξ : VisualBoundary X => busemann o ξ x) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hdenom : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1)) atTop atTop :=
      Filter.tendsto_atTop.2 fun b => by
        obtain ⟨N, hN⟩ := exists_nat_ge (b / 2)
        filter_upwards [eventually_ge_atTop N] with n hn
        have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
    have hzero : Tendsto (fun n : ℕ => dist x o ^ 2 / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) :=
      hdenom.const_div_atTop (dist x o ^ 2)
    filter_upwards [hzero.eventually (Iio_mem_nhds hε)] with n hn ξ
    have hs : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    obtain ⟨h1, h2⟩ := busemann_change_basepoint_approx o o ξ x hs
    rw [busemann_self] at h1 h2
    have herr_nn : (0 : ℝ) ≤ dist x o ^ 2 / (2 * ((n : ℝ) + 1)) := by positivity
    have hle : dist (busemann o ξ x) (F n ξ) ≤ dist x o ^ 2 / (2 * ((n : ℝ) + 1)) := by
      rw [Real.dist_eq]
      dsimp only [F]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact hle.trans_lt hn
  exact hunif.continuous (Eventually.of_forall hF_cont).frequently

/-- Joint continuity of `(ξ, x) ↦ b_{ξ,o}(x)` on `(∂X, visualBoundaryTopology o) × X`. -/
theorem continuous_busemann_joint {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) :
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
    Continuous (fun p : VisualBoundary X × X => busemann o p.1 p.2) := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  let g : VisualBoundary X × X → ℝ :=
    fun p => dist p.2 p₀.2 + |busemann o p.1 p₀.2 - busemann o p₀.1 p₀.2|
  have hg_cont : Continuous g :=
    (continuous_snd.dist continuous_const).add
      ((((continuous_busemann_boundary o p₀.2).comp continuous_fst).sub continuous_const).abs)
  have hg0 : Tendsto g (𝓝 p₀) (𝓝 0) := by
    have h := hg_cont.tendsto p₀
    have hp₀ : g p₀ = 0 := by simp [g]
    rwa [hp₀] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg0
    (fun _ => dist_nonneg) (fun p => ?_)
  dsimp only [g]
  rw [Real.dist_eq]
  have heq : busemann o p.1 p.2 - busemann o p₀.1 p₀.2 =
      (busemann o p.1 p.2 - busemann o p.1 p₀.2) +
        (busemann o p.1 p₀.2 - busemann o p₀.1 p₀.2) := by ring
  rw [heq]
  linarith [abs_add_le (busemann o p.1 p.2 - busemann o p.1 p₀.2)
      (busemann o p.1 p₀.2 - busemann o p₀.1 p₀.2),
    abs_busemann_sub_le o p.1 p.2 p₀.2]

private theorem cos_compAngle_rayFrom {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) (ξ η : VisualBoundary X) {t : ℝ} (ht : 0 < t) :
    dist (rayFrom o ξ t) (rayFrom o η t) ^ 2 =
      2 * t ^ 2 * (1 - Real.cos (compAngle o (rayFrom o ξ t) (rayFrom o η t))) := by
  have hdξ : dist o (rayFrom o ξ t) = t := dist_base_rayFrom o ξ ht.le
  have hdη : dist o (rayFrom o η t) = t := dist_base_rayFrom o η ht.le
  have hcond : ¬ (dist o (rayFrom o ξ t) = 0 ∨ dist o (rayFrom o η t) = 0) := by
    rw [hdξ, hdη]
    rintro (h | h) <;> linarith
  have hca : compAngle o (rayFrom o ξ t) (rayFrom o η t) =
      Real.arccos ((t ^ 2 + t ^ 2 - dist (rayFrom o ξ t) (rayFrom o η t) ^ 2) / (2 * t * t)) := by
    unfold compAngle
    rw [if_neg hcond, hdξ, hdη]
  have h2t2 : 0 < 2 * t * t := by positivity
  have htri : dist (rayFrom o ξ t) (rayFrom o η t) ≤ 2 * t := by
    have h := dist_triangle (rayFrom o ξ t) o (rayFrom o η t)
    rw [dist_comm (rayFrom o ξ t) o, hdξ, hdη] at h
    linarith
  have hd_sq_le : dist (rayFrom o ξ t) (rayFrom o η t) ^ 2 ≤ 4 * t ^ 2 := by
    have h1 : 0 ≤ 2 * t - dist (rayFrom o ξ t) (rayFrom o η t) := by linarith
    have h2 : 0 ≤ 2 * t + dist (rayFrom o ξ t) (rayFrom o η t) := by
      have hdn : 0 ≤ dist (rayFrom o ξ t) (rayFrom o η t) := dist_nonneg
      linarith
    have hid : 4 * t ^ 2 - dist (rayFrom o ξ t) (rayFrom o η t) ^ 2 =
        (2 * t - dist (rayFrom o ξ t) (rayFrom o η t)) *
          (2 * t + dist (rayFrom o ξ t) (rayFrom o η t)) := by ring
    linarith [mul_nonneg h1 h2]
  have ht2 : 2 * t * t = 2 * t ^ 2 := by ring
  have hge : -1 ≤ (t ^ 2 + t ^ 2 - dist (rayFrom o ξ t) (rayFrom o η t) ^ 2) / (2 * t * t) := by
    rw [le_div_iff₀ h2t2, ht2]
    linarith
  have hle : (t ^ 2 + t ^ 2 - dist (rayFrom o ξ t) (rayFrom o η t) ^ 2) / (2 * t * t) ≤ 1 := by
    rw [div_le_iff₀ h2t2, ht2]
    linarith [sq_nonneg (dist (rayFrom o ξ t) (rayFrom o η t))]
  rw [hca, Real.cos_arccos hge hle]
  calc dist (rayFrom o ξ t) (rayFrom o η t) ^ 2
      = 2 * t ^ 2 -
          ((t ^ 2 + t ^ 2 - dist (rayFrom o ξ t) (rayFrom o η t) ^ 2) / (2 * t * t)) *
            (2 * t * t) := by
          rw [div_mul_cancel₀ _ h2t2.ne']
          ring
    _ = 2 * t ^ 2 *
          (1 - (t ^ 2 + t ^ 2 - dist (rayFrom o ξ t) (rayFrom o η t) ^ 2) / (2 * t * t)) := by
          ring

/-- Asymptotic slope of `b_{ξ,o}` along any canonical ray `rayFrom p η`:
`lim_{t → ∞} b_{ξ,o}(r_{p,η}(t)) / t = -cos ∠_T(ξ, η)`. -/
theorem tendsto_busemann_ray_slope {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o p : X) (ξ η : VisualBoundary X) :
    Tendsto (fun t : ℝ => busemann o ξ (rayFrom p η t) / t) atTop
      (𝓝 (-Real.cos (angDist o ξ η))) := by
  have ho : Tendsto (fun t : ℝ => busemann o ξ (rayFrom o η t) / t) atTop
      (𝓝 (-Real.cos (angDist o ξ η))) := by
    have hca_tendsto : Tendsto
        (fun t : ℝ => compAngle o (rayFrom o ξ t) (rayFrom o η t))
        atTop (𝓝 (angDist o ξ η)) := by
      let φ : Set.Ioi (0 : ℝ) → ℝ :=
        fun u => compAngle o (rayFrom o ξ u.1) (rayFrom o η u.1)
      have hmono : Monotone φ := fun u v huv =>
        compAngle_rayFrom_mono o ξ η u.2 (show u.1 ≤ v.1 from huv)
      have hbdd : BddAbove (Set.range φ) :=
        ⟨Real.pi, by rintro _ ⟨u, rfl⟩; exact compAngle_le_pi _ _ _⟩
      have hφ : Tendsto φ atTop (𝓝 (angDist o ξ η)) :=
        tendsto_atTop_ciSup hmono hbdd
      let ψ : ℝ → Set.Ioi (0 : ℝ) :=
        fun t => ⟨max 1 t, lt_of_lt_of_le zero_lt_one (le_max_left 1 t)⟩
      have hψ : Tendsto ψ atTop atTop :=
        Filter.tendsto_atTop.2 fun b =>
          (eventually_ge_atTop b.1).mono fun t ht =>
            show b ≤ ψ t from ht.trans (le_max_right 1 t)
      refine (hφ.comp hψ).congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      dsimp only [Function.comp_apply, φ, ψ]
      rw [max_eq_right ht]
    have hlow_tendsto : Tendsto
        (fun t : ℝ => -Real.cos (compAngle o (rayFrom o ξ t) (rayFrom o η t)))
        atTop (𝓝 (-Real.cos (angDist o ξ η))) :=
      ((Real.continuous_cos.tendsto (angDist o ξ η)).comp hca_tendsto).neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => ?_)
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => ?_)
    · have hsq := (dist_rayFrom_sq_le_busemann o o ξ (rayFrom o η t) ht).2
      rw [dist_comm (rayFrom o η t) (rayFrom o ξ t),
        dist_comm (rayFrom o η t) o, dist_base_rayFrom o η ht.le,
        busemann_self, cos_compAngle_rayFrom o ξ η ht] at hsq
      rw [le_div_iff₀ ht]
      refine (mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < 2 * t)).mp ?_
      have hid1 : -Real.cos (compAngle o (rayFrom o ξ t) (rayFrom o η t)) * t * (2 * t) =
          2 * t ^ 2 * (1 - Real.cos (compAngle o (rayFrom o ξ t) (rayFrom o η t))) -
            2 * t ^ 2 := by ring
      have hid2 : busemann o ξ (rayFrom o η t) * (2 * t) =
          (t ^ 2 + 2 * t * (busemann o ξ (rayFrom o η t) - 0) + t ^ 2) - 2 * t ^ 2 := by
        ring
      linarith
    · rw [div_le_iff₀ ht]
      have hbdd_ca : BddAbove
          (Set.range fun u : Set.Ioi (0 : ℝ) =>
            compAngle o (rayFrom o ξ u.1) (rayFrom o η u.1)) :=
        ⟨Real.pi, by rintro _ ⟨u, rfl⟩; exact compAngle_le_pi _ _ _⟩
      have hrhs_lim : Tendsto
          (fun s : ℝ => t ^ 2 / (2 * s) - Real.cos (angDist o ξ η) * t)
          atTop (𝓝 (-Real.cos (angDist o ξ η) * t)) := by
        have h2s : Tendsto (fun s : ℝ => 2 * s) atTop atTop :=
          Filter.tendsto_atTop.2 fun b =>
            (eventually_ge_atTop (b / 2)).mono fun s hs => by
              change b ≤ 2 * s
              linarith
        have h := (h2s.const_div_atTop (t ^ 2)).sub
          (tendsto_const_nhds (x := Real.cos (angDist o ξ η) * t))
        rwa [zero_sub, ← neg_mul] at h
      refine le_of_tendsto_of_tendsto
        (tendsto_busemann o ξ (rayFrom o η t)) hrhs_lim
        ((eventually_ge_atTop t).mono fun s hts => ?_)
      have hs : 0 < s := ht.trans_le hts
      have hcn := isPointAt_rayFrom o η ht.le hts hs (rayFrom o ξ s)
      rw [dist_comm (rayFrom o ξ s) (rayFrom o η t),
        dist_comm (rayFrom o ξ s) o, dist_base_rayFrom o ξ hs.le,
        dist_base_rayFrom o η hs.le, cos_compAngle_rayFrom o ξ η hs] at hcn
      have hinv : s⁻¹ * s = 1 := inv_mul_cancel₀ hs.ne'
      have hrhs_eq :
          (1 - t / s) * s ^ 2 +
            (t / s) *
              (2 * s ^ 2 *
                (1 - Real.cos (compAngle o (rayFrom o ξ s) (rayFrom o η s)))) -
            (t / s) * (1 - t / s) * s ^ 2 =
          s ^ 2 + t ^ 2 -
            2 * t * s *
              Real.cos (compAngle o (rayFrom o ξ s) (rayFrom o η s)) := by
        simp only [div_eq_mul_inv]
        calc (1 - t * s⁻¹) * s ^ 2 +
              t * s⁻¹ *
                (2 * s ^ 2 *
                  (1 - Real.cos (compAngle o (rayFrom o ξ s) (rayFrom o η s)))) -
              t * s⁻¹ * (1 - t * s⁻¹) * s ^ 2
            = s ^ 2 - 2 * t * (s⁻¹ * s) * s + t ^ 2 * (s⁻¹ * s) ^ 2 +
                2 * t * (s⁻¹ * s) * s *
                  (1 - Real.cos (compAngle o (rayFrom o ξ s) (rayFrom o η s))) := by
                ring
          _ = s ^ 2 - 2 * t * 1 * s + t ^ 2 * 1 ^ 2 +
                2 * t * 1 * s *
                  (1 - Real.cos (compAngle o (rayFrom o ξ s) (rayFrom o η s))) := by
                rw [hinv]
          _ = s ^ 2 + t ^ 2 -
                2 * t * s *
                  Real.cos (compAngle o (rayFrom o ξ s) (rayFrom o η s)) := by
                ring
      rw [hrhs_eq] at hcn
      have hca_le : compAngle o (rayFrom o ξ s) (rayFrom o η s) ≤ angDist o ξ η :=
        le_ciSup hbdd_ca ⟨s, hs⟩
      have hcos_le : Real.cos (angDist o ξ η) ≤
          Real.cos (compAngle o (rayFrom o ξ s) (rayFrom o η s)) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (compAngle_nonneg _ _ _)
          (angDist_le_pi o ξ η) hca_le
      have hmul_cos := mul_le_mul_of_nonneg_left hcos_le
        (by positivity : (0 : ℝ) ≤ 2 * t * s)
      have hsq2 : (dist (rayFrom o η t) (rayFrom o ξ s) - s) * (2 * s) ≤
          dist (rayFrom o η t) (rayFrom o ξ s) ^ 2 - s ^ 2 := by
        have hid_sq : dist (rayFrom o η t) (rayFrom o ξ s) ^ 2 - s ^ 2 -
            (dist (rayFrom o η t) (rayFrom o ξ s) - s) * (2 * s) =
            (dist (rayFrom o η t) (rayFrom o ξ s) - s) ^ 2 := by ring
        linarith [sq_nonneg (dist (rayFrom o η t) (rayFrom o ξ s) - s)]
      refine (mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < 2 * s)).mp ?_
      change (dist (rayFrom o η t) (rayFrom o ξ s) - s) * (2 * s) ≤
        (t ^ 2 / (2 * s) - Real.cos (angDist o ξ η) * t) * (2 * s)
      have hrhs2 : (t ^ 2 / (2 * s) - Real.cos (angDist o ξ η) * t) * (2 * s) =
          t ^ 2 - 2 * t * s * Real.cos (angDist o ξ η) := by
        rw [sub_mul, div_mul_cancel₀ _ (by positivity : (2 * s) ≠ 0)]
        ring
      rw [hrhs2]
      linarith
  have hdiff : Tendsto
      (fun t : ℝ => (busemann o ξ (rayFrom p η t) - busemann o ξ (rayFrom o η t)) / t)
      atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (b := -dist p o) (B := dist p o)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => by
        change -dist p o ≤ busemann o ξ (rayFrom p η t) - busemann o ξ (rayFrom o η t)
        have h1 := abs_le.mp (abs_busemann_sub_le o ξ (rayFrom p η t) (rayFrom o η t))
        have h2 := dist_rayFrom_rayFrom_le p o η ht
        linarith)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => by
        change busemann o ξ (rayFrom p η t) - busemann o ξ (rayFrom o η t) ≤ dist p o
        have h1 := abs_le.mp (abs_busemann_sub_le o ξ (rayFrom p η t) (rayFrom o η t))
        have h2 := dist_rayFrom_rayFrom_le p o η ht
        linarith)
      tendsto_id
  have hsum := ho.add hdiff
  rw [add_zero] at hsum
  refine hsum.congr fun t => ?_
  change busemann o ξ (rayFrom o η t) / t +
      (busemann o ξ (rayFrom p η t) - busemann o ξ (rayFrom o η t)) / t =
    busemann o ξ (rayFrom p η t) / t
  rw [← add_div]
  congr 1
  ring

/-- Convexity lower bound along a visually convergent moving sequence:
if `y_n → η` visually with `r_n = d(o, y_n) → ∞` and `w_n → w` visually, then for every
`ε > 0`, eventually `b_{w_n, o}(y_n) / d(o, y_n) ≥ -cos ∠_T(w, η) - ε`. -/
theorem eventually_busemann_div_ge {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) (y : ℕ → X) (wSeq : ℕ → VisualBoundary X)
    (η w : VisualBoundary X)
    (hy : Tendsto (fun n => (Sum.inl (y n) : VisualCompactification X)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr η)))
    (hdist : Tendsto (fun n => dist o (y n)) atTop atTop)
    (hw : Tendsto wSeq atTop (@nhds _ (visualBoundaryTopology o) w))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop,
      -Real.cos (angDist o w η) - ε ≤ busemann o (wSeq n) (y n) / dist o (y n) := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
  have hslope := (tendsto_busemann_ray_slope o o w η).eventually
    (Ioi_mem_nhds (show -Real.cos (angDist o w η) - ε / 2 < -Real.cos (angDist o w η) by linarith))
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hslope
  obtain ⟨k, hk⟩ := exists_nat_ge (max (1 : ℝ) T₀)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := (le_max_left _ _).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk1
  have hk_slope : -Real.cos (angDist o w η) - ε / 2 <
      busemann o w (rayFrom o η (k : ℝ)) / (k : ℝ) :=
    hT₀ (k : ℝ) ((le_max_right _ _).trans hk)
  have hdom : Continuous
      (fun z : VisualCompactification X => fun m : ℕ => radialPoint o z (m : ℝ)) :=
    continuous_iff_le_induced.2 le_rfl
  have hrad_cont : Continuous (fun z : VisualCompactification X => radialPoint o z (k : ℝ)) :=
    (continuous_apply k).comp hdom
  have hseg : Tendsto (fun n : ℕ => segPoint o (y n) (k : ℝ)) atTop
      (𝓝 (rayFrom o η (k : ℝ))) :=
    (hrad_cont.tendsto (Sum.inr η)).comp hy
  have hjoint : Tendsto
      (fun n : ℕ => busemann o (wSeq n) (segPoint o (y n) (k : ℝ)) / (k : ℝ))
      atTop (𝓝 (busemann o w (rayFrom o η (k : ℝ)) / (k : ℝ))) :=
    (((continuous_busemann_joint o).tendsto (w, rayFrom o η (k : ℝ))).comp
      (hw.prodMk_nhds hseg)).div_const (k : ℝ)
  have hev1 := hjoint.eventually
    (Ioi_mem_nhds (show -Real.cos (angDist o w η) - ε <
      busemann o w (rayFrom o η (k : ℝ)) / (k : ℝ) by linarith))
  have hev2 : ∀ᶠ (n : ℕ) in atTop, (k : ℝ) ≤ dist o (y n) :=
    hdist.eventually (eventually_ge_atTop (k : ℝ))
  filter_upwards [hev1, hev2] with n hn1 hn2
  have hd_pos : 0 < dist o (y n) := hk_pos.trans_le hn2
  have hu0 : 0 ≤ (k : ℝ) / dist o (y n) := div_nonneg hk_pos.le hd_pos.le
  have hu1 : (k : ℝ) / dist o (y n) ≤ 1 := (div_le_one hd_pos).mpr hn2
  have hpt : IsPointAt o (y n) ((k : ℝ) / dist o (y n)) (segPoint o (y n) (k : ℝ)) := by
    have h := isPointAt_segPoint o (y n) (k : ℝ)
    rwa [if_neg hd_pos.ne', max_eq_right hu0, min_eq_right hu1] at h
  have hconv := busemann_convex o (wSeq n) ⟨hu0, hu1⟩ hpt
  rw [busemann_self] at hconv
  have hdiv : busemann o (wSeq n) (segPoint o (y n) (k : ℝ)) / (k : ℝ) ≤
      busemann o (wSeq n) (y n) / dist o (y n) := by
    rw [div_le_div_iff₀ hk_pos hd_pos]
    have hmul := mul_le_mul_of_nonneg_right hconv hd_pos.le
    have hrhs : ((1 - (k : ℝ) / dist o (y n)) * 0 +
        ((k : ℝ) / dist o (y n)) * busemann o (wSeq n) (y n)) * dist o (y n) =
        busemann o (wSeq n) (y n) * (k : ℝ) := by
      calc ((1 - (k : ℝ) / dist o (y n)) * 0 +
            ((k : ℝ) / dist o (y n)) * busemann o (wSeq n) (y n)) * dist o (y n)
          = busemann o (wSeq n) (y n) * (((k : ℝ) / dist o (y n)) * dist o (y n)) := by ring
        _ = busemann o (wSeq n) (y n) * (k : ℝ) := by rw [div_mul_cancel₀ _ hd_pos.ne']
    rwa [hrhs] at hmul
  exact (show -Real.cos (angDist o w η) - ε <
    busemann o (wSeq n) (segPoint o (y n) (k : ℝ)) / (k : ℝ) from hn1).le.trans hdiv

/-- Direct proof of moving-sequence `π`-convergence in any proper complete CAT(0) space:
if `g_n o → x`, `g_n⁻¹ o → x'`, `d(o, g_n o) → ∞`, `u_n → u`, and `g_n u_n → v` visually, then
`∠_T(x, v) ≤ π - ∠_T(x', u)`. -/
theorem pi_convergence_of_moving_seq {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X)
    (g : ℕ → (X ≃ᵢ X)) (x x' u v : VisualBoundary X) (uSeq : ℕ → VisualBoundary X)
    (hg : Tendsto (fun n => (Sum.inl (g n o) : VisualCompactification X)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr x)))
    (hginv : Tendsto (fun n => (Sum.inl ((g n)⁻¹ o) : VisualCompactification X)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr x')))
    (hdist : Tendsto (fun n => dist o (g n o)) atTop atTop)
    (hu : Tendsto uSeq atTop (@nhds _ (visualBoundaryTopology o) u))
    (hgu : Tendsto (fun n => isoActBoundary (g n) (uSeq n)) atTop
      (@nhds _ (visualBoundaryTopology o) v)) :
    angDist o x v ≤ Real.pi - angDist o x' u := by
  have hdist_eq : ∀ n : ℕ, dist o ((g n)⁻¹ o) = dist o (g n o) := fun n => by
    calc dist o ((g n)⁻¹ o)
        = dist (g n o) (g n ((g n)⁻¹ o)) := ((g n).isometry.dist_eq o ((g n)⁻¹ o)).symm
      _ = dist (g n o) o := by rw [IsometryEquiv.apply_inv_self]
      _ = dist o (g n o) := dist_comm _ _
  have hdist_inv : Tendsto (fun n => dist o ((g n)⁻¹ o)) atTop atTop :=
    hdist.congr fun n => (hdist_eq n).symm
  have hcos_sum : -Real.cos (angDist o v x) - Real.cos (angDist o u x') ≤ 0 := by
    by_contra! hgt
    let ε : ℝ := (-Real.cos (angDist o v x) - Real.cos (angDist o u x')) / 3
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hev1 := eventually_busemann_div_ge o (fun n => g n o)
      (fun n => isoActBoundary (g n) (uSeq n)) x v hg hdist hgu hε
    have hev2 := eventually_busemann_div_ge o (fun n => (g n)⁻¹ o)
      uSeq x' u hginv hdist_inv hu hε
    obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
    rw [hdist_eq n] at hn2
    have hcoc := busemann_cocycle o (isoActBoundary (g n) (uSeq n)) (g n) ((g n)⁻¹ o)
    rw [IsometryEquiv.apply_inv_self, busemann_self, isoActBoundary_inv_self] at hcoc
    have hdiv_sum :
        busemann o (isoActBoundary (g n) (uSeq n)) (g n o) / dist o (g n o) +
          busemann o (uSeq n) ((g n)⁻¹ o) / dist o (g n o) = 0 := by
      rw [← add_div]
      have hnum : busemann o (isoActBoundary (g n) (uSeq n)) (g n o) +
          busemann o (uSeq n) ((g n)⁻¹ o) = 0 := by linarith
      rw [hnum, zero_div]
    dsimp only [ε] at hn1 hn2
    linarith
  rw [angDist_symm o v x, angDist_symm o u x'] at hcos_sum
  have hcos_le : Real.cos (Real.pi - angDist o x' u) ≤ Real.cos (angDist o x v) := by
    rw [Real.cos_pi_sub]
    linarith
  exact (Real.strictAntiOn_cos.le_iff_ge
    ⟨by linarith [angDist_le_pi o x' u], by linarith [angDist_nonneg o x' u]⟩
    ⟨angDist_nonneg o x v, angDist_le_pi o x v⟩).mp hcos_le

end CatZeroRigidity
