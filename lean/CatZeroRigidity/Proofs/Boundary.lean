-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CatZeroRigidity.Proofs.Bridge

/-!
# Visual boundary, cone compactification, and angular metric in proper CAT(0) spaces

Proves from Lean's three standard axioms only:
- CAT(0) geodesic distance convexity along rays and uniqueness of asymptotic rays with a shared
  basepoint (`geodesicRay_unique_of_asymptotic`, `dist_geodesicRay_le_base_of_asymptotic`).
- Existence and uniqueness of unit-speed geodesic rays from any basepoint to any boundary point
  in a proper complete CAT(0) space (`rayFrom_zero`, `rayFrom_isometric`).
- Compactness, Hausdorffness, second-countability, and sequential compactness of the visual
  compactification `X ⊕ ∂X` and visual boundary `∂X`.
- Isometry invariance and visual lower semicontinuity of the angular metric `angDist` (`∠_T`).
- Visual closedness and ray containment for ideal boundaries `∂_∞ C` of closed convex sets `C`.
-/

@[expose] public section

namespace CatZeroRigidity

open Set Filter Topology
open scoped Classical

/-! ### 1. Geodesic ray convexity and uniqueness -/

private theorem dist_geod_geod_self_abs {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    (o y : X) {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    letI : Cslib.CompleteCAT0Space X := toCslibCAT0
    dist (Cslib.CAT0.geod o y u) (Cslib.CAT0.geod o y v) = |u - v| * dist o y := by
  have : Cslib.CompleteCAT0Space X := toCslibCAT0
  rcases le_total u v with huv | hvu
  · rw [Cslib.CAT0.dist_geod_geod_self o y hv0 hv1 hu0 huv, abs_of_nonpos (sub_nonpos.mpr huv)]; ring
  · rw [dist_comm, Cslib.CAT0.dist_geod_geod_self o y hu0 hu1 hv0 hvu, abs_of_nonneg (sub_nonneg.mpr hvu)]

/-- A point `r(s)` (`0 ≤ s ≤ t`) on a unit-speed geodesic ray `r` equals `Cslib.CAT0.geod (r 0) (r t) (s / t)`. -/
theorem geodesicRay_eq_geod {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    (r : GeodesicRay X) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) :
    letI : Cslib.CompleteCAT0Space X := toCslibCAT0
    r.toFun s = Cslib.CAT0.geod (r.toFun 0) (r.toFun t) (s / t) := by
  have : Cslib.CompleteCAT0Space X := toCslibCAT0
  have h0 : 0 ≤ s / t := div_nonneg hs ht.le
  have h1 : s / t ≤ 1 := (div_le_one ht).mpr hst
  refine Cslib.CAT0.eq_geod_of_dist (Y := X) h0 h1 ?_ ?_
  · rw [r.isometric 0 s le_rfl hs, r.isometric 0 t le_rfl ht.le]
    rw [zero_sub, zero_sub, abs_neg, abs_neg, abs_of_nonneg hs, abs_of_pos ht]
    field_simp [ht.ne']
  · rw [r.isometric s t hs ht.le, r.isometric 0 t le_rfl ht.le]
    rw [zero_sub, abs_neg, abs_of_pos ht, abs_of_nonpos (sub_nonpos.mpr hst)]
    field_simp [ht.ne']; ring

/-- Convexity of distance between two geodesic interpolation points in a complete CAT(0) space:
`d(geod x y u, geod x' y' u) ≤ (1 - u) d(x, x') + u d(y, y')`. -/
theorem dist_geod_geod_convex {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    (x y x' y' : X) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    letI : Cslib.CompleteCAT0Space X := toCslibCAT0
    dist (Cslib.CAT0.geod x y u) (Cslib.CAT0.geod x' y' u) ≤
      (1 - u) * dist x x' + u * dist y y' := by
  have : Cslib.CompleteCAT0Space X := toCslibCAT0
  have hmid : dist (Cslib.CAT0.geod x y u) (Cslib.CAT0.geod x y' u) ≤ u * dist y y' :=
    Cslib.CAT0.dist_geod_geod_le x y y' hu0 hu1
  have hsym1 : Cslib.CAT0.geod x y' u = Cslib.CAT0.geod y' x (1 - u) := by
    have hp1 : IsPointAt x y' u (Cslib.CAT0.geod x y' u) := Cslib.CAT0.isPointAt_geod x y' hu0 hu1
    have hp2 : IsPointAt y' x (1 - u) (Cslib.CAT0.geod y' x (1 - u)) :=
      Cslib.CAT0.isPointAt_geod y' x (by linarith) (by linarith)
    have hp1' : Cslib.CAT0.IsPointAt y' x (1 - u) (Cslib.CAT0.geod x y' u) :=
      Cslib.CAT0.IsPointAt.symm hp1
    exact IsPointAt.unique ⟨by linarith, by linarith⟩ hp1' hp2
  have hsym2 : Cslib.CAT0.geod x' y' u = Cslib.CAT0.geod y' x' (1 - u) := by
    have hp1 : IsPointAt x' y' u (Cslib.CAT0.geod x' y' u) := Cslib.CAT0.isPointAt_geod x' y' hu0 hu1
    have hp2 : IsPointAt y' x' (1 - u) (Cslib.CAT0.geod y' x' (1 - u)) :=
      Cslib.CAT0.isPointAt_geod y' x' (by linarith) (by linarith)
    have hp1' : Cslib.CAT0.IsPointAt y' x' (1 - u) (Cslib.CAT0.geod x' y' u) :=
      Cslib.CAT0.IsPointAt.symm hp1
    exact IsPointAt.unique ⟨by linarith, by linarith⟩ hp1' hp2
  have hmid2 : dist (Cslib.CAT0.geod x y' u) (Cslib.CAT0.geod x' y' u) ≤ (1 - u) * dist x x' := by
    rw [hsym1, hsym2]
    exact Cslib.CAT0.dist_geod_geod_le y' x x' (by linarith) (by linarith)
  calc dist (Cslib.CAT0.geod x y u) (Cslib.CAT0.geod x' y' u)
      ≤ dist (Cslib.CAT0.geod x y u) (Cslib.CAT0.geod x y' u) +
          dist (Cslib.CAT0.geod x y' u) (Cslib.CAT0.geod x' y' u) := dist_triangle _ _ _
    _ ≤ u * dist y y' + (1 - u) * dist x x' := add_le_add hmid hmid2
    _ = (1 - u) * dist x x' + u * dist y y' := add_comm _ _

/-- For any two asymptotic geodesic rays `r₁, r₂` in a complete CAT(0) space,
`dist (r₁ t) (r₂ t) ≤ dist (r₁ 0) (r₂ 0)` for all `t ≥ 0`. -/
theorem dist_geodesicRay_le_base_of_asymptotic {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    {r₁ r₂ : GeodesicRay X} (hasym : IsAsymptotic r₁ r₂) {t : ℝ} (ht : 0 ≤ t) :
    dist (r₁.toFun t) (r₂.toFun t) ≤ dist (r₁.toFun 0) (r₂.toFun 0) := by
  have : Cslib.CompleteCAT0Space X := toCslibCAT0
  rcases hasym with ⟨C, hC⟩
  have hCnn : 0 ≤ C := dist_nonneg.trans (hC 0 le_rfl)
  by_contra hlt
  push Not at hlt
  set ε := dist (r₁.toFun t) (r₂.toFun t) - dist (r₁.toFun 0) (r₂.toFun 0)
  have hε : 0 < ε := by linarith
  set T : ℝ := max (t + 1) (t * (C + 1) / ε + 1)
  have hT_pos : 0 < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have htT : t ≤ T := le_trans (by linarith) (le_max_left _ _)
  have h1 := geodesicRay_eq_geod r₁ ht htT hT_pos
  have h2 := geodesicRay_eq_geod r₂ ht htT hT_pos
  have hconv := dist_geod_geod_convex (r₁.toFun 0) (r₁.toFun T) (r₂.toFun 0) (r₂.toFun T)
    (div_nonneg ht hT_pos.le) ((div_le_one hT_pos).mpr htT)
  rw [← h1, ← h2] at hconv
  have hCT : dist (r₁.toFun T) (r₂.toFun T) ≤ C := hC T hT_pos.le
  have hbound : dist (r₁.toFun t) (r₂.toFun t) ≤
      dist (r₁.toFun 0) (r₂.toFun 0) + (t / T) * C := by
    have hnn : 0 ≤ dist (r₁.toFun 0) (r₂.toFun 0) := dist_nonneg
    have hdiv_nn : 0 ≤ t / T := div_nonneg ht hT_pos.le
    nlinarith
  have hT_big : t * (C + 1) / ε < T := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hsmall : (t / T) * C < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hT_pos]
    have hmul : t * (C + 1) < T * ε := by
      have := (div_lt_iff₀ hε).mp hT_big
      linarith
    nlinarith
  linarith

/-- Uniqueness of asymptotic geodesic rays sharing the same basepoint in a complete CAT(0) space. -/
theorem geodesicRay_unique_of_asymptotic {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    {r₁ r₂ : GeodesicRay X} (h0 : r₁.toFun 0 = r₂.toFun 0) (hasym : IsAsymptotic r₁ r₂)
    {t : ℝ} (ht : 0 ≤ t) : r₁.toFun t = r₂.toFun t := by
  have hle := dist_geodesicRay_le_base_of_asymptotic hasym ht
  rw [h0, dist_self] at hle
  exact dist_eq_zero.mp (le_antisymm hle dist_nonneg)

/-- `segPoint o x` is 1-Lipschitz in `x` (CAT(0) radial contraction onto `closedBall o r`). -/
theorem dist_segPoint_le {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    (o : X) {r : ℝ} (hr : 0 ≤ r) (x y : X) :
    dist (segPoint o x r) (segPoint o y r) ≤ dist x y := by
  have : Cslib.CompleteCAT0Space X := toCslibCAT0
  have hsub : ∀ a : X, segPoint o a r =
      projConvex (Metric.isClosed_closedBall (x := o) (ε := r))
        ⟨o, Metric.mem_closedBall_self hr⟩
        (fun u hu v hv t ht b hb => by
          rw [Metric.mem_closedBall] at hu hv ⊢
          have hsq := hb o
          rw [dist_comm o b, dist_comm o u, dist_comm o v] at hsq
          have hu2 : dist u o ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [dist_nonneg (x := u) (y := o)]) hu
          have hv2 : dist v o ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [dist_nonneg (x := v) (y := o)]) hv
          have h0 : 0 ≤ t := ht.1
          have h1 : 0 ≤ 1 - t := by linarith [ht.2]
          have hsq' : dist b o ^ 2 ≤ r ^ 2 := by
            have h3 : 0 ≤ t * (1 - t) * dist u v ^ 2 :=
              mul_nonneg (mul_nonneg h0 h1) (sq_nonneg (dist u v))
            nlinarith
          nlinarith [dist_nonneg (x := b) (y := o)]) a := by
    intro a
    refine eq_projConvex_of_dist_le _ _ _ ?_ ?_
    · rw [Metric.mem_closedBall, dist_comm, dist_segPoint_left o a hr]
      exact min_le_left _ _
    · intro q hq
      rw [Metric.mem_closedBall, dist_comm] at hq
      rcases le_total (dist o a) r with hle | hge
      · rw [segPoint_eq_self_of_dist_le hle, dist_self]; exact dist_nonneg
      · have hdist : dist a (segPoint o a r) = dist o a - r := by
          rw [dist_comm]
          have hp := isPointAt_segPoint o a r
          by_cases h0 : dist o a = 0
          · have ha : a = o := (dist_eq_zero.mp h0).symm
            subst ha; rw [dist_self] at hge ⊢; have hr0 : r = 0 := le_antisymm hge hr
            subst hr0; rw [segPoint_eq_self_of_dist_le (by rw [dist_self]), dist_self]; ring
          · have hpos : 0 < dist o a := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
            have ht_eq : min 1 (max 0 (r / dist o a)) = r / dist o a := by
              rw [max_eq_right (div_nonneg hr hpos.le), min_eq_right ((div_le_one hpos).mpr hge)]
            simp only [h0, ↓reduceIte, ht_eq] at hp
            have hr' := Cslib.CAT0.IsPointAt.dist_right (div_nonneg hr hpos.le)
              ((div_le_one hpos).mpr hge) hp
            rw [hr']; field_simp [hpos.ne']
        rw [hdist]
        have htri := dist_triangle o q a
        rw [dist_comm q a] at htri
        linarith
  rw [hsub x, hsub y]
  exact dist_projConvex_projConvex_le _ _ _ x y

/-- Composition of `segPoint`: for `0 ≤ r₁ ≤ r₂`, `segPoint o (segPoint o x r₂) r₁ = segPoint o x r₁`. -/
theorem segPoint_segPoint {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    (o x : X) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    segPoint o (segPoint o x r₂) r₁ = segPoint o x r₁ := by
  have : Cslib.CompleteCAT0Space X := toCslibCAT0
  have hr₂ : 0 ≤ r₂ := hr₁.trans hr
  rcases le_total (dist o x) r₂ with hle | hge
  · rw [segPoint_eq_self_of_dist_le hle]
  · by_cases h0 : r₂ = 0
    · have hr₁0 : r₁ = 0 := le_antisymm (hr.trans h0.le) hr₁
      subst h0; subst hr₁0
      have hd1 : dist o (segPoint o x 0) = 0 := by rw [dist_segPoint_left o x le_rfl]; simp
      have h1 : segPoint o x 0 = o := (dist_eq_zero.mp hd1).symm
      rw [h1, segPoint_eq_self_of_dist_le (by rw [dist_self])]
    · have hr₂_pos : 0 < r₂ := lt_of_le_of_ne hr₂ (Ne.symm h0)
      have hx_pos : 0 < dist o x := lt_of_lt_of_le hr₂_pos hge
      have h1 : segPoint o x r₂ = Cslib.CAT0.geod o x (r₂ / dist o x) := by
        rw [segPoint_eq_cslib_ray o x hr₂, min_eq_left hge]
        exact Cslib.CAT0.ray_eq_geod (fun h => hx_pos.ne' (by rw [h, dist_self])) hge
      have h2 : segPoint o x r₁ = Cslib.CAT0.geod o x (r₁ / dist o x) := by
        rw [segPoint_eq_cslib_ray o x hr₁, min_eq_left (hr.trans hge)]
        exact Cslib.CAT0.ray_eq_geod (fun h => hx_pos.ne' (by rw [h, dist_self])) (hr.trans hge)
      have hd_r₂ : dist o (segPoint o x r₂) = r₂ := by
        rw [dist_segPoint_left o x hr₂, min_eq_left hge]
      have h3 : segPoint o (segPoint o x r₂) r₁ =
          Cslib.CAT0.geod o (segPoint o x r₂) (r₁ / r₂) := by
        rw [segPoint_eq_cslib_ray o (segPoint o x r₂) hr₁, hd_r₂, min_eq_left hr]
        have hne : o ≠ segPoint o x r₂ := fun h => hr₂_pos.ne' (by rw [← hd_r₂, ← h, dist_self])
        have hr1_le : r₁ ≤ dist o (segPoint o x r₂) := by rw [hd_r₂]; exact hr
        have h' := Cslib.CAT0.ray_eq_geod (r := r₁) hne hr1_le
        rwa [hd_r₂] at h'
      rw [h3, h1, h2]
      have hgg := Cslib.CAT0.geod_geod o x (div_nonneg hr₂ hx_pos.le) ((div_le_one hx_pos).mpr hge)
        (div_nonneg hr₁ hr₂_pos.le) ((div_le_one hr₂_pos).mpr hr)
      rw [hgg]
      congr 1
      field_simp [hr₂_pos.ne', hx_pos.ne']

/-- Existence of a unit-speed geodesic ray from `o` representing `ξ ∈ ∂X` in a proper complete
CAT(0) space. -/
theorem exists_rayFrom {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (ξ : VisualBoundary X) :
    ∃ r : GeodesicRay X, r.toFun 0 = o ∧ Quotient.mk (asymptoticSetoid X) r = ξ := by
  have : Cslib.CompleteCAT0Space X := toCslibCAT0
  refine Quotient.inductionOn ξ fun r' => ?_
  -- Build a convergent subsequence of radial projections onto integer closed balls.
  have hcomp_ball : ∀ k : ℕ, CompactSpace (Metric.closedBall o (k : ℝ)) := fun k =>
    isCompact_iff_compactSpace.mp (isCompact_closedBall o (k : ℝ))
  let f : ℕ → ∀ k : ℕ, Metric.closedBall o (k : ℝ) := fun n k =>
    ⟨segPoint o (r'.toFun n) (k : ℝ),
      Metric.mem_closedBall.mpr (by
        rw [dist_comm, dist_segPoint_left o (r'.toFun n) (Nat.cast_nonneg k)]
        exact min_le_left _ _)⟩
  have hseq : ∃ g : (k : ℕ) → Metric.closedBall o (k : ℝ),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 g) := by
    have h := (isCompact_univ (X := ∀ k : ℕ, Metric.closedBall o (k : ℝ))).tendsto_subseq
      (x := f) (fun _ => trivial)
    rcases h with ⟨g, _, φ, hφ, hlim⟩
    exact ⟨g, φ, hφ, hlim⟩
  rcases hseq with ⟨g, φ, hφ, hlim⟩
  have hlim_k : ∀ k : ℕ, Tendsto (fun n => segPoint o (r'.toFun (φ n)) (k : ℝ)) atTop (𝓝 (g k).1) := by
    intro k
    have h1 := (continuous_apply k).continuousAt.tendsto.comp hlim
    exact continuous_subtype_val.continuousAt.tendsto.comp h1
  have hdist_r' : ∀ n : ℕ, (φ n : ℝ) - dist o (r'.toFun 0) ≤ dist o (r'.toFun (φ n)) := by
    intro n
    have htri := dist_triangle o (r'.toFun 0) (r'.toFun (φ n))
    have hiso := r'.isometric 0 (φ n) le_rfl (Nat.cast_nonneg _)
    rw [zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at hiso
    have htri2 := dist_triangle (r'.toFun 0) o (r'.toFun (φ n))
    rw [dist_comm (r'.toFun 0) o] at htri2
    linarith
  have hdist_g : ∀ k l : ℕ, dist (g k).1 (g l).1 = |(k : ℝ) - (l : ℝ)| := by
    intro k l
    have ht1 : Tendsto (fun n => dist (segPoint o (r'.toFun (φ n)) k) (segPoint o (r'.toFun (φ n)) l))
        atTop (𝓝 (dist (g k).1 (g l).1)) :=
      (hlim_k k).dist (hlim_k l)
    have hev : ∀ᶠ (n : ℕ) in atTop,
        dist (segPoint o (r'.toFun (φ n)) k) (segPoint o (r'.toFun (φ n)) l) = |(k : ℝ) - (l : ℝ)| := by
      obtain ⟨N, hN⟩ := exists_nat_gt (max (k : ℝ) (l : ℝ) + dist o (r'.toFun 0) + 1)
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hφn : (N : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hn.trans (hφ.id_le n)
      have hbig_k : (k : ℝ) ≤ dist o (r'.toFun (φ n)) := by
        linarith [hdist_r' n, le_max_left (k : ℝ) (l : ℝ)]
      have hbig_l : (l : ℝ) ≤ dist o (r'.toFun (φ n)) := by
        linarith [hdist_r' n, le_max_right (k : ℝ) (l : ℝ)]
      rw [segPoint_eq_cslib_ray o _ (Nat.cast_nonneg k), segPoint_eq_cslib_ray o _ (Nat.cast_nonneg l),
        min_eq_left hbig_k, min_eq_left hbig_l]
      rcases le_total (k : ℝ) (l : ℝ) with hkl | hlk
      · rw [Cslib.CAT0.dist_ray_ray_self o _ (Nat.cast_nonneg k) hkl hbig_l,
          abs_of_nonpos (sub_nonpos.mpr hkl)]; ring
      · rw [dist_comm, Cslib.CAT0.dist_ray_ray_self o _ (Nat.cast_nonneg l) hlk hbig_k,
          abs_of_nonneg (sub_nonneg.mpr hlk)]
    exact tendsto_nhds_unique ht1 (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  have hg0 : (g 0).1 = o := by
    have h0 : dist (g 0).1 o ≤ 0 := by simpa using Metric.mem_closedBall.mp (g 0).2
    exact dist_eq_zero.mp (le_antisymm h0 dist_nonneg)
  have hseg_g : ∀ k l : ℕ, k ≤ l → segPoint o (g l).1 (k : ℝ) = (g k).1 := by
    intro k l hkl
    have ht1 : Tendsto (fun n => segPoint o (segPoint o (r'.toFun (φ n)) l) k)
        atTop (𝓝 (segPoint o (g l).1 k)) := by
      have hlip : Continuous (fun x : X => segPoint o x (k : ℝ)) :=
        LipschitzWith.continuous (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
          simpa using dist_segPoint_le o (Nat.cast_nonneg k) a b)
      exact hlip.continuousAt.tendsto.comp (hlim_k l)
    have heq : (fun n => segPoint o (segPoint o (r'.toFun (φ n)) l) k) =
        fun n => segPoint o (r'.toFun (φ n)) k := by
      funext n
      exact segPoint_segPoint o _ (Nat.cast_nonneg k) (by exact_mod_cast hkl)
    rw [heq] at ht1
    exact tendsto_nhds_unique ht1 (hlim_k k)
  -- Construct the unit-speed ray `r` from the coherent sequence `g`.
  let rFun : ℝ → X := fun t => if t ≤ 0 then o else segPoint o (g ⌈t⌉₊).1 t
  have hr_eq : ∀ (t : ℝ) (N : ℕ), 0 ≤ t → t ≤ (N : ℝ) → rFun t = segPoint o (g N).1 t := by
    intro t N ht htN
    by_cases h0 : t = 0
    · subst h0
      simp only [rFun, le_rfl, ↓reduceIte]
      have hd : dist o (segPoint o (g N).1 0) = 0 := by
        rw [dist_segPoint_left o _ le_rfl]; simp
      exact dist_eq_zero.mp hd
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
      simp only [rFun, not_le.mpr ht_pos, ↓reduceIte]
      have hceil_le : ⌈t⌉₊ ≤ N := Nat.ceil_le.mpr htN
      rw [← hseg_g ⌈t⌉₊ N hceil_le]
      exact segPoint_segPoint o (g N).1 ht (Nat.le_ceil t)
  let r : GeodesicRay X :=
    { toFun := rFun
      isometric := fun s t hs ht => by
        set N : ℕ := max ⌈s⌉₊ ⌈t⌉₊
        have hsN : s ≤ (N : ℝ) := (Nat.le_ceil s).trans (by exact_mod_cast le_max_left ⌈s⌉₊ ⌈t⌉₊)
        have htN : t ≤ (N : ℝ) := (Nat.le_ceil t).trans (by exact_mod_cast le_max_right ⌈s⌉₊ ⌈t⌉₊)
        rw [hr_eq s N hs hsN, hr_eq t N ht htN]
        have hdN : dist o (g N).1 = (N : ℝ) := by
          have := hdist_g 0 N
          rw [hg0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg N)] at this
          exact this
        rw [segPoint_eq_cslib_ray o _ hs, segPoint_eq_cslib_ray o _ ht, hdN,
          min_eq_left hsN, min_eq_left htN]
        rcases le_total s t with hst | hts
        · rw [Cslib.CAT0.dist_ray_ray_self o _ hs hst (by rw [hdN]; exact htN),
            abs_of_nonpos (sub_nonpos.mpr hst)]; ring
        · rw [dist_comm, Cslib.CAT0.dist_ray_ray_self o _ ht hts (by rw [hdN]; exact hsN),
            abs_of_nonneg (sub_nonneg.mpr hts)] }
  -- Bound `dist (g k) (r' k) ≤ dist o (r' 0)` via CAT(0) segment convexity.
  have hgk_asym : ∀ k : ℕ, dist (g k).1 (r'.toFun k) ≤ dist o (r'.toFun 0) := by
    intro k
    have hlim_d : Tendsto (fun n => dist (segPoint o (r'.toFun (φ n)) k) (r'.toFun k))
        atTop (𝓝 (dist (g k).1 (r'.toFun k))) :=
      (hlim_k k).dist tendsto_const_nhds
    have hbound_ev : ∀ ε : ℝ, 0 < ε →
        dist (g k).1 (r'.toFun k) ≤ dist o (r'.toFun 0) + ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt ((k : ℝ) * (dist o (r'.toFun 0) + 1) / ε + dist o (r'.toFun 0) + (k : ℝ) + 2)
      refine le_of_tendsto hlim_d ?_
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hφn : (N : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hn.trans (hφ.id_le n)
      set T : ℝ := (φ n : ℝ)
      set D : ℝ := dist o (r'.toFun T)
      have hD_ge : T - dist o (r'.toFun 0) ≤ D := hdist_r' n
      have hD_le : D ≤ T + dist o (r'.toFun 0) := by
        have htri := dist_triangle o (r'.toFun 0) (r'.toFun T)
        have hiso := r'.isometric 0 T le_rfl (Nat.cast_nonneg _)
        rw [zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at hiso
        linarith
      have hterm_nn : 0 ≤ (k : ℝ) * (dist o (r'.toFun 0) + 1) / ε :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg k) (by linarith [dist_nonneg (x := o) (y := r'.toFun 0)])) hε.le
      have hT_pos : 0 < T := by linarith [dist_nonneg (x := o) (y := r'.toFun 0), Nat.cast_nonneg (α := ℝ) k]
      have hD_pos : 0 < D := by linarith [dist_nonneg (x := o) (y := r'.toFun 0), Nat.cast_nonneg (α := ℝ) k]
      have hkD : (k : ℝ) ≤ D := by linarith [dist_nonneg (x := o) (y := r'.toFun 0)]
      have hkT : (k : ℝ) ≤ T := by linarith [dist_nonneg (x := o) (y := r'.toFun 0)]
      have hp1 : segPoint o (r'.toFun T) (k : ℝ) = Cslib.CAT0.geod o (r'.toFun T) ((k : ℝ) / D) := by
        rw [segPoint_eq_cslib_ray o _ (Nat.cast_nonneg k), min_eq_left hkD]
        exact Cslib.CAT0.ray_eq_geod (fun h => hD_pos.ne' (by change dist o (r'.toFun T) = 0; rw [h, dist_self])) hkD
      have hp2 : r'.toFun (k : ℝ) = Cslib.CAT0.geod (r'.toFun 0) (r'.toFun T) ((k : ℝ) / T) :=
        geodesicRay_eq_geod r' (Nat.cast_nonneg k) hkT hT_pos
      have hstep1 : dist (Cslib.CAT0.geod o (r'.toFun T) ((k : ℝ) / D))
          (Cslib.CAT0.geod o (r'.toFun T) ((k : ℝ) / T)) = |(k : ℝ) / D - (k : ℝ) / T| * D :=
        dist_geod_geod_self_abs o (r'.toFun T)
          (div_nonneg (Nat.cast_nonneg k) hD_pos.le) ((div_le_one hD_pos).mpr hkD)
          (div_nonneg (Nat.cast_nonneg k) hT_pos.le) ((div_le_one hT_pos).mpr hkT)
      have hstep2 : dist (Cslib.CAT0.geod o (r'.toFun T) ((k : ℝ) / T))
          (Cslib.CAT0.geod (r'.toFun 0) (r'.toFun T) ((k : ℝ) / T)) ≤
          (1 - (k : ℝ) / T) * dist o (r'.toFun 0) := by
        have hconv := dist_geod_geod_convex o (r'.toFun T) (r'.toFun 0) (r'.toFun T)
          (div_nonneg (Nat.cast_nonneg k) hT_pos.le) ((div_le_one hT_pos).mpr hkT)
        rw [dist_self, mul_zero, add_zero] at hconv
        exact hconv
      have habs_le : |(k : ℝ) / D - (k : ℝ) / T| * D ≤ (k : ℝ) * dist o (r'.toFun 0) / T := by
        have heq : (k : ℝ) / D - (k : ℝ) / T = (k : ℝ) * (T - D) / (D * T) := by
          field_simp [hD_pos.ne', hT_pos.ne']
        rw [heq, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
          abs_of_pos (mul_pos hD_pos hT_pos)]
        have hTD : |T - D| ≤ dist o (r'.toFun 0) := abs_le.mpr ⟨by linarith, by linarith⟩
        calc (k : ℝ) * |T - D| / (D * T) * D
            = (k : ℝ) * |T - D| / T := by field_simp [hD_pos.ne', hT_pos.ne']
          _ ≤ (k : ℝ) * dist o (r'.toFun 0) / T :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTD (Nat.cast_nonneg k)) hT_pos.le
      have hsmall : (k : ℝ) * dist o (r'.toFun 0) / T ≤ ε := by
        rw [div_le_iff₀ hT_pos]
        have hT_big : (k : ℝ) * (dist o (r'.toFun 0) + 1) / ε < T := by
          linarith [dist_nonneg (x := o) (y := r'.toFun 0), Nat.cast_nonneg (α := ℝ) k]
        have hmul := (div_lt_iff₀ hε).mp hT_big
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      rw [hp1, hp2]
      calc dist (Cslib.CAT0.geod o (r'.toFun T) ((k : ℝ) / D))
              (Cslib.CAT0.geod (r'.toFun 0) (r'.toFun T) ((k : ℝ) / T))
          ≤ dist (Cslib.CAT0.geod o (r'.toFun T) ((k : ℝ) / D))
              (Cslib.CAT0.geod o (r'.toFun T) ((k : ℝ) / T)) +
            dist (Cslib.CAT0.geod o (r'.toFun T) ((k : ℝ) / T))
              (Cslib.CAT0.geod (r'.toFun 0) (r'.toFun T) ((k : ℝ) / T)) := dist_triangle _ _ _
        _ ≤ ε + (1 - (k : ℝ) / T) * dist o (r'.toFun 0) := by linarith
        _ ≤ dist o (r'.toFun 0) + ε := by
            nlinarith [div_nonneg (Nat.cast_nonneg (α := ℝ) k) hT_pos.le,
              dist_nonneg (x := o) (y := r'.toFun 0)]
    by_contra hlt
    push Not at hlt
    have hε : 0 < (dist (g k).1 (r'.toFun k) - dist o (r'.toFun 0)) / 2 := by linarith
    linarith [hbound_ev _ hε]
  have hasym : IsAsymptotic r r' := by
    refine ⟨dist o (r'.toFun 0) + 2, fun t ht => ?_⟩
    set k : ℕ := ⌈t⌉₊
    have htk : t ≤ (k : ℝ) := Nat.le_ceil t
    have hkt : (k : ℝ) - t ≤ 1 := by
      have hlt : (k : ℝ) < t + 1 := Nat.ceil_lt_add_one ht
      linarith
    have hrk : r.toFun (k : ℝ) = (g k).1 := by
      rw [show r.toFun (k : ℝ) = rFun (k : ℝ) from rfl, hr_eq (k : ℝ) k (Nat.cast_nonneg k) le_rfl]
      have hdk : dist o (g k).1 = (k : ℝ) := by
        have := hdist_g 0 k
        rw [hg0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)] at this
        exact this
      exact segPoint_eq_self_of_dist_le hdk.le
    have hd1 : dist (r.toFun t) (r.toFun k) ≤ 1 := by
      rw [r.isometric t k ht (Nat.cast_nonneg k), abs_of_nonpos (sub_nonpos.mpr htk)]; linarith
    have hd2 : dist (r'.toFun k) (r'.toFun t) ≤ 1 := by
      rw [r'.isometric k t (Nat.cast_nonneg k) ht, abs_of_nonneg (sub_nonneg.mpr htk)]; linarith
    calc dist (r.toFun t) (r'.toFun t)
        ≤ dist (r.toFun t) (r.toFun k) + dist (r.toFun k) (r'.toFun k) +
            dist (r'.toFun k) (r'.toFun t) := by
          linarith [dist_triangle (r.toFun t) (r.toFun k) (r'.toFun t),
            dist_triangle (r.toFun k) (r'.toFun k) (r'.toFun t)]
      _ ≤ 1 + dist o (r'.toFun 0) + 1 := by rw [hrk] at hd1 ⊢; linarith [hgk_asym k]
      _ = dist o (r'.toFun 0) + 2 := by ring
  exact ⟨r, by simp [r, rFun], Quotient.sound hasym⟩

/-- Canonical `GeodesicRay` structure associated to `rayFrom o ξ` in a proper complete CAT(0) space. -/
noncomputable def rayFromRay {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (ξ : VisualBoundary X) : GeodesicRay X :=
  (exists_rayFrom o ξ).choose

theorem rayFromRay_zero {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (ξ : VisualBoundary X) : (rayFromRay o ξ).toFun 0 = o :=
  (exists_rayFrom o ξ).choose_spec.1

theorem rayFrom_eq_rayFromRay {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (ξ : VisualBoundary X) :
    rayFrom o ξ = (rayFromRay o ξ).toFun := by
  unfold rayFrom rayFromRay
  rw [dite_eq_left (exists_rayFrom o ξ)]

theorem rayFrom_zero {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (ξ : VisualBoundary X) : rayFrom o ξ 0 = o := by
  rw [rayFrom_eq_rayFromRay]
  exact rayFromRay_zero o ξ

theorem rayFrom_isometric {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (ξ : VisualBoundary X) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (rayFrom o ξ s) (rayFrom o ξ t) = |s - t| := by
  rw [rayFrom_eq_rayFromRay]
  exact (rayFromRay o ξ).isometric s t hs ht

theorem dist_base_rayFrom {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (ξ : VisualBoundary X) {t : ℝ} (ht : 0 ≤ t) :
    dist o (rayFrom o ξ t) = t := by
  have h := rayFrom_isometric o ξ le_rfl ht
  rw [rayFrom_zero, zero_sub, abs_neg, abs_of_nonneg ht] at h
  exact h

theorem rayFromRay_mk {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (ξ : VisualBoundary X) :
    Quotient.mk (asymptoticSetoid X) (rayFromRay o ξ) = ξ :=
  (exists_rayFrom o ξ).choose_spec.2

/-- Uniqueness of `rayFrom`: any geodesic ray starting at `o` in class `ξ` agrees with `rayFrom o ξ`
on `[0, ∞)`. -/
theorem rayFrom_unique {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (ξ : VisualBoundary X) (r : GeodesicRay X)
    (h0 : r.toFun 0 = o) (hq : Quotient.mk (asymptoticSetoid X) r = ξ) {t : ℝ} (ht : 0 ≤ t) :
    rayFrom o ξ t = r.toFun t := by
  rw [rayFrom_eq_rayFromRay]
  have hasym : IsAsymptotic (rayFromRay o ξ) r :=
    Quotient.exact ((rayFromRay_mk o ξ).trans hq.symm)
  exact geodesicRay_unique_of_asymptotic ((rayFromRay_zero o ξ).trans h0.symm) hasym ht

/-- Asymptotic distance bound between two canonical rays toward the same boundary point `ξ`:
`dist (rayFrom x ξ t) (rayFrom y ξ t) ≤ dist x y` for all `t ≥ 0`. -/
theorem dist_rayFrom_rayFrom_le {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (x y : X) (ξ : VisualBoundary X) {t : ℝ} (ht : 0 ≤ t) :
    dist (rayFrom x ξ t) (rayFrom y ξ t) ≤ dist x y := by
  rw [rayFrom_eq_rayFromRay x ξ, rayFrom_eq_rayFromRay y ξ]
  have hasym : IsAsymptotic (rayFromRay x ξ) (rayFromRay y ξ) :=
    Quotient.exact ((rayFromRay_mk x ξ).trans (rayFromRay_mk y ξ).symm)
  have hle := dist_geodesicRay_le_base_of_asymptotic hasym ht
  rwa [rayFromRay_zero x ξ, rayFromRay_zero y ξ] at hle

/-- Equivariance of `rayFrom` under surjective isometries `g : X ≃ᵢ X`. -/
theorem rayFrom_isoAct {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (g : X ≃ᵢ X) (o : X) (ξ : VisualBoundary X) {t : ℝ} (ht : 0 ≤ t) :
    rayFrom (g o) (isoActBoundary g ξ) t = g (rayFrom o ξ t) := by
  have hq : Quotient.mk (asymptoticSetoid X) ((rayFromRay o ξ).mapIso g) = isoActBoundary g ξ := by
    conv_rhs => rw [← rayFromRay_mk o ξ]
    rfl
  have h0 : ((rayFromRay o ξ).mapIso g).toFun 0 = g o := by
    simp [GeodesicRay.mapIso, rayFromRay_zero]
  rw [rayFrom_unique (g o) (isoActBoundary g ξ) _ h0 hq ht]
  simp [GeodesicRay.mapIso, rayFrom_eq_rayFromRay]

/-- `segPoint o (rayFrom o ξ r₂) r₁ = rayFrom o ξ r₁` for `0 ≤ r₁ ≤ r₂`. -/
theorem segPoint_rayFrom {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (ξ : VisualBoundary X) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    segPoint o (rayFrom o ξ r₂) r₁ = rayFrom o ξ r₁ := by
  have : Cslib.CompleteCAT0Space X := toCslibCAT0
  have hr₂ : 0 ≤ r₂ := hr₁.trans hr
  by_cases h0 : r₂ = 0
  · have hr₁0 : r₁ = 0 := le_antisymm (hr.trans h0.le) hr₁
    subst h0; subst hr₁0
    rw [rayFrom_zero, segPoint_eq_self_of_dist_le (by rw [dist_self])]
  · have hr₂_pos : 0 < r₂ := lt_of_le_of_ne hr₂ (Ne.symm h0)
    have hd : dist o (rayFrom o ξ r₂) = r₂ := dist_base_rayFrom o ξ hr₂
    have hgeod : rayFrom o ξ r₁ = Cslib.CAT0.geod o (rayFrom o ξ r₂) (r₁ / r₂) := by
      rw [rayFrom_eq_rayFromRay]
      have h := geodesicRay_eq_geod (rayFromRay o ξ) hr₁ hr hr₂_pos
      rwa [rayFromRay_zero] at h
    have hseg : segPoint o (rayFrom o ξ r₂) r₁ =
        Cslib.CAT0.geod o (rayFrom o ξ r₂) (r₁ / r₂) := by
      rw [segPoint_eq_cslib_ray o _ hr₁, hd, min_eq_left hr]
      have hne : o ≠ rayFrom o ξ r₂ := fun h => hr₂_pos.ne' (by rw [← hd, ← h, dist_self])
      have hr1_le : r₁ ≤ dist o (rayFrom o ξ r₂) := by rw [hd]; exact hr
      have h' := Cslib.CAT0.ray_eq_geod (r := r₁) hne hr1_le
      rwa [hd] at h'
    rw [hseg, hgeod]

/-! ### 2. Visual compactification topology: compactness, Hausdorffness, second-countability -/

/-- Embedding of `VisualCompactification X` into the countable product of closed balls. -/
noncomputable def visualBallEmbed {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (z : VisualCompactification X) : ∀ n : ℕ, Metric.closedBall o (n : ℝ) :=
  fun n =>
    ⟨radialPoint o z (n : ℝ), by
      rw [Metric.mem_closedBall, dist_comm]
      cases z with
      | inl x =>
        change dist o (segPoint o x (n : ℝ)) ≤ (n : ℝ)
        rw [dist_segPoint_left o x (Nat.cast_nonneg n)]
        exact min_le_left _ _
      | inr ξ =>
        change dist o (rayFrom o ξ (n : ℝ)) ≤ (n : ℝ)
        rw [dist_base_rayFrom o ξ (Nat.cast_nonneg n)]⟩

theorem visualBallEmbed_injective {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) : Function.Injective (visualBallEmbed o) := by
  intro z₁ z₂ h
  have hval : ∀ n : ℕ, radialPoint o z₁ (n : ℝ) = radialPoint o z₂ (n : ℝ) := fun n =>
    congrArg Subtype.val (congrFun h n)
  cases z₁ with
  | inl x₁ =>
    cases z₂ with
    | inl x₂ =>
      obtain ⟨N, hN⟩ := exists_nat_gt (max (dist o x₁) (dist o x₂))
      have h1 : dist o x₁ ≤ (N : ℝ) := (le_max_left _ _).trans hN.le
      have h2 : dist o x₂ ≤ (N : ℝ) := (le_max_right _ _).trans hN.le
      have hN' := hval N
      change segPoint o x₁ (N : ℝ) = segPoint o x₂ (N : ℝ) at hN'
      rw [segPoint_eq_self_of_dist_le h1, segPoint_eq_self_of_dist_le h2] at hN'
      exact congrArg Sum.inl hN'
    | inr ξ₂ =>
      obtain ⟨N, hN⟩ := exists_nat_gt (dist o x₁)
      have hN' := hval N
      change segPoint o x₁ (N : ℝ) = rayFrom o ξ₂ (N : ℝ) at hN'
      have h1 : dist o (segPoint o x₁ (N : ℝ)) = dist o x₁ := by
        rw [segPoint_eq_self_of_dist_le hN.le]
      have h2 : dist o (rayFrom o ξ₂ (N : ℝ)) = (N : ℝ) := dist_base_rayFrom o ξ₂ (Nat.cast_nonneg N)
      rw [hN'] at h1
      linarith
  | inr ξ₁ =>
    cases z₂ with
    | inl x₂ =>
      obtain ⟨N, hN⟩ := exists_nat_gt (dist o x₂)
      have hN' := hval N
      change rayFrom o ξ₁ (N : ℝ) = segPoint o x₂ (N : ℝ) at hN'
      have h1 : dist o (segPoint o x₂ (N : ℝ)) = dist o x₂ := by
        rw [segPoint_eq_self_of_dist_le hN.le]
      have h2 : dist o (rayFrom o ξ₁ (N : ℝ)) = (N : ℝ) := dist_base_rayFrom o ξ₁ (Nat.cast_nonneg N)
      rw [← hN'] at h1
      linarith
    | inr ξ₂ =>
      congr 1
      rw [← rayFromRay_mk o ξ₁, ← rayFromRay_mk o ξ₂]
      apply Quotient.sound
      refine ⟨2, fun t ht => ?_⟩
      set k : ℕ := ⌈t⌉₊
      have htk : t ≤ (k : ℝ) := Nat.le_ceil t
      have hkt : (k : ℝ) - t ≤ 1 := by linarith [Nat.ceil_lt_add_one ht]
      have hk_eq : (rayFromRay o ξ₁).toFun (k : ℝ) = (rayFromRay o ξ₂).toFun (k : ℝ) := by
        have := hval k
        change rayFrom o ξ₁ (k : ℝ) = rayFrom o ξ₂ (k : ℝ) at this
        rwa [rayFrom_eq_rayFromRay, rayFrom_eq_rayFromRay] at this
      have hd1 : dist ((rayFromRay o ξ₁).toFun t) ((rayFromRay o ξ₁).toFun k) ≤ 1 := by
        rw [(rayFromRay o ξ₁).isometric t k ht (Nat.cast_nonneg k),
          abs_of_nonpos (sub_nonpos.mpr htk)]; linarith
      have hd2 : dist ((rayFromRay o ξ₂).toFun k) ((rayFromRay o ξ₂).toFun t) ≤ 1 := by
        rw [(rayFromRay o ξ₂).isometric k t (Nat.cast_nonneg k) ht,
          abs_of_nonneg (sub_nonneg.mpr htk)]; linarith
      calc dist ((rayFromRay o ξ₁).toFun t) ((rayFromRay o ξ₂).toFun t)
          ≤ dist ((rayFromRay o ξ₁).toFun t) ((rayFromRay o ξ₁).toFun k) +
              dist ((rayFromRay o ξ₁).toFun k) ((rayFromRay o ξ₂).toFun t) := dist_triangle _ _ _
        _ = dist ((rayFromRay o ξ₁).toFun t) ((rayFromRay o ξ₁).toFun k) +
              dist ((rayFromRay o ξ₂).toFun k) ((rayFromRay o ξ₂).toFun t) := by rw [hk_eq]
        _ ≤ 1 + 1 := add_le_add hd1 hd2
        _ = 2 := by norm_num

/-- Range of `visualBallEmbed o` is the closed coherent inverse-limit set
`{ f | ∀ m ≤ n, segPoint o (f n) m = f m }`. -/
theorem range_visualBallEmbed {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) :
    Set.range (visualBallEmbed o) =
      { f : ∀ n : ℕ, Metric.closedBall o (n : ℝ) |
        ∀ m n : ℕ, m ≤ n → segPoint o (f n).1 (m : ℝ) = (f m).1 } := by
  ext f
  constructor
  · rintro ⟨z, rfl⟩ m n hmn
    cases z with
    | inl x => exact segPoint_segPoint o x (Nat.cast_nonneg m) (by exact_mod_cast hmn)
    | inr ξ => exact segPoint_rayFrom o ξ (Nat.cast_nonneg m) (by exact_mod_cast hmn)
  · intro hcoh
    by_cases hbd : ∃ N : ℕ, dist o (f N).1 < (N : ℝ)
    · rcases hbd with ⟨N, hN⟩
      refine ⟨Sum.inl (f N).1, funext fun k => Subtype.ext ?_⟩
      change segPoint o (f N).1 (k : ℝ) = (f k).1
      rcases le_total k N with hkN | hNk
      · exact hcoh k N hkN
      · have h1 := hcoh N k hNk
        have hdk : dist o (f k).1 = dist o (f N).1 := by
          have hmin : min (N : ℝ) (dist o (f k).1) = dist o (f N).1 := by
            rw [← dist_segPoint_left o (f k).1 (Nat.cast_nonneg N), h1]
          rcases le_total (N : ℝ) (dist o (f k).1) with hle | hlt
          · rw [min_eq_left hle] at hmin; linarith
          · rw [min_eq_right hlt] at hmin; exact hmin
        have hfk_eq : (f k).1 = (f N).1 := by
          rw [← h1, segPoint_eq_self_of_dist_le (by linarith)]
        rw [hfk_eq, segPoint_eq_self_of_dist_le (by linarith [(show (N : ℝ) ≤ (k : ℝ) by exact_mod_cast hNk)])]
    · push Not at hbd
      have hdist_f : ∀ k : ℕ, dist o (f k).1 = (k : ℝ) := fun k =>
        le_antisymm (by rw [dist_comm]; exact Metric.mem_closedBall.mp (f k).2) (hbd k)
      have hf0 : (f 0).1 = o := by
        have h0 : dist o (f 0).1 = 0 := by simpa using hdist_f 0
        exact (dist_eq_zero.mp h0).symm
      let rFun : ℝ → X := fun t => if t ≤ 0 then o else segPoint o (f ⌈t⌉₊).1 t
      have hr_eq : ∀ (t : ℝ) (N : ℕ), 0 ≤ t → t ≤ (N : ℝ) → rFun t = segPoint o (f N).1 t := by
        intro t N ht htN
        by_cases h0 : t = 0
        · subst h0; simp only [rFun, le_rfl, ↓reduceIte]
          have hd : dist o (segPoint o (f N).1 0) = 0 := by rw [dist_segPoint_left o _ le_rfl]; simp
          exact dist_eq_zero.mp hd
        · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
          simp only [rFun, not_le.mpr ht_pos, ↓reduceIte]
          rw [← hcoh ⌈t⌉₊ N (Nat.ceil_le.mpr htN)]
          exact segPoint_segPoint o (f N).1 ht (Nat.le_ceil t)
      let r : GeodesicRay X :=
        { toFun := rFun
          isometric := fun s t hs ht => by
            have : Cslib.CompleteCAT0Space X := toCslibCAT0
            set N : ℕ := max ⌈s⌉₊ ⌈t⌉₊
            have hsN : s ≤ (N : ℝ) := (Nat.le_ceil s).trans (by exact_mod_cast le_max_left ⌈s⌉₊ ⌈t⌉₊)
            have htN : t ≤ (N : ℝ) := (Nat.le_ceil t).trans (by exact_mod_cast le_max_right ⌈s⌉₊ ⌈t⌉₊)
            rw [hr_eq s N hs hsN, hr_eq t N ht htN, segPoint_eq_cslib_ray o _ hs,
              segPoint_eq_cslib_ray o _ ht, hdist_f N, min_eq_left hsN, min_eq_left htN]
            rcases le_total s t with hst | hts
            · rw [Cslib.CAT0.dist_ray_ray_self o _ hs hst (by rw [hdist_f N]; exact htN),
                abs_of_nonpos (sub_nonpos.mpr hst)]; ring
            · rw [dist_comm, Cslib.CAT0.dist_ray_ray_self o _ ht hts (by rw [hdist_f N]; exact hsN),
                abs_of_nonneg (sub_nonneg.mpr hts)] }
      refine ⟨Sum.inr (Quotient.mk (asymptoticSetoid X) r), funext fun k => Subtype.ext ?_⟩
      change rayFrom o (Quotient.mk (asymptoticSetoid X) r) (k : ℝ) = (f k).1
      rw [rayFrom_unique o _ r (by simp [r, rFun]) rfl (Nat.cast_nonneg k)]
      change rFun (k : ℝ) = (f k).1
      rw [hr_eq (k : ℝ) k (Nat.cast_nonneg k) le_rfl, segPoint_eq_self_of_dist_le (hdist_f k).le]

theorem isClosed_range_visualBallEmbed {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) : IsClosed (Set.range (visualBallEmbed o)) := by
  rw [range_visualBallEmbed]
  have heq : { f : ∀ n : ℕ, Metric.closedBall o (n : ℝ) |
      ∀ m n : ℕ, m ≤ n → segPoint o (f n).1 (m : ℝ) = (f m).1 } =
      ⋂ (m : ℕ), ⋂ (n : ℕ), ⋂ (_ : m ≤ n),
        { f : ∀ k : ℕ, Metric.closedBall o (k : ℝ) | segPoint o (f n).1 (m : ℝ) = (f m).1 } := by
    ext f; simp
  rw [heq]
  refine isClosed_iInter fun m => isClosed_iInter fun n => isClosed_iInter fun _ => ?_
  have hlip : Continuous (fun x : X => segPoint o x (m : ℝ)) :=
    LipschitzWith.continuous (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
      simpa using dist_segPoint_le o (Nat.cast_nonneg m) a b)
  exact isClosed_eq
    (hlip.comp (continuous_subtype_val.comp (continuous_apply n)))
    (continuous_subtype_val.comp (continuous_apply m))

/-- `visualBallEmbed o` is a topological closed embedding for `visualCompactTopology o`. -/
theorem isClosedEmbedding_visualBallEmbed {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) :
    letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
    Topology.IsClosedEmbedding (visualBallEmbed o) := by
  letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
  have hind : Topology.IsInducing (visualBallEmbed o) := by
    refine ⟨?_⟩
    change TopologicalSpace.induced (fun z (n : ℕ) => radialPoint o z (n : ℝ)) Pi.topologicalSpace =
      TopologicalSpace.induced (visualBallEmbed o) Pi.topologicalSpace
    have hpi : (Pi.topologicalSpace : TopologicalSpace (∀ n : ℕ, Metric.closedBall o (n : ℝ))) =
        TopologicalSpace.induced (fun f n => (f n).1) Pi.topologicalSpace := by
      simp only [Pi.topologicalSpace, instTopologicalSpaceSubtype, induced_iInf, induced_compose]
      rfl
    rw [hpi, induced_compose]
    rfl
  exact ⟨⟨hind, visualBallEmbed_injective o⟩, isClosed_range_visualBallEmbed o⟩

/-- Compactness of the visual compactification `X ⊕ ∂X` for a proper complete CAT(0) space. -/
theorem compactSpace_visualCompactTopology {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) :
    @CompactSpace (VisualCompactification X) (visualCompactTopology o) := by
  letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
  have hcomp_ball : ∀ n : ℕ, CompactSpace (Metric.closedBall o (n : ℝ)) := fun n =>
    isCompact_iff_compactSpace.mp (isCompact_closedBall o (n : ℝ))
  exact (isClosedEmbedding_visualBallEmbed o).compactSpace

/-- Hausdorffness of the visual compactification `X ⊕ ∂X`. -/
theorem t2Space_visualCompactTopology {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) :
    @T2Space (VisualCompactification X) (visualCompactTopology o) := by
  letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
  exact (isClosedEmbedding_visualBallEmbed o).isEmbedding.t2Space

/-- Second-countability of the visual compactification `X ⊕ ∂X`. -/
theorem secondCountable_visualCompactTopology {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) :
    @SecondCountableTopology (VisualCompactification X) (visualCompactTopology o) := by
  letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
  exact (isClosedEmbedding_visualBallEmbed o).isEmbedding.secondCountableTopology

/-- `Sum.inr : VisualBoundary X → VisualCompactification X` is a closed embedding. -/
theorem isClosedEmbedding_inr_visual {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) :
    letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
    Topology.IsClosedEmbedding (Sum.inr : VisualBoundary X → VisualCompactification X) := by
  letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  refine ⟨⟨⟨?_⟩, Sum.inr_injective⟩, ?_⟩
  · unfold visualBoundaryTopology visualCompactTopology
    rw [induced_compose]; rfl
  · have hr : Set.range (Sum.inr : VisualBoundary X → VisualCompactification X) =
        ⋂ (n : ℕ), { z : VisualCompactification X | dist o (radialPoint o z (n : ℝ)) = (n : ℝ) } := by
      ext z
      simp only [mem_range, mem_iInter, mem_setOf_eq]
      cases z with
      | inl x =>
        constructor
        · rintro ⟨_, h⟩; exact absurd h Sum.inr_ne_inl
        · intro h
          obtain ⟨N, hN⟩ := exists_nat_gt (dist o x)
          have h1 := h N
          change dist o (segPoint o x (N : ℝ)) = (N : ℝ) at h1
          rw [segPoint_eq_self_of_dist_le hN.le] at h1
          linarith
      | inr ξ =>
        exact ⟨fun _ n => dist_base_rayFrom o ξ (Nat.cast_nonneg n), fun _ => ⟨ξ, rfl⟩⟩
    rw [hr]
    refine isClosed_iInter fun n => ?_
    have hcont : Continuous (fun z : VisualCompactification X => radialPoint o z (n : ℝ)) :=
      (continuous_apply n).comp
        (continuous_induced_dom (f := fun z (m : ℕ) => radialPoint o z (m : ℝ)))
    exact isClosed_eq (continuous_const.dist hcont) continuous_const

/-- Compactness of the visual boundary `∂X`. -/
theorem compactSpace_visualBoundaryTopology {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) :
    @CompactSpace (VisualBoundary X) (visualBoundaryTopology o) := by
  letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  haveI : CompactSpace (VisualCompactification X) := compactSpace_visualCompactTopology o
  exact (isClosedEmbedding_inr_visual o).compactSpace

/-- Hausdorffness of the visual boundary `∂X`. -/
theorem t2Space_visualBoundaryTopology {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) :
    @T2Space (VisualBoundary X) (visualBoundaryTopology o) := by
  letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  haveI : T2Space (VisualCompactification X) := t2Space_visualCompactTopology o
  exact (isClosedEmbedding_inr_visual o).isEmbedding.t2Space

/-- Second-countability of the visual boundary `∂X`. -/
theorem secondCountable_visualBoundaryTopology {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) :
    @SecondCountableTopology (VisualBoundary X) (visualBoundaryTopology o) := by
  letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  haveI : SecondCountableTopology (VisualCompactification X) :=
    secondCountable_visualCompactTopology o
  exact (isClosedEmbedding_inr_visual o).isEmbedding.secondCountableTopology

/-! ### 3. Angular metric properties: bounds, monotonicity, visual lower semicontinuity, invariance -/

theorem compAngle_nonneg {X : Type*} [PseudoMetricSpace X] (o x y : X) :
    0 ≤ compAngle o x y := by
  unfold compAngle
  split_ifs
  · exact le_rfl
  · exact Real.arccos_nonneg _

theorem compAngle_le_pi {X : Type*} [PseudoMetricSpace X] (o x y : X) :
    compAngle o x y ≤ Real.pi := by
  unfold compAngle
  split_ifs
  · exact Real.pi_pos.le
  · exact Real.arccos_le_pi _

theorem compAngle_symm {X : Type*} [PseudoMetricSpace X] (o x y : X) :
    compAngle o x y = compAngle o y x := by
  unfold compAngle
  by_cases h : dist o x = 0 ∨ dist o y = 0
  · have h' : dist o y = 0 ∨ dist o x = 0 := h.symm
    simp [h, h']
  · have h' : ¬ (dist o y = 0 ∨ dist o x = 0) := fun h2 => h h2.symm
    simp only [h, h', ↓reduceIte]
    congr 1
    rw [dist_comm x y]; ring

/-- Visual continuity of `ξ ↦ rayFrom o ξ t` for every `t ≥ 0`. -/
theorem continuous_rayFrom_eval {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) {t : ℝ} (ht : 0 ≤ t) :
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
    Continuous (fun ξ : VisualBoundary X => rayFrom o ξ t) := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  set N : ℕ := ⌈t⌉₊
  have htN : t ≤ (N : ℝ) := Nat.le_ceil t
  have hcontN : Continuous (fun ξ : VisualBoundary X => rayFrom o ξ (N : ℝ)) :=
    (continuous_apply N).comp
      (continuous_induced_dom (f := fun ξ (m : ℕ) => rayFrom o ξ (m : ℝ)))
  have hlip : Continuous (fun x : X => segPoint o x t) :=
    LipschitzWith.continuous (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
      simpa using dist_segPoint_le o ht a b)
  have heq : (fun ξ : VisualBoundary X => rayFrom o ξ t) =
      (fun x : X => segPoint o x t) ∘ (fun ξ : VisualBoundary X => rayFrom o ξ (N : ℝ)) := by
    funext ξ
    exact (segPoint_rayFrom o ξ ht htN).symm
  rw [heq]
  exact hlip.comp hcontN

/-- `angDist o ξ η ∈ [0, π]`, symmetric, `angDist o ξ ξ = 0`, and visually lower semicontinuous. -/
theorem angDist_nonneg {X : Type*} [MetricSpace X] (o : X) (ξ η : VisualBoundary X) :
    0 ≤ angDist o ξ η := by
  unfold angDist
  have hbdd : BddAbove (Set.range fun t : Set.Ioi (0 : ℝ) =>
      compAngle o (rayFrom o ξ t.1) (rayFrom o η t.1)) :=
    ⟨Real.pi, fun _ ⟨t, ht⟩ => ht ▸ compAngle_le_pi _ _ _⟩
  exact (compAngle_nonneg _ _ _).trans
    (le_ciSup hbdd ⟨1, one_pos⟩)

theorem angDist_le_pi {X : Type*} [MetricSpace X] (o : X) (ξ η : VisualBoundary X) :
    angDist o ξ η ≤ Real.pi := by
  unfold angDist
  exact ciSup_le fun t => compAngle_le_pi _ _ _

theorem angDist_symm {X : Type*} [MetricSpace X] (o : X) (ξ η : VisualBoundary X) :
    angDist o ξ η = angDist o η ξ := by
  unfold angDist
  congr 1; funext t
  exact compAngle_symm _ _ _

theorem angDist_self {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (ξ : VisualBoundary X) : angDist o ξ ξ = 0 := by
  unfold angDist
  have hval : ∀ t : Set.Ioi (0 : ℝ),
      compAngle o (rayFrom o ξ t.1) (rayFrom o ξ t.1) = 0 := by
    intro t
    unfold compAngle
    have hd : dist o (rayFrom o ξ t.1) = t.1 := dist_base_rayFrom o ξ t.2.le
    rw [hd, dist_self, if_neg (by intro h; rcases h with h | h <;> exact t.2.ne' h)]
    have h1 : (t.1 ^ 2 + t.1 ^ 2 - 0 ^ 2) / (2 * t.1 * t.1) = 1 := by
      field_simp [t.2.ne']; ring
    rw [h1, Real.arccos_one]
  simp only [hval, ciSup_const]

/-- Visual lower semicontinuity of `ξ ↦ angDist o ξ η` (proved directly as a supremum of
visually continuous comparison angles, eliminating BH99 Prop II.9.5 as an external input). -/
theorem lowerSemicontinuous_angDist_left {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) (η : VisualBoundary X) :
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
    LowerSemicontinuous (fun ξ : VisualBoundary X => angDist o ξ η) := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  intro ξ y hy
  unfold angDist at hy
  have hbdd : BddAbove (Set.range fun t : Set.Ioi (0 : ℝ) =>
      compAngle o (rayFrom o ξ t.1) (rayFrom o η t.1)) :=
    ⟨Real.pi, fun _ ⟨t, ht⟩ => ht ▸ compAngle_le_pi _ _ _⟩
  rcases exists_lt_of_lt_ciSup hy with ⟨t, ht⟩
  have hcont : Continuous (fun z : VisualBoundary X =>
      compAngle o (rayFrom o z t.1) (rayFrom o η t.1)) := by
    have heq : (fun z : VisualBoundary X => compAngle o (rayFrom o z t.1) (rayFrom o η t.1)) =
        fun z => Real.arccos ((t.1 ^ 2 + t.1 ^ 2 -
          dist (rayFrom o z t.1) (rayFrom o η t.1) ^ 2) / (2 * t.1 * t.1)) := by
      funext z
      unfold compAngle
      have h1 : dist o (rayFrom o z t.1) = t.1 := dist_base_rayFrom o z t.2.le
      have h2 : dist o (rayFrom o η t.1) = t.1 := dist_base_rayFrom o η t.2.le
      rw [h1, h2, if_neg (by intro h; rcases h with h | h <;> exact t.2.ne' h)]
    rw [heq]
    exact Real.continuous_arccos.comp
      (((continuous_const.sub (((continuous_rayFrom_eval o t.2.le).dist continuous_const).pow 2))).div_const _)
  have hopen : IsOpen { z : VisualBoundary X | y < compAngle o (rayFrom o z t.1) (rayFrom o η t.1) } :=
    isOpen_lt continuous_const hcont
  filter_upwards [hopen.mem_nhds ht] with z hz
  have hbdd_z : BddAbove (Set.range fun s : Set.Ioi (0 : ℝ) =>
      compAngle o (rayFrom o z s.1) (rayFrom o η s.1)) :=
    ⟨Real.pi, fun _ ⟨s, hs⟩ => hs ▸ compAngle_le_pi _ _ _⟩
  exact hz.trans_le (le_ciSup hbdd_z t)

/-- Monotonicity of `t ↦ compAngle o (rayFrom o ξ t) (rayFrom o η t)` for `t > 0`, and convergence
to `angDist o ξ η` as `t → ∞`. -/
theorem compAngle_rayFrom_mono {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (ξ η : VisualBoundary X) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    compAngle o (rayFrom o ξ s) (rayFrom o η s) ≤ compAngle o (rayFrom o ξ t) (rayFrom o η t) := by
  have : Cslib.CompleteCAT0Space X := toCslibCAT0
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hds1 : dist o (rayFrom o ξ s) = s := dist_base_rayFrom o ξ hs.le
  have hds2 : dist o (rayFrom o η s) = s := dist_base_rayFrom o η hs.le
  have hdt1 : dist o (rayFrom o ξ t) = t := dist_base_rayFrom o ξ ht.le
  have hdt2 : dist o (rayFrom o η t) = t := dist_base_rayFrom o η ht.le
  have hratio : dist (rayFrom o ξ s) (rayFrom o η s) / s ≤
      dist (rayFrom o ξ t) (rayFrom o η t) / t := by
    have h1 : rayFrom o ξ s = Cslib.CAT0.geod o (rayFrom o ξ t) (s / t) := by
      rw [rayFrom_eq_rayFromRay]
      have h := geodesicRay_eq_geod (rayFromRay o ξ) hs.le hst ht
      rwa [rayFromRay_zero] at h
    have h2 : rayFrom o η s = Cslib.CAT0.geod o (rayFrom o η t) (s / t) := by
      rw [rayFrom_eq_rayFromRay]
      have h := geodesicRay_eq_geod (rayFromRay o η) hs.le hst ht
      rwa [rayFromRay_zero] at h
    have hle := Cslib.CAT0.dist_geod_geod_le o (rayFrom o ξ t) (rayFrom o η t)
      (div_nonneg hs.le ht.le) ((div_le_one ht).mpr hst)
    rw [← h1, ← h2] at hle
    rw [div_le_div_iff₀ hs ht]
    rw [div_mul_eq_mul_div, le_div_iff₀ ht] at hle
    linarith
  unfold compAngle
  rw [hds1, hds2, hdt1, hdt2,
    if_neg (by intro h; rcases h with h | h <;> exact hs.ne' h),
    if_neg (by intro h; rcases h with h | h <;> exact ht.ne' h)]
  apply Real.arccos_le_arccos
  have hnn_s : 0 ≤ dist (rayFrom o ξ s) (rayFrom o η s) / s := div_nonneg dist_nonneg hs.le
  have hnn_t : 0 ≤ dist (rayFrom o ξ t) (rayFrom o η t) / t := div_nonneg dist_nonneg ht.le
  have hsq : (dist (rayFrom o ξ s) (rayFrom o η s) / s) ^ 2 ≤
      (dist (rayFrom o ξ t) (rayFrom o η t) / t) ^ 2 :=
    sq_le_sq' (by linarith) hratio
  have heq_s : (s ^ 2 + s ^ 2 - dist (rayFrom o ξ s) (rayFrom o η s) ^ 2) / (2 * s * s) =
      1 - (dist (rayFrom o ξ s) (rayFrom o η s) / s) ^ 2 / 2 := by
    field_simp [hs.ne']; ring
  have heq_t : (t ^ 2 + t ^ 2 - dist (rayFrom o ξ t) (rayFrom o η t) ^ 2) / (2 * t * t) =
      1 - (dist (rayFrom o ξ t) (rayFrom o η t) / t) ^ 2 / 2 := by
    field_simp [ht.ne']; ring
  rw [heq_s, heq_t]; linarith

/-- Basepoint independence of `angDist`: `angDist o₁ ξ η = angDist o₂ ξ η` in a proper complete
CAT(0) space. -/
theorem angDist_basepoint_indep {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o₁ o₂ : X) (ξ η : VisualBoundary X) :
    angDist o₁ ξ η = angDist o₂ ξ η := by
  have hle_dir : ∀ p q : X, angDist p ξ η ≤ angDist q ξ η := by
    intro p q
    unfold angDist
    refine ciSup_le fun s => ?_
    -- Show `compAngle p (r_p ξ s) (r_p η s) ≤ angDist q ξ η` by comparing at `t → ∞`.
    have hbdd_q : BddAbove (Set.range fun t : Set.Ioi (0 : ℝ) =>
        compAngle q (rayFrom q ξ t.1) (rayFrom q η t.1)) :=
      ⟨Real.pi, fun _ ⟨t, ht⟩ => ht ▸ compAngle_le_pi _ _ _⟩
    have hlim_ratio : ∀ ε : ℝ, 0 < ε →
        dist (rayFrom p ξ s.1) (rayFrom p η s.1) / s.1 ≤
          (⨆ t : Set.Ioi (0 : ℝ), dist (rayFrom q ξ t.1) (rayFrom q η t.1) / t.1) + ε := by
      intro ε hε
      obtain ⟨T, hT⟩ := exists_nat_gt (max s.1 (2 * dist p q / ε + 1))
      have hT_pos : 0 < (T : ℝ) := lt_of_lt_of_le (lt_of_lt_of_le s.2 (le_max_left _ _)) hT.le
      have hsT : s.1 ≤ (T : ℝ) := (le_max_left _ _).trans hT.le
      have hmono : dist (rayFrom p ξ s.1) (rayFrom p η s.1) / s.1 ≤
          dist (rayFrom p ξ T) (rayFrom p η T) / T := by
        have : Cslib.CompleteCAT0Space X := toCslibCAT0
        have h1 : rayFrom p ξ s.1 = Cslib.CAT0.geod p (rayFrom p ξ T) (s.1 / T) := by
          rw [rayFrom_eq_rayFromRay]
          have h := geodesicRay_eq_geod (rayFromRay p ξ) s.2.le hsT hT_pos
          rwa [rayFromRay_zero] at h
        have h2 : rayFrom p η s.1 = Cslib.CAT0.geod p (rayFrom p η T) (s.1 / T) := by
          rw [rayFrom_eq_rayFromRay]
          have h := geodesicRay_eq_geod (rayFromRay p η) s.2.le hsT hT_pos
          rwa [rayFromRay_zero] at h
        have hle := Cslib.CAT0.dist_geod_geod_le p (rayFrom p ξ T) (rayFrom p η T)
          (div_nonneg s.2.le hT_pos.le) ((div_le_one hT_pos).mpr hsT)
        rw [← h1, ← h2] at hle
        rw [div_le_div_iff₀ s.2 hT_pos]
        rw [div_mul_eq_mul_div, le_div_iff₀ hT_pos] at hle
        linarith
      have htri : dist (rayFrom p ξ T) (rayFrom p η T) ≤
          dist (rayFrom q ξ T) (rayFrom q η T) + 2 * dist p q := by
        have d1 := dist_rayFrom_rayFrom_le p q ξ (Nat.cast_nonneg T)
        have d2 := dist_rayFrom_rayFrom_le p q η (Nat.cast_nonneg T)
        have t1 := dist_triangle (rayFrom p ξ T) (rayFrom q ξ T) (rayFrom p η T)
        have t2 := dist_triangle (rayFrom q ξ T) (rayFrom q η T) (rayFrom p η T)
        rw [dist_comm (rayFrom q η T) (rayFrom p η T)] at t2
        linarith
      have hbdd_r : BddAbove (Set.range fun t : Set.Ioi (0 : ℝ) =>
          dist (rayFrom q ξ t.1) (rayFrom q η t.1) / t.1) := by
        refine ⟨2, fun _ ⟨t, ht⟩ => ?_⟩
        rw [← ht, div_le_iff₀ t.2]
        have t1 := dist_triangle (rayFrom q ξ t.1) q (rayFrom q η t.1)
        rw [dist_comm (rayFrom q ξ t.1) q, dist_base_rayFrom q ξ t.2.le,
          dist_base_rayFrom q η t.2.le] at t1
        linarith
      have hsup := le_ciSup hbdd_r ⟨(T : ℝ), hT_pos⟩
      have hsmall : 2 * dist p q / (T : ℝ) ≤ ε := by
        rw [div_le_iff₀ hT_pos]
        have hT2 : 2 * dist p q / ε < (T : ℝ) := lt_of_lt_of_le (by linarith [le_max_right s.1 (2 * dist p q / ε + 1)]) hT.le
        have := (div_lt_iff₀ hε).mp hT2
        linarith
      calc dist (rayFrom p ξ s.1) (rayFrom p η s.1) / s.1
          ≤ dist (rayFrom p ξ T) (rayFrom p η T) / T := hmono
        _ ≤ (dist (rayFrom q ξ T) (rayFrom q η T) + 2 * dist p q) / T :=
            div_le_div_of_nonneg_right htri hT_pos.le
        _ = dist (rayFrom q ξ T) (rayFrom q η T) / T + 2 * dist p q / T := add_div _ _ _
        _ ≤ (⨆ t : Set.Ioi (0 : ℝ), dist (rayFrom q ξ t.1) (rayFrom q η t.1) / t.1) + ε :=
            add_le_add hsup hsmall
    -- Upgrade ratio inequality to `arccos` inequality.
    set L := ⨆ t : Set.Ioi (0 : ℝ), dist (rayFrom q ξ t.1) (rayFrom q η t.1) / t.1
    have hratio_le : dist (rayFrom p ξ s.1) (rayFrom p η s.1) / s.1 ≤ L := by
      by_contra hgt; push Not at hgt
      linarith [hlim_ratio ((dist (rayFrom p ξ s.1) (rayFrom p η s.1) / s.1 - L) / 2) (by linarith)]
    have hL_nonneg : 0 ≤ L := by
      have hbdd_r : BddAbove (Set.range fun t : Set.Ioi (0 : ℝ) =>
          dist (rayFrom q ξ t.1) (rayFrom q η t.1) / t.1) := by
        refine ⟨2, fun _ ⟨t, ht⟩ => ?_⟩
        rw [← ht, div_le_iff₀ t.2]
        have t1 := dist_triangle (rayFrom q ξ t.1) q (rayFrom q η t.1)
        rw [dist_comm (rayFrom q ξ t.1) q, dist_base_rayFrom q ξ t.2.le,
          dist_base_rayFrom q η t.2.le] at t1
        linarith
      exact (div_nonneg dist_nonneg zero_le_one).trans (le_ciSup hbdd_r ⟨1, one_pos⟩)
    have hL_le2 : L ≤ 2 := by
      refine ciSup_le fun t => ?_
      rw [div_le_iff₀ t.2]
      have t1 := dist_triangle (rayFrom q ξ t.1) q (rayFrom q η t.1)
      rw [dist_comm (rayFrom q ξ t.1) q, dist_base_rayFrom q ξ t.2.le,
        dist_base_rayFrom q η t.2.le] at t1
      linarith
    have hq_ge : Real.arccos (1 - L ^ 2 / 2) ≤ ⨆ t : Set.Ioi (0 : ℝ),
        compAngle q (rayFrom q ξ t.1) (rayFrom q η t.1) := by
      by_cases hL0 : L = 0
      · rw [hL0]; norm_num
        exact (compAngle_nonneg _ _ _).trans (le_ciSup hbdd_q ⟨1, one_pos⟩)
      · have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL0)
        by_contra hlt; push Not at hlt
        set A := ⨆ t : Set.Ioi (0 : ℝ), compAngle q (rayFrom q ξ t.1) (rayFrom q η t.1)
        have hcont : Continuous (fun r : ℝ => Real.arccos (1 - r ^ 2 / 2)) :=
          Real.continuous_arccos.comp (continuous_const.sub ((continuous_pow 2).div_const 2))
        rcases Metric.continuousAt_iff.mp hcont.continuousAt (Real.arccos (1 - L ^ 2 / 2) - A)
          (by linarith) with ⟨δ, hδ, hBall⟩
        have hbdd_r : BddAbove (Set.range fun t : Set.Ioi (0 : ℝ) =>
            dist (rayFrom q ξ t.1) (rayFrom q η t.1) / t.1) := ⟨2, fun _ ⟨t, ht⟩ => by
          rw [← ht, div_le_iff₀ t.2]
          have t1 := dist_triangle (rayFrom q ξ t.1) q (rayFrom q η t.1)
          rw [dist_comm (rayFrom q ξ t.1) q, dist_base_rayFrom q ξ t.2.le,
            dist_base_rayFrom q η t.2.le] at t1; linarith⟩
        rcases exists_lt_of_lt_ciSup (show L - δ / 2 < L by linarith) with ⟨t, ht⟩
        have ht_le : dist (rayFrom q ξ t.1) (rayFrom q η t.1) / t.1 ≤ L := le_ciSup hbdd_r t
        have hnear : dist (dist (rayFrom q ξ t.1) (rayFrom q η t.1) / t.1) L < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht_le)]; linarith
        have hval := hBall hnear
        rw [Real.dist_eq] at hval
        have hcomp_eq : compAngle q (rayFrom q ξ t.1) (rayFrom q η t.1) =
            Real.arccos (1 - (dist (rayFrom q ξ t.1) (rayFrom q η t.1) / t.1) ^ 2 / 2) := by
          unfold compAngle
          rw [dist_base_rayFrom q ξ t.2.le, dist_base_rayFrom q η t.2.le,
            if_neg (by intro h; rcases h with h | h <;> exact t.2.ne' h)]
          congr 1; field_simp [t.2.ne']; ring
        have hcomp_le : compAngle q (rayFrom q ξ t.1) (rayFrom q η t.1) ≤ A := le_ciSup hbdd_q t
        rw [hcomp_eq] at hcomp_le
        linarith [(abs_lt.mp hval).1]
    have hp_eq : compAngle p (rayFrom p ξ s.1) (rayFrom p η s.1) =
        Real.arccos (1 - (dist (rayFrom p ξ s.1) (rayFrom p η s.1) / s.1) ^ 2 / 2) := by
      unfold compAngle
      rw [dist_base_rayFrom p ξ s.2.le, dist_base_rayFrom p η s.2.le,
        if_neg (by intro h; rcases h with h | h <;> exact s.2.ne' h)]
      congr 1; field_simp [s.2.ne']; ring
    rw [hp_eq]
    have hsq : (dist (rayFrom p ξ s.1) (rayFrom p η s.1) / s.1) ^ 2 ≤ L ^ 2 :=
      sq_le_sq' (by linarith [div_nonneg (dist_nonneg (x := rayFrom p ξ s.1) (y := rayFrom p η s.1)) s.2.le])
        hratio_le
    exact (Real.arccos_le_arccos (by linarith)).trans hq_ge
  exact le_antisymm (hle_dir o₁ o₂) (hle_dir o₂ o₁)

/-- Isometry invariance of `angDist`. -/
theorem angDist_isoAct {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (g : X ≃ᵢ X) (ξ η : VisualBoundary X) :
    angDist o (isoActBoundary g ξ) (isoActBoundary g η) = angDist o ξ η := by
  rw [angDist_basepoint_indep o (g o)]
  unfold angDist
  congr 1; funext t
  rw [rayFrom_isoAct g o ξ t.2.le, rayFrom_isoAct g o η t.2.le]
  unfold compAngle
  simp only [g.isometry.dist_eq]

/-- If `C ⊆ X` is closed and geodesically convex, `x ∈ C`, and `ξ ∈ idealBoundary C`, then the
canonical ray `rayFrom x ξ` stays inside `C` for all `t ≥ 0`. -/
theorem rayFrom_mem_of_mem_idealBoundary {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] {C : Set X} (hC_closed : IsClosed C) (hC_conv : IsGeodConvex C)
    {x : X} (hx : x ∈ C) {ξ : VisualBoundary X} (hξ : ξ ∈ idealBoundary C)
    {t : ℝ} (ht : 0 ≤ t) :
    rayFrom x ξ t ∈ C := by
  have : Cslib.CompleteCAT0Space X := toCslibCAT0
  rcases hξ with ⟨r, hrC, hrq⟩
  -- For large `n`, `segPoint x (r n) t ∈ C` by convexity of `C`, and `segPoint x (r n) t → rayFrom x ξ t`.
  have hlim : Tendsto (fun n : ℕ => segPoint x (r.toFun n) t) atTop (𝓝 (rayFrom x ξ t)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt
      (2 * (t + 1) * (dist x (r.toFun 0) + 1) / ε + dist x (r.toFun 0) + t + 2)
    refine ⟨N, fun n hn => ?_⟩
    set T : ℝ := (n : ℝ)
    set D : ℝ := dist x (r.toFun T)
    have hT_ge : (N : ℝ) ≤ T := Nat.cast_le.mpr hn
    have hD_ge : T - dist x (r.toFun 0) ≤ D := by
      have hiso := r.isometric 0 T le_rfl (Nat.cast_nonneg n)
      rw [zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)] at hiso
      have htri := dist_triangle (r.toFun 0) x (r.toFun T)
      rw [dist_comm (r.toFun 0) x] at htri
      linarith
    have hD_le : D ≤ T + dist x (r.toFun 0) := by
      have hiso := r.isometric 0 T le_rfl (Nat.cast_nonneg n)
      rw [zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)] at hiso
      have htri := dist_triangle x (r.toFun 0) (r.toFun T)
      linarith
    have hterm_nn : 0 ≤ 2 * (t + 1) * (dist x (r.toFun 0) + 1) / ε :=
      div_nonneg (mul_nonneg (by linarith) (by linarith [dist_nonneg (x := x) (y := r.toFun 0)])) hε.le
    have hT_pos : 0 < T := by linarith [dist_nonneg (x := x) (y := r.toFun 0)]
    have hD_pos : 0 < D := by linarith [dist_nonneg (x := x) (y := r.toFun 0)]
    have htD : t ≤ D := by linarith [dist_nonneg (x := x) (y := r.toFun 0)]
    have htT : t ≤ T := by linarith [dist_nonneg (x := x) (y := r.toFun 0)]
    have hasym : IsAsymptotic (rayFromRay x ξ) r :=
      Quotient.exact ((rayFromRay_mk x ξ).trans hrq.symm)
    have hd_asym : dist (rayFrom x ξ T) (r.toFun T) ≤ dist x (r.toFun 0) := by
      rw [rayFrom_eq_rayFromRay]
      have h := dist_geodesicRay_le_base_of_asymptotic hasym (Nat.cast_nonneg n)
      rwa [rayFromRay_zero] at h
    have hp1 : segPoint x (r.toFun T) t = Cslib.CAT0.geod x (r.toFun T) (t / D) := by
      rw [segPoint_eq_cslib_ray x _ ht, min_eq_left htD]
      exact Cslib.CAT0.ray_eq_geod (fun h => hD_pos.ne' (by change dist x (r.toFun T) = 0; rw [h, dist_self])) htD
    have hp2 : rayFrom x ξ t = Cslib.CAT0.geod x (rayFrom x ξ T) (t / T) := by
      rw [rayFrom_eq_rayFromRay]
      have h := geodesicRay_eq_geod (rayFromRay x ξ) ht htT hT_pos
      rwa [rayFromRay_zero] at h
    have hs1 : dist (Cslib.CAT0.geod x (r.toFun T) (t / D)) (Cslib.CAT0.geod x (r.toFun T) (t / T)) =
        |t / D - t / T| * D :=
      dist_geod_geod_self_abs x (r.toFun T) (div_nonneg ht hD_pos.le) ((div_le_one hD_pos).mpr htD)
        (div_nonneg ht hT_pos.le) ((div_le_one hT_pos).mpr htT)
    have hs2 : dist (Cslib.CAT0.geod x (r.toFun T) (t / T)) (Cslib.CAT0.geod x (rayFrom x ξ T) (t / T)) ≤
        (t / T) * dist (r.toFun T) (rayFrom x ξ T) :=
      Cslib.CAT0.dist_geod_geod_le x (r.toFun T) (rayFrom x ξ T)
        (div_nonneg ht hT_pos.le) ((div_le_one hT_pos).mpr htT)
    have habs : |t / D - t / T| * D ≤ t * dist x (r.toFun 0) / T := by
      have heq : t / D - t / T = t * (T - D) / (D * T) := by field_simp [hD_pos.ne', hT_pos.ne']
      rw [heq, abs_div, abs_mul, abs_of_nonneg ht, abs_of_pos (mul_pos hD_pos hT_pos)]
      have hTD : |T - D| ≤ dist x (r.toFun 0) := abs_le.mpr ⟨by linarith, by linarith⟩
      calc t * |T - D| / (D * T) * D
          = t * |T - D| / T := by field_simp [hD_pos.ne', hT_pos.ne']
        _ ≤ t * dist x (r.toFun 0) / T :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTD ht) hT_pos.le
    rw [hp1, hp2]
    have htri := dist_triangle (Cslib.CAT0.geod x (r.toFun T) (t / D))
      (Cslib.CAT0.geod x (r.toFun T) (t / T)) (Cslib.CAT0.geod x (rayFrom x ξ T) (t / T))
    rw [dist_comm (r.toFun T) (rayFrom x ξ T)] at hs2
    have hsum : t * dist x (r.toFun 0) / T + (t / T) * dist x (r.toFun 0) < ε := by
      have h2 : t * dist x (r.toFun 0) / T + (t / T) * dist x (r.toFun 0) =
          2 * t * dist x (r.toFun 0) / T := by ring
      rw [h2, div_lt_iff₀ hT_pos]
      have hT_big : 2 * (t + 1) * (dist x (r.toFun 0) + 1) / ε < T := by
        linarith [dist_nonneg (x := x) (y := r.toFun 0)]
      have hmul := (div_lt_iff₀ hε).mp hT_big
      nlinarith [dist_nonneg (x := x) (y := r.toFun 0)]
    calc dist (Cslib.CAT0.geod x (r.toFun T) (t / D)) (Cslib.CAT0.geod x (rayFrom x ξ T) (t / T))
        ≤ |t / D - t / T| * D + (t / T) * dist (rayFrom x ξ T) (r.toFun T) := by linarith
      _ ≤ t * dist x (r.toFun 0) / T + (t / T) * dist x (r.toFun 0) := by
          gcongr
      _ < ε := hsum
  have hmem : ∀ n : ℕ, segPoint x (r.toFun n) t ∈ C := by
    intro n
    have hp := isPointAt_segPoint x (r.toFun n) t
    by_cases h0 : dist x (r.toFun n) = 0
    · simp only [h0, ↓reduceIte] at hp
      have hEq : segPoint x (r.toFun n) t = x := by
        unfold segPoint; rw [if_pos h0]
      rw [hEq]; exact hx
    · simp only [h0, ↓reduceIte] at hp
      exact hC_conv x hx (r.toFun n) (hrC n (Nat.cast_nonneg n)) _
        ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩ _ hp
  exact hC_closed.mem_of_tendsto hlim (Eventually.of_forall hmem)

end CatZeroRigidity
