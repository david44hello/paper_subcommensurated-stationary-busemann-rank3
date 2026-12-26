-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CatZeroRigidity.Defs.Core
public import CatZeroRigidity.External.CAT0.Angle
public import CatZeroRigidity.External.CAT0.Geodesic
public import CatZeroRigidity.External.CAT0.Toolkit
public import CatZeroRigidity.External.CAT0.Ultralimit

/-!
# Bridge from `CatZeroRigidity.CompleteCAT0Space` to the ported Cslib CAT(0) toolkit

Establishes definitional equivalence with `Cslib.CompleteCAT0Space`, proves all core properties of
`segPoint`, nearest-point projection onto closed geodesically convex sets (existence, uniqueness,
squared-distance inequality, 1-Lipschitz nonexpansiveness), exact flat rectangles, and the
Bruhat–Tits unique circumcenter / bounded-orbit fixed-point theorem from Lean's three axioms.
-/

@[expose] public section

namespace CatZeroRigidity

open Set Filter Topology
open scoped Classical

/-- Bridge instance from `CatZeroRigidity.CompleteCAT0Space` to `Cslib.CompleteCAT0Space`. -/
theorem toCslibCAT0 {X : Type*} [MetricSpace X] [h : CompleteCAT0Space X] :
    Cslib.CompleteCAT0Space X :=
  ⟨h.exists_mid⟩

/-- Equivalence of `IsPointAt` and `Cslib.CAT0.IsPointAt`. -/
theorem isPointAt_iff_cslib {X : Type*} [PseudoMetricSpace X] {x v b : X} {t : ℝ} :
    IsPointAt x v t b ↔ Cslib.CAT0.IsPointAt x v t b :=
  Iff.rfl

/-- Every geodesically convex subset is midpoint-convex in the sense of `Cslib.CAT0.MidConvex`. -/
theorem isGeodConvex_to_midConvex {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    {C : Set X} (hC : IsGeodConvex C) :
    letI : Cslib.CompleteCAT0Space X := toCslibCAT0
    Cslib.CAT0.MidConvex C := by
  letI : Cslib.CompleteCAT0Space X := toCslibCAT0
  intro x hx y hy
  exact hC x hx y hy (1 / 2) ⟨by norm_num, by norm_num⟩ (Cslib.CAT0.mid x y)
    (Cslib.CAT0.isPointAt_mid x y)

/-- `IsPointAt` implies uniqueness in a metric space. -/
theorem IsPointAt.unique {X : Type*} [MetricSpace X] {x v b₁ b₂ : X} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (h₁ : IsPointAt x v t b₁) (h₂ : IsPointAt x v t b₂) :
    b₁ = b₂ := by
  have h1 : Cslib.CAT0.IsPointAt x v t b₁ := h₁
  have h2 : Cslib.CAT0.IsPointAt x v t b₂ := h₂
  exact (h1.eq_of_dist (h2.dist_left ht.1 ht.2) (h2.dist_right ht.1 ht.2)).symm

/-- Existence of a unique geodesic interpolation point at any fraction `t ∈ [0, 1]`. -/
theorem exists_isPointAt {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    (x v : X) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ b : X, IsPointAt x v t b := by
  letI : Cslib.CompleteCAT0Space X := toCslibCAT0
  exact Cslib.CAT0.exists_isPointAt x v h0 h1

/-- `segPoint o x r` satisfies `IsPointAt o x (min 1 (max 0 (r / dist o x)))` whenever `o ≠ x`. -/
theorem isPointAt_segPoint {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    (o x : X) (r : ℝ) :
    IsPointAt o x (if dist o x = 0 then 0 else min 1 (max 0 (r / dist o x))) (segPoint o x r) := by
  unfold segPoint
  by_cases h0 : dist o x = 0
  · simp only [h0, ↓reduceIte]
    have hx : x = o := (dist_eq_zero.mp h0).symm
    subst hx
    intro z; simp
  · simp only [h0, ↓reduceIte]
    have h0' : 0 ≤ min 1 (max 0 (r / dist o x)) := le_min zero_le_one (le_max_left _ _)
    have h1' : min 1 (max 0 (r / dist o x)) ≤ 1 := min_le_left _ _
    have hex := exists_isPointAt o x h0' h1'
    rw [dif_pos hex]
    exact hex.choose_spec

/-- `segPoint o x r` equals `Cslib.CAT0.ray o x (min r (dist o x))` for `0 ≤ r`. -/
theorem segPoint_eq_cslib_ray {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    (o x : X) {r : ℝ} (hr : 0 ≤ r) :
    letI : Cslib.CompleteCAT0Space X := toCslibCAT0
    segPoint o x r = Cslib.CAT0.ray o x (min r (dist o x)) := by
  letI : Cslib.CompleteCAT0Space X := toCslibCAT0
  by_cases h0 : dist o x = 0
  · have hx : x = o := (dist_eq_zero.mp h0).symm
    subst hx
    unfold segPoint
    simp [Cslib.CAT0.ray_self]
  · have hpos : 0 < dist o x := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
    have hne : o ≠ x := fun h => h0 (by rw [h, dist_self])
    have ht_eq : min 1 (max 0 (r / dist o x)) = min r (dist o x) / dist o x := by
      have hdiv_nn : 0 ≤ r / dist o x := div_nonneg hr hpos.le
      rw [max_eq_right hdiv_nn]
      rcases le_total r (dist o x) with hle | hge
      · rw [min_eq_left hle, min_eq_right ((div_le_one hpos).mpr hle)]
      · rw [min_eq_right hge, div_self hpos.ne', min_eq_left ((one_le_div hpos).mpr hge)]
    have hray_eq : Cslib.CAT0.ray o x (min r (dist o x)) =
        Cslib.CAT0.geod o x (min r (dist o x) / dist o x) :=
      Cslib.CAT0.ray_eq_geod hne (min_le_right _ _)
    have ht0 : 0 ≤ min r (dist o x) / dist o x :=
      div_nonneg (le_min hr dist_nonneg) hpos.le
    have ht1 : min r (dist o x) / dist o x ≤ 1 :=
      (div_le_one hpos).mpr (min_le_right _ _)
    have h1 : IsPointAt o x (min r (dist o x) / dist o x) (segPoint o x r) := by
      have h := isPointAt_segPoint o x r
      simpa [h0, ht_eq] using h
    have h2 : IsPointAt o x (min r (dist o x) / dist o x)
        (Cslib.CAT0.geod o x (min r (dist o x) / dist o x)) :=
      Cslib.CAT0.isPointAt_geod o x ht0 ht1
    rw [hray_eq]
    exact IsPointAt.unique ⟨ht0, ht1⟩ h1 h2

/-- Distance from `o` to `segPoint o x r` is `min r (dist o x)` for `0 ≤ r`. -/
theorem dist_segPoint_left {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    (o x : X) {r : ℝ} (hr : 0 ≤ r) :
    dist o (segPoint o x r) = min r (dist o x) := by
  letI : Cslib.CompleteCAT0Space X := toCslibCAT0
  rw [segPoint_eq_cslib_ray o x hr]
  exact Cslib.CAT0.dist_ray o x (le_min hr dist_nonneg) (min_le_right _ _)

/-- `segPoint o x r = x` whenever `dist o x ≤ r`. -/
theorem segPoint_eq_self_of_dist_le {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    {o x : X} {r : ℝ} (h : dist o x ≤ r) :
    segPoint o x r = x := by
  letI : Cslib.CompleteCAT0Space X := toCslibCAT0
  rw [segPoint_eq_cslib_ray o x (dist_nonneg.trans h), min_eq_right h, Cslib.CAT0.ray_dist]

/-- Nearest-point projection onto a nonempty closed geodesically convex subset `C ⊆ X`:
existence, uniqueness, squared-distance angle inequality, and 1-Lipschitz nonexpansiveness. -/
theorem exists_unique_proj {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    {C : Set X} (hC_closed : IsClosed C) (hC_ne : C.Nonempty) (hC_conv : IsGeodConvex C) (x : X) :
    ∃ p ∈ C, (∀ q ∈ C, dist x p ≤ dist x q) ∧
      (∀ q ∈ C, dist x p ^ 2 + dist p q ^ 2 ≤ dist x q ^ 2) := by
  letI : Cslib.CompleteCAT0Space X := toCslibCAT0
  exact Cslib.CAT0.exists_proj C hC_closed hC_ne (isGeodConvex_to_midConvex hC_conv) x

/-- Nearest-point projection map `projConvex` onto a nonempty closed geodesically convex subset. -/
noncomputable def projConvex {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    {C : Set X} (hC_closed : IsClosed C) (hC_ne : C.Nonempty) (hC_conv : IsGeodConvex C)
    (x : X) : X :=
  (exists_unique_proj hC_closed hC_ne hC_conv x).choose

theorem projConvex_mem {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    {C : Set X} (hC_closed : IsClosed C) (hC_ne : C.Nonempty) (hC_conv : IsGeodConvex C)
    (x : X) : projConvex hC_closed hC_ne hC_conv x ∈ C :=
  (exists_unique_proj hC_closed hC_ne hC_conv x).choose_spec.1

theorem dist_projConvex_le {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    {C : Set X} (hC_closed : IsClosed C) (hC_ne : C.Nonempty) (hC_conv : IsGeodConvex C)
    (x : X) {q : X} (hq : q ∈ C) :
    dist x (projConvex hC_closed hC_ne hC_conv x) ≤ dist x q :=
  (exists_unique_proj hC_closed hC_ne hC_conv x).choose_spec.2.1 q hq

theorem dist_projConvex_sq_add_sq_le {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    {C : Set X} (hC_closed : IsClosed C) (hC_ne : C.Nonempty) (hC_conv : IsGeodConvex C)
    (x : X) {q : X} (hq : q ∈ C) :
    dist x (projConvex hC_closed hC_ne hC_conv x) ^ 2 +
      dist (projConvex hC_closed hC_ne hC_conv x) q ^ 2 ≤ dist x q ^ 2 :=
  (exists_unique_proj hC_closed hC_ne hC_conv x).choose_spec.2.2 q hq

/-- Uniqueness of nearest-point projection onto a closed geodesically convex set. -/
theorem eq_projConvex_of_dist_le {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    {C : Set X} (hC_closed : IsClosed C) (hC_ne : C.Nonempty) (hC_conv : IsGeodConvex C)
    {x p : X} (hp : p ∈ C) (hmin : ∀ q ∈ C, dist x p ≤ dist x q) :
    p = projConvex hC_closed hC_ne hC_conv x := by
  have h1 := dist_projConvex_sq_add_sq_le hC_closed hC_ne hC_conv x hp
  have h2 := hmin _ (projConvex_mem hC_closed hC_ne hC_conv x)
  have hdn1 : 0 ≤ dist x p := dist_nonneg
  have hdn2 : 0 ≤ dist x (projConvex hC_closed hC_ne hC_conv x) := dist_nonneg
  have hsq : dist x p ^ 2 ≤ dist x (projConvex hC_closed hC_ne hC_conv x) ^ 2 :=
    sq_le_sq' (by linarith) h2
  have hzero : dist (projConvex hC_closed hC_ne hC_conv x) p ^ 2 ≤ 0 := by linarith
  exact (dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hzero (sq_nonneg _)))).symm

/-- Nonexpansiveness (1-Lipschitz property) of nearest-point projection in a complete CAT(0) space. -/
theorem dist_projConvex_projConvex_le {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    {C : Set X} (hC_closed : IsClosed C) (hC_ne : C.Nonempty) (hC_conv : IsGeodConvex C)
    (x y : X) :
    dist (projConvex hC_closed hC_ne hC_conv x) (projConvex hC_closed hC_ne hC_conv y) ≤
      dist x y := by
  letI : Cslib.CompleteCAT0Space X := toCslibCAT0
  set px := projConvex hC_closed hC_ne hC_conv x
  set py := projConvex hC_closed hC_ne hC_conv y
  have hpx : px ∈ C := projConvex_mem hC_closed hC_ne hC_conv x
  have hpy : py ∈ C := projConvex_mem hC_closed hC_ne hC_conv y
  have h1 : dist x px ^ 2 + dist px py ^ 2 ≤ dist x py ^ 2 :=
    dist_projConvex_sq_add_sq_le hC_closed hC_ne hC_conv x hpy
  have h2 : dist y py ^ 2 + dist py px ^ 2 ≤ dist y px ^ 2 :=
    dist_projConvex_sq_add_sq_le hC_closed hC_ne hC_conv y hpx
  have hq : dist x py ^ 2 + dist y px ^ 2 ≤
      dist x px ^ 2 + dist y py ^ 2 + 2 * dist x y * dist px py :=
    Cslib.CAT0.dist_sq_add_dist_sq_le x py y px
  rw [dist_comm py px] at h2
  have hsq : 2 * dist px py ^ 2 ≤ 2 * dist x y * dist px py := by linarith
  by_cases h0 : dist px py = 0
  · rw [h0]; exact dist_nonneg
  · have hpos : 0 < dist px py := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
    nlinarith

/-- Exact flat rectangle distance formula from the CAT(0) CN inequality alone (eliminating any
external Flat Quadrilateral or First Variation input). -/
theorem dist_sq_of_flat_rectangle {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    {x u v y a b : X} {h δ s t : ℝ}
    (hp : dist x u = h) (hp' : dist y v = h)
    (hq : dist u v = δ) (hq' : dist x y = δ)
    (hd : h ^ 2 + δ ^ 2 ≤ dist x v ^ 2) (hd' : h ^ 2 + δ ^ 2 ≤ dist u y ^ 2)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : IsPointAt x u s a) (hb : IsPointAt y v t b) :
    dist a b ^ 2 = δ ^ 2 + (s - t) ^ 2 * h ^ 2 := by
  letI : Cslib.CompleteCAT0Space X := toCslibCAT0
  exact Cslib.CAT0.dist_sq_of_flat_of_isPointAt hp hp' hq hq' hd hd' hs0 hs1 ht0 ht1 ha hb

/-- **Bruhat–Tits unique circumcenter theorem** for any nonempty bounded subset `A` of a
complete CAT(0) space `X` (proved from the CN inequality alone). -/
theorem existsUnique_circumcenter {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    {A : Set X} (hA_ne : A.Nonempty) (hA_bdd : Bornology.IsBounded A) :
    ∃! c : X, ∀ x : X, ∀ r : ℝ, (∀ a ∈ A, dist x a ≤ r) → (∀ a ∈ A, dist c a ≤ r) := by
  letI : Cslib.CompleteCAT0Space X := toCslibCAT0
  haveI : Nonempty X := ⟨hA_ne.some⟩
  set rad : X → ℝ := fun x => sSup (dist x '' A)
  have hbdd_img : ∀ x : X, BddAbove (dist x '' A) := by
    intro x
    rcases hA_bdd.subset_closedBall x with ⟨R, hR⟩
    exact ⟨R, fun d ⟨a, ha, hda⟩ => hda ▸ (by rw [dist_comm]; exact Metric.mem_closedBall.mp (hR ha))⟩
  have hrad_nonneg : ∀ x : X, 0 ≤ rad x := by
    intro x
    rcases hA_ne with ⟨a, ha⟩
    exact dist_nonneg.trans (le_csSup (hbdd_img x) ⟨a, ha, rfl⟩)
  have hrad_le_iff : ∀ (x : X) (r : ℝ), (∀ a ∈ A, dist x a ≤ r) ↔ rad x ≤ r := by
    intro x r
    constructor
    · intro h; exact csSup_le (hA_ne.image _) (fun d ⟨a, ha, hda⟩ => hda ▸ h a ha)
    · intro h a ha; exact (le_csSup (hbdd_img x) ⟨a, ha, rfl⟩).trans h
  set R₀ : ℝ := ⨅ x : X, rad x
  have hR₀_bdd : BddBelow (Set.range rad) := ⟨0, fun _ ⟨x, hx⟩ => hx ▸ hrad_nonneg x⟩
  have hR₀_le : ∀ x : X, R₀ ≤ rad x := fun x => ciInf_le hR₀_bdd x
  have hR₀_nonneg : 0 ≤ R₀ := le_ciInf hrad_nonneg
  have hcn_rad : ∀ x y : X,
      rad (Cslib.CAT0.mid x y) ^ 2 + (1 / 4 : ℝ) * dist x y ^ 2 ≤
        (1 / 2 : ℝ) * rad x ^ 2 + (1 / 2 : ℝ) * rad y ^ 2 := by
    intro x y
    have hle : ∀ a ∈ A,
        dist (Cslib.CAT0.mid x y) a ^ 2 ≤
          (1 / 2 : ℝ) * rad x ^ 2 + (1 / 2 : ℝ) * rad y ^ 2 - (1 / 4 : ℝ) * dist x y ^ 2 := by
      intro a ha
      have hmid := Cslib.CAT0.dist_mid_sq_le x y a
      have hx : dist a x ≤ rad x := by rw [dist_comm]; exact le_csSup (hbdd_img x) ⟨a, ha, rfl⟩
      have hy : dist a y ≤ rad y := by rw [dist_comm]; exact le_csSup (hbdd_img y) ⟨a, ha, rfl⟩
      have hx2 : dist a x ^ 2 ≤ rad x ^ 2 :=
        sq_le_sq' (by linarith [dist_nonneg (x := a) (y := x), hrad_nonneg x]) hx
      have hy2 : dist a y ^ 2 ≤ rad y ^ 2 :=
        sq_le_sq' (by linarith [dist_nonneg (x := a) (y := y), hrad_nonneg y]) hy
      rw [dist_comm]
      linarith
    have hbound_nonneg : 0 ≤ (1 / 2 : ℝ) * rad x ^ 2 + (1 / 2 : ℝ) * rad y ^ 2 -
        (1 / 4 : ℝ) * dist x y ^ 2 := by
      rcases hA_ne with ⟨a, ha⟩
      exact (sq_nonneg _).trans (hle a ha)
    have hsqrt : rad (Cslib.CAT0.mid x y) ≤
        Real.sqrt ((1 / 2 : ℝ) * rad x ^ 2 + (1 / 2 : ℝ) * rad y ^ 2 -
          (1 / 4 : ℝ) * dist x y ^ 2) :=
      (hrad_le_iff _ _).mp fun a ha => Real.le_sqrt_of_sq_le (hle a ha)
    have hsr : 0 ≤ Real.sqrt ((1 / 2 : ℝ) * rad x ^ 2 + (1 / 2 : ℝ) * rad y ^ 2 -
        (1 / 4 : ℝ) * dist x y ^ 2) := Real.sqrt_nonneg _
    have hradm := hrad_nonneg (Cslib.CAT0.mid x y)
    have hsq := sq_le_sq' (by linarith) hsqrt
    rw [Real.sq_sqrt hbound_nonneg] at hsq
    linarith
  have hex_seq : ∀ n : ℕ, ∃ x : X, rad x < R₀ + 1 / (n + 1 : ℝ) := by
    intro n
    have hlt : R₀ < R₀ + 1 / (n + 1 : ℝ) := lt_add_of_pos_right R₀ (by positivity)
    rcases exists_lt_of_ciInf_lt hlt with ⟨x, hx⟩
    exact ⟨x, hx⟩
  choose u hu using hex_seq
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((8 * R₀ + 4) / (ε ^ 2))
    refine ⟨N, fun m hm n hn => ?_⟩
    have hm1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hmid_le := hcn_rad (u m) (u n)
    have hR_le : R₀ ^ 2 ≤ rad (Cslib.CAT0.mid (u m) (u n)) ^ 2 :=
      sq_le_sq' (by linarith [hR₀_nonneg, hrad_nonneg (Cslib.CAT0.mid (u m) (u n))]) (hR₀_le _)
    set δ := 1 / ((N : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le1 : δ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hum : rad (u m) ≤ R₀ + δ := (hu m).le.trans (by linarith)
    have hun : rad (u n) ≤ R₀ + δ := (hu n).le.trans (by linarith)
    have hum2 : rad (u m) ^ 2 ≤ (R₀ + δ) ^ 2 :=
      sq_le_sq' (by linarith [hrad_nonneg (u m), hR₀_nonneg]) hum
    have hun2 : rad (u n) ^ 2 ≤ (R₀ + δ) ^ 2 :=
      sq_le_sq' (by linarith [hrad_nonneg (u n), hR₀_nonneg]) hun
    have hdist2 : dist (u m) (u n) ^ 2 ≤ 4 * (2 * R₀ * δ + δ ^ 2) := by linarith
    have hδ2 : δ ^ 2 ≤ δ := by nlinarith
    have hbound : 4 * (2 * R₀ * δ + δ ^ 2) < ε ^ 2 := by
      have h1 : 4 * (2 * R₀ * δ + δ ^ 2) ≤ (8 * R₀ + 4) * δ := by nlinarith
      have hN' : (8 * R₀ + 4) / (ε ^ 2) < (N : ℝ) + 1 := lt_trans hN (by linarith)
      have h2 : (8 * R₀ + 4) * δ < ε ^ 2 := by
        dsimp [δ]
        rw [mul_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
        have h3 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN'
        linarith
      linarith
    have hlt2 : dist (u m) (u n) ^ 2 < ε ^ 2 := lt_of_le_of_lt hdist2 hbound
    nlinarith [dist_nonneg (x := u m) (y := u n)]
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨c, hc⟩
  have hrad_c : rad c = R₀ := by
    apply le_antisymm _ (hR₀_le c)
    rw [← hrad_le_iff]
    intro a ha
    have hlim : Tendsto (fun n => dist (u n) a) atTop (𝓝 (dist c a)) :=
      (continuous_id.dist continuous_const).continuousAt.tendsto.comp hc
    have hlimR : Tendsto (fun n : ℕ => R₀ + 1 / ((n : ℝ) + 1)) atTop (𝓝 (R₀ + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hlimR
    exact le_of_tendsto_of_tendsto hlim hlimR (Eventually.of_forall fun n =>
      (le_csSup (hbdd_img (u n)) ⟨a, ha, rfl⟩).trans (hu n).le)
  refine ⟨c, fun x r hr => (hrad_le_iff c r).mpr (by rw [hrad_c]; exact (hR₀_le x).trans ((hrad_le_iff x r).mp hr)), ?_⟩
  intro c' hc'
  have hrad_c' : rad c' = R₀ := by
    apply le_antisymm _ (hR₀_le c')
    rw [← hrad_le_iff]
    exact hc' c R₀ ((hrad_le_iff c R₀).mpr hrad_c.le)
  have hmid := hcn_rad c' c
  have hR_le : R₀ ^ 2 ≤ rad (Cslib.CAT0.mid c' c) ^ 2 :=
    sq_le_sq' (by linarith [hR₀_nonneg, hrad_nonneg (Cslib.CAT0.mid c' c)]) (hR₀_le _)
  rw [hrad_c, hrad_c'] at hmid
  have hdist0 : dist c' c ^ 2 ≤ 0 := by linarith
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hdist0 (sq_nonneg _)))

/-- Every isometric group action with a bounded orbit in a complete CAT(0) space fixes a point
(the unique circumcenter of that orbit). -/
theorem exists_fixedPoint_of_isBounded_orbit {X G : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [Group G] (ρ : G →* (X ≃ᵢ X)) {x₀ : X}
    (hbdd : Bornology.IsBounded (Set.range (fun g : G => ρ g x₀))) :
    ∃ c : X, ∀ g : G, ρ g c = c := by
  set A : Set X := Set.range (fun g : G => ρ g x₀)
  have hA_ne : A.Nonempty := ⟨ρ 1 x₀, 1, rfl⟩
  rcases existsUnique_circumcenter hA_ne hbdd with ⟨c, hc, huniq⟩
  refine ⟨c, fun g => huniq (ρ g c) fun x r hr a ha => ?_⟩
  rcases ha with ⟨k, rfl⟩
  have hinv : ρ (g⁻¹ * k) x₀ ∈ A := ⟨g⁻¹ * k, rfl⟩
  have h1 : dist (ρ g c) (ρ k x₀) = dist c (ρ (g⁻¹ * k) x₀) := by
    rw [map_mul, map_inv, ← (ρ g).isometry.dist_eq c _]
    simp
  rw [h1]
  have hr' : ∀ b ∈ A, dist (ρ g⁻¹ x) b ≤ r := by
    intro b ⟨m, hmb⟩
    subst hmb
    have h2 : dist (ρ g⁻¹ x) (ρ m x₀) = dist x (ρ (g * m) x₀) := by
      rw [map_mul, map_inv, ← (ρ g).isometry.dist_eq]
      simp
    rw [h2]
    exact hr _ ⟨g * m, rfl⟩
  exact hc (ρ g⁻¹ x) r hr' _ hinv

end CatZeroRigidity
