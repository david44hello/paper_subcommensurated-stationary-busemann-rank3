-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CatZeroRigidity.Defs.Subcomm
public import CatZeroRigidity.Proofs.Boundary
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.Sequences

/-!
# Proof of Lemmas 2.1–2.3, Proposition 2.4, Theorem 1.1, and Corollary 2.5(1)–(3)

Proves from Lean's three standard axioms only (using `CatZeroRigidity.Proofs.Bridge` and
`CatZeroRigidity.Proofs.Boundary` plus the explicitly parameterized published inputs):
- `lem_2_1_rankOne_isolated`: angular & Tits isolation of rank-one endpoints and rank-one joining line.
- `lem_2_2_rankOne_extract`: nondiscrete rank-one limit-set extraction (3 cases).
- `lem_2_3_commensurated_inheritance`: commensurated invariance of `Λ(K)` and `F(K)`, yielding
  either a fixed point in `Y` or non-elementary rank-one dynamics (and `ContainsF2 K`).
- `prop_2_4_mixed_factor_master`: mixed-factor master-product reduction retaining fixed-point factors
  via locality of amenability, Tits linear alternative, internal construction of the initial
  geometric `ProductReductionState`, well-founded `Nat.find` complexity minimization, `c = 0`
  proper-discontinuity exclusion, and back-conjugation of `F₂`.
- `theorem_1_1_part2_proved`: CLS-free and KL20-free sub-commensurated subgroup Tits alternative.
- `theorem_1_1_part1_proved`: unrestricted arbitrary-rank sub-commensurated subgroup Tits alternative.
- `cor_2_5_centralizer_convexCocompact_proved`, `cor_2_5_centralizer_chain`, and
  `cor_2_5_part2_and_3_proved`: full Corollary 2.5(1)–(3).
-/

@[expose] public section

namespace CatZeroRigidity

open Set Filter Topology
open scoped ENNReal BigOperators Classical Pointwise Function

/-- Centralizer subgroup `C_Γ(F) = {g ∈ Γ | ∀ s ∈ F, g * s = s * g}` of a finite subset `F ⊆ Γ`. -/
def centralizerFinset' {Γ : Type*} [Group Γ] (F : Finset Γ) : Subgroup Γ where
  carrier := { g : Γ | ∀ s ∈ F, g * s = s * g }
  mul_mem' := fun ha hb s hs => by rw [mul_assoc, hb s hs, ← mul_assoc, ha s hs, mul_assoc]
  one_mem' := fun s _ => by simp
  inv_mem' := fun {a} ha s hs => by
    have h := ha s hs
    calc a⁻¹ * s = a⁻¹ * (s * a) * a⁻¹ := by group
      _ = a⁻¹ * (a * s) * a⁻¹ := by rw [← h]
      _ = s * a⁻¹ := by group

/-! ### Private Helpers: Boundary Actions and Visual Compactification -/

private theorem isoActBoundary_one {X : Type*} [PseudoMetricSpace X] (ξ : VisualBoundary X) :
    isoActBoundary (1 : X ≃ᵢ X) ξ = ξ :=
  Quotient.inductionOn ξ fun _ => rfl

private theorem isoActBoundary_mul {X : Type*} [PseudoMetricSpace X] (g₁ g₂ : X ≃ᵢ X)
    (ξ : VisualBoundary X) :
    isoActBoundary (g₁ * g₂) ξ = isoActBoundary g₁ (isoActBoundary g₂ ξ) :=
  Quotient.inductionOn ξ fun _ => rfl

private theorem isoActBoundary_inv_apply {X : Type*} [PseudoMetricSpace X] (g : X ≃ᵢ X)
    (ξ : VisualBoundary X) :
    isoActBoundary g⁻¹ (isoActBoundary g ξ) = ξ := by
  rw [← isoActBoundary_mul, inv_mul_cancel, isoActBoundary_one]

private theorem isoActBoundary_apply_inv {X : Type*} [PseudoMetricSpace X] (g : X ≃ᵢ X)
    (ξ : VisualBoundary X) :
    isoActBoundary g (isoActBoundary g⁻¹ ξ) = ξ := by
  rw [← isoActBoundary_mul, mul_inv_cancel, isoActBoundary_one]

private theorem isoActBoundary_pow_fix {X : Type*} [PseudoMetricSpace X] (g : X ≃ᵢ X)
    (ξ : VisualBoundary X) (h : isoActBoundary g ξ = ξ) (n : ℕ) :
    isoActBoundary (g ^ n) ξ = ξ := by
  induction n with
  | zero => rw [pow_zero, isoActBoundary_one]
  | succ n ih => rw [pow_succ', isoActBoundary_mul, ih, h]

private theorem isPointAt_iso {X : Type*} [PseudoMetricSpace X] (g : X ≃ᵢ X)
    {x v b : X} {t : ℝ} (h : IsPointAt x v t b) :
    IsPointAt (g x) (g v) t (g b) := by
  intro z
  have hz : g (g⁻¹ z) = z := g.apply_symm_apply z
  rw [← hz, g.isometry.dist_eq, g.isometry.dist_eq, g.isometry.dist_eq, g.isometry.dist_eq]
  exact h (g⁻¹ z)

private theorem segPoint_iso {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    (g : X ≃ᵢ X) (o x : X) (r : ℝ) :
    segPoint (g o) (g x) r = g (segPoint o x r) := by
  let t₀ : ℝ := if dist (g o) (g x) = 0 then 0 else min 1 (max 0 (r / dist (g o) (g x)))
  have ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [t₀]
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have h1 : IsPointAt (g o) (g x) t₀ (segPoint (g o) (g x) r) := isPointAt_segPoint (g o) (g x) r
  have h2 : IsPointAt (g o) (g x) t₀ (g (segPoint o x r)) := by
    have h0 := isPointAt_iso g (isPointAt_segPoint o x r)
    rwa [← g.isometry.dist_eq o x] at h0
  exact IsPointAt.unique ht₀ h1 h2

private theorem tendsto_visualCompact_iff {Y : Type*} [MetricSpace Y] (o : Y)
    {α : Type*} {l : Filter α} {u : α → VisualCompactification Y} {w : VisualCompactification Y} :
    Tendsto u l (@nhds _ (visualCompactTopology o) w) ↔
      ∀ k : ℕ, Tendsto (fun a => radialPoint o (u a) (k : ℝ)) l (𝓝 (radialPoint o w (k : ℝ))) := by
  rw [visualCompactTopology, nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  rfl

private theorem dist_tendsto_atTop_of_tendsto_inr {Y : Type*} [MetricSpace Y]
    [CompleteCAT0Space Y] [ProperSpace Y] (o : Y) {x : ℕ → Y} {ξ : VisualBoundary Y}
    (h : Tendsto (fun n => (Sum.inl (x n) : VisualCompactification Y)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr ξ))) :
    Tendsto (fun n => dist o (x n)) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro R
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 R + 1)
  have hseg : Tendsto (fun n => segPoint o (x n) (k : ℝ)) atTop (𝓝 (rayFrom o ξ (k : ℝ))) :=
    (tendsto_visualCompact_iff o).mp h k
  have hdist : Tendsto (fun n => dist o (segPoint o (x n) (k : ℝ))) atTop
      (𝓝 (dist o (rayFrom o ξ (k : ℝ)))) :=
    ((continuous_const.dist continuous_id).tendsto _).comp hseg
  have hdist' : Tendsto (fun n => min (k : ℝ) (dist o (x n))) atTop (𝓝 (k : ℝ)) := by
    simpa only [dist_segPoint_left o _ (Nat.cast_nonneg k),
      dist_base_rayFrom o ξ (Nat.cast_nonneg k)] using hdist
  filter_upwards [hdist'.eventually (Ioi_mem_nhds (by linarith : (k : ℝ) - 1 < (k : ℝ)))] with n hn
  have hmin : min (k : ℝ) (dist o (x n)) ≤ dist o (x n) := min_le_right _ _
  have hR : R ≤ max 0 R := le_max_right _ _
  linarith

private theorem not_tendsto_inl_of_dist_atTop {Y : Type*} [MetricSpace Y]
    [CompleteCAT0Space Y] [ProperSpace Y] (o : Y) {x : ℕ → Y} {y : Y}
    (hdist : Tendsto (fun n => dist o (x n)) atTop atTop)
    (hlim : Tendsto (fun n => (Sum.inl (x n) : VisualCompactification Y)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inl y))) :
    False := by
  obtain ⟨k, hk⟩ := exists_nat_gt (dist o y + 1)
  have hseg : Tendsto (fun n => segPoint o (x n) (k : ℝ)) atTop (𝓝 (segPoint o y (k : ℝ))) :=
    (tendsto_visualCompact_iff o).mp hlim k
  have hyk : segPoint o y (k : ℝ) = y :=
    segPoint_eq_self_of_dist_le (by linarith : dist o y ≤ (k : ℝ))
  rw [hyk] at hseg
  have hd : Tendsto (fun n => dist o (segPoint o (x n) (k : ℝ))) atTop (𝓝 (dist o y)) :=
    ((continuous_const.dist continuous_id).tendsto _).comp hseg
  have hd' : Tendsto (fun n => min (k : ℝ) (dist o (x n))) atTop (𝓝 (dist o y)) := by
    simpa only [dist_segPoint_left o _ (Nat.cast_nonneg k)] using hd
  have hev1 := hd'.eventually (Iio_mem_nhds (by linarith : dist o y < (k : ℝ)))
  have hev2 := (Filter.tendsto_atTop.mp hdist) (k : ℝ)
  obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
  rw [min_eq_left hn2] at hn1
  exact lt_irrefl _ hn1

private theorem tendsto_inr_of_bounded_dist {Y : Type*} [MetricSpace Y]
    [CompleteCAT0Space Y] [ProperSpace Y] (o : Y) {x y : ℕ → Y} {ξ : VisualBoundary Y} {C : ℝ}
    (hx : Tendsto (fun n => (Sum.inl (x n) : VisualCompactification Y)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr ξ)))
    (hbdd : ∀ n : ℕ, dist (x n) (y n) ≤ C) :
    Tendsto (fun n => (Sum.inl (y n) : VisualCompactification Y)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr ξ)) := by
  let C' : ℝ := max 0 C
  have hC'0 : 0 ≤ C' := le_max_left _ _
  have hbdd' : ∀ n : ℕ, dist (x n) (y n) ≤ C' := fun n => (hbdd n).trans (le_max_right _ _)
  rw [tendsto_visualCompact_iff o]
  intro k
  change Tendsto (fun n => segPoint o (y n) (k : ℝ)) atTop (𝓝 (rayFrom o ξ (k : ℝ)))
  have hxk : Tendsto (fun n => segPoint o (x n) (k : ℝ)) atTop (𝓝 (rayFrom o ξ (k : ℝ))) :=
    (tendsto_visualCompact_iff o).mp hx k
  have hdist_x := dist_tendsto_atTop_of_tendsto_inr o hx
  rw [Metric.tendsto_nhds]
  intro ε hε
  let R_big : ℝ := max ((k : ℝ) + 1) (2 * (k : ℝ) * (3 * C' + 1) / ε) + C'
  have hev1 := (Metric.tendsto_nhds.mp hxk) (ε / 2) (half_pos hε)
  have hev2 := (Filter.tendsto_atTop.mp hdist_x) R_big
  filter_upwards [hev1, hev2] with n hn1 hn2
  letI : Cslib.CompleteCAT0Space Y := toCslibCAT0
  let Dx : ℝ := dist o (x n)
  let Dy : ℝ := dist o (y n)
  have hDy_ge : R_big - C' ≤ Dy := by
    have htri := dist_triangle o (y n) (x n)
    have hcomm := dist_comm (y n) (x n)
    linarith [hbdd' n]
  have hDx_ge : R_big - C' ≤ Dx := by linarith
  let R : ℝ := min Dx Dy
  have hR_ge : R_big - C' ≤ R := le_min hDx_ge hDy_ge
  have hk1_le : (k : ℝ) + 1 ≤ R := (le_max_left _ _).trans (by dsimp [R_big] at hR_ge; linarith)
  have hR_eps : 2 * (k : ℝ) * (3 * C' + 1) / ε ≤ R :=
    (le_max_right _ _).trans (by dsimp [R_big] at hR_ge; linarith)
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hR_pos : 0 < R := by linarith
  have hk_le_R : (k : ℝ) ≤ R := by linarith
  have hR_le_Dx : R ≤ Dx := min_le_left _ _
  have hR_le_Dy : R ≤ Dy := min_le_right _ _
  let x' : Y := Cslib.CAT0.ray o (x n) R
  let y' : Y := Cslib.CAT0.ray o (y n) R
  have hxx' : dist x' (x n) ≤ C' := by
    have heq : x n = Cslib.CAT0.ray o (x n) Dx := (Cslib.CAT0.ray_dist o (x n)).symm
    conv_lhs => rw [heq]
    rw [Cslib.CAT0.dist_ray_ray_self o (x n) hR_pos.le hR_le_Dx le_rfl]
    dsimp only [R]
    rcases min_cases Dx Dy with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]; linarith
    · rw [hmin]
      have htri := dist_triangle o (y n) (x n)
      have hcomm := dist_comm (y n) (x n)
      linarith [hbdd' n]
  have hyy' : dist y' (y n) ≤ C' := by
    have heq : y n = Cslib.CAT0.ray o (y n) Dy := (Cslib.CAT0.ray_dist o (y n)).symm
    conv_lhs => rw [heq]
    rw [Cslib.CAT0.dist_ray_ray_self o (y n) hR_pos.le hR_le_Dy le_rfl]
    dsimp only [R]
    rcases min_cases Dx Dy with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]
      have htri : Dy ≤ Dx + dist (x n) (y n) := dist_triangle o (x n) (y n)
      linarith [hbdd' n]
    · rw [hmin]; linarith
  have hx'y' : dist x' y' ≤ 3 * C' := by
    have h1 := dist_triangle x' (x n) y'
    have h2 := dist_triangle (x n) (y n) y'
    rw [dist_comm (y n) y'] at h2
    linarith [hbdd' n]
  let l : ℝ := (k : ℝ) / R
  have hl0 : 0 ≤ l := div_nonneg hk0 hR_pos.le
  have hl1 : l ≤ 1 := (div_le_iff₀ hR_pos).mpr (by linarith)
  have hlR : l * R = (k : ℝ) := div_mul_cancel₀ (k : ℝ) hR_pos.ne'
  have hgx : Cslib.CAT0.geod o x' l = segPoint o (x n) (k : ℝ) := by
    rw [Cslib.CAT0.geod_ray o (x n) hR_pos.le hR_le_Dx hl0 hl1, hlR,
      segPoint_eq_cslib_ray o (x n) hk0, min_eq_left (hk_le_R.trans hR_le_Dx)]
  have hgy : Cslib.CAT0.geod o y' l = segPoint o (y n) (k : ℝ) := by
    rw [Cslib.CAT0.geod_ray o (y n) hR_pos.le hR_le_Dy hl0 hl1, hlR,
      segPoint_eq_cslib_ray o (y n) hk0, min_eq_left (hk_le_R.trans hR_le_Dy)]
  have hseg_dist : dist (segPoint o (x n) (k : ℝ)) (segPoint o (y n) (k : ℝ)) ≤ ε / 2 := by
    rw [← hgx, ← hgy]
    have hle1 := Cslib.CAT0.dist_geod_geod_le o x' y' hl0 hl1
    have hle2 : l * dist x' y' ≤ ((k : ℝ) / R) * (3 * C' + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hl0
    have hle3 : ((k : ℝ) / R) * (3 * C' + 1) ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hR_pos]
      have h4 := (div_le_iff₀ hε).mp hR_eps
      nlinarith
    linarith
  have htri := dist_triangle (segPoint o (y n) (k : ℝ)) (segPoint o (x n) (k : ℝ))
    (rayFrom o ξ (k : ℝ))
  have hcomm := dist_comm (segPoint o (y n) (k : ℝ)) (segPoint o (x n) (k : ℝ))
  linarith

private theorem tendsto_inr_basepoint_indep {Y : Type*} [MetricSpace Y]
    [CompleteCAT0Space Y] [ProperSpace Y] (o₁ o₂ : Y) {z : ℕ → Y} {ζ : VisualBoundary Y}
    (h₁ : Tendsto (fun n => (Sum.inl (z n) : VisualCompactification Y)) atTop
      (@nhds _ (visualCompactTopology o₁) (Sum.inr ζ))) :
    Tendsto (fun n => (Sum.inl (z n) : VisualCompactification Y)) atTop
      (@nhds _ (visualCompactTopology o₂) (Sum.inr ζ)) := by
  refine Filter.tendsto_of_subseq_tendsto fun ns hns => ?_
  have h₁_sub := h₁.comp hns
  have hd₁ := dist_tendsto_atTop_of_tendsto_inr o₁ h₁_sub
  have hd₂ : Tendsto (fun n => dist o₂ (z (ns n))) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    filter_upwards [(Filter.tendsto_atTop.mp hd₁) (R + dist o₁ o₂)] with n hn
    have htri := dist_triangle o₁ o₂ (z (ns n))
    linarith
  letI : TopologicalSpace (VisualCompactification Y) := visualCompactTopology o₂
  haveI : CompactSpace (VisualCompactification Y) := compactSpace_visualCompactTopology o₂
  haveI : SecondCountableTopology (VisualCompactification Y) :=
    secondCountable_visualCompactTopology o₂
  obtain ⟨w, _, ms, hms, hw⟩ :=
    isSeqCompact_univ (x := fun n => (Sum.inl (z (ns n)) : VisualCompactification Y))
      (fun _ => trivial)
  rcases w with y | ζ'
  · exfalso
    exact not_tendsto_inl_of_dist_atTop o₂ (hd₂.comp hms.tendsto_atTop) hw
  · refine ⟨ms, ?_⟩
    suffices h_eq : ζ' = ζ by rwa [h_eq] at hw
    let w_seq : ℕ → Y := fun n => z (ns (ms n))
    have hw1 : Tendsto (fun n => (Sum.inl (w_seq n) : VisualCompactification Y)) atTop
        (@nhds _ (visualCompactTopology o₁) (Sum.inr ζ)) := h₁_sub.comp hms.tendsto_atTop
    have hw2 : Tendsto (fun n => (Sum.inl (w_seq n) : VisualCompactification Y)) atTop
        (@nhds _ (visualCompactTopology o₂) (Sum.inr ζ')) := hw
    have hdw1 := dist_tendsto_atTop_of_tendsto_inr o₁ hw1
    have hdw2 := dist_tendsto_atTop_of_tendsto_inr o₂ hw2
    have hk_bdd : ∀ k : ℕ,
        dist (rayFrom o₁ ζ (k : ℝ)) (rayFrom o₂ ζ' (k : ℝ)) ≤ 2 * dist o₁ o₂ := by
      intro k
      have ht1 : Tendsto (fun n => segPoint o₁ (w_seq n) (k : ℝ)) atTop
          (𝓝 (rayFrom o₁ ζ (k : ℝ))) := (tendsto_visualCompact_iff o₁).mp hw1 k
      have ht2 : Tendsto (fun n => segPoint o₂ (w_seq n) (k : ℝ)) atTop
          (𝓝 (rayFrom o₂ ζ' (k : ℝ))) := (tendsto_visualCompact_iff o₂).mp hw2 k
      have htd : Tendsto (fun n => dist (segPoint o₁ (w_seq n) (k : ℝ))
          (segPoint o₂ (w_seq n) (k : ℝ))) atTop
          (𝓝 (dist (rayFrom o₁ ζ (k : ℝ)) (rayFrom o₂ ζ' (k : ℝ)))) :=
        ht1.dist ht2
      refine le_of_tendsto htd ?_
      filter_upwards [(Filter.tendsto_atTop.mp hdw1) ((k : ℝ) + 1),
        (Filter.tendsto_atTop.mp hdw2) ((k : ℝ) + 1)] with n hn1 hn2
      letI : Cslib.CompleteCAT0Space Y := toCslibCAT0
      let D₁ : ℝ := dist o₁ (w_seq n)
      let D₂ : ℝ := dist o₂ (w_seq n)
      let R : ℝ := min D₁ D₂
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hR_pos : 0 < R := by
        have : (k : ℝ) + 1 ≤ R := le_min hn1 hn2
        linarith
      have hk_le_R : (k : ℝ) ≤ R := by
        have : (k : ℝ) + 1 ≤ R := le_min hn1 hn2
        linarith
      let p₁ : Y := Cslib.CAT0.ray o₁ (w_seq n) R
      let p₂ : Y := Cslib.CAT0.ray o₂ (w_seq n) R
      have hp1 : dist p₁ (w_seq n) ≤ dist o₁ o₂ := by
        have heq : w_seq n = Cslib.CAT0.ray o₁ (w_seq n) D₁ :=
          (Cslib.CAT0.ray_dist o₁ (w_seq n)).symm
        conv_lhs => rw [heq]
        rw [Cslib.CAT0.dist_ray_ray_self o₁ (w_seq n) hR_pos.le (min_le_left _ _) le_rfl]
        dsimp only [R]
        rcases min_cases D₁ D₂ with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm, sub_self]; exact dist_nonneg
        · rw [hm]; linarith [dist_triangle o₁ o₂ (w_seq n)]
      have hp2 : dist p₂ (w_seq n) ≤ dist o₁ o₂ := by
        have heq : w_seq n = Cslib.CAT0.ray o₂ (w_seq n) D₂ :=
          (Cslib.CAT0.ray_dist o₂ (w_seq n)).symm
        conv_lhs => rw [heq]
        rw [Cslib.CAT0.dist_ray_ray_self o₂ (w_seq n) hR_pos.le (min_le_right _ _) le_rfl]
        dsimp only [R]
        rcases min_cases D₁ D₂ with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; linarith [dist_triangle o₂ o₁ (w_seq n), dist_comm o₁ o₂]
        · rw [hm, sub_self]; exact dist_nonneg
      have hp12 : dist p₁ p₂ ≤ 2 * dist o₁ o₂ := by
        have htri := dist_triangle p₁ (w_seq n) p₂
        rw [dist_comm (w_seq n) p₂] at htri
        linarith
      let u : ℝ := (k : ℝ) / R
      have hu0 : 0 ≤ u := div_nonneg hk0 hR_pos.le
      have hu1 : u ≤ 1 := (div_le_iff₀ hR_pos).mpr (by linarith)
      have huR : u * R = (k : ℝ) := div_mul_cancel₀ (k : ℝ) hR_pos.ne'
      have hg1 : Cslib.CAT0.geod o₁ p₁ u = segPoint o₁ (w_seq n) (k : ℝ) := by
        rw [Cslib.CAT0.geod_ray o₁ (w_seq n) hR_pos.le (min_le_left _ _) hu0 hu1, huR,
          segPoint_eq_cslib_ray o₁ (w_seq n) hk0, min_eq_left (hk_le_R.trans (min_le_left _ _))]
      have hg2 : Cslib.CAT0.geod o₂ p₂ u = segPoint o₂ (w_seq n) (k : ℝ) := by
        rw [Cslib.CAT0.geod_ray o₂ (w_seq n) hR_pos.le (min_le_right _ _) hu0 hu1, huR,
          segPoint_eq_cslib_ray o₂ (w_seq n) hk0, min_eq_left (hk_le_R.trans (min_le_right _ _))]
      rw [← hg1, ← hg2]
      have hconv := dist_geod_geod_convex o₁ p₁ o₂ p₂ hu0 hu1
      nlinarith [dist_nonneg (x := o₁) (y := o₂)]
    rw [← rayFromRay_mk o₂ ζ', ← rayFromRay_mk o₁ ζ]
    apply Quotient.sound
    refine ⟨2 * dist o₁ o₂ + 2, fun t ht => ?_⟩
    rw [← rayFrom_eq_rayFromRay, ← rayFrom_eq_rayFromRay]
    let k : ℕ := Nat.floor t
    have hk_le : (k : ℝ) ≤ t := Nat.floor_le ht
    have ht_lt : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hd_l : dist (rayFrom o₂ ζ' t) (rayFrom o₂ ζ' (k : ℝ)) ≤ 1 := by
      rw [rayFrom_isometric o₂ ζ' ht hk0, abs_of_nonneg (by linarith)]
      linarith
    have hd_r : dist (rayFrom o₁ ζ (k : ℝ)) (rayFrom o₁ ζ t) ≤ 1 := by
      rw [rayFrom_isometric o₁ ζ hk0 ht, abs_of_nonpos (by linarith)]
      linarith
    have hmid := hk_bdd k
    rw [dist_comm (rayFrom o₁ ζ (k : ℝ))] at hmid
    have htri1 := dist_triangle (rayFrom o₂ ζ' t) (rayFrom o₂ ζ' (k : ℝ)) (rayFrom o₁ ζ t)
    have htri2 := dist_triangle (rayFrom o₂ ζ' (k : ℝ)) (rayFrom o₁ ζ (k : ℝ)) (rayFrom o₁ ζ t)
    linarith

private theorem tendsto_inr_isoAct {Y : Type*} [MetricSpace Y]
    [CompleteCAT0Space Y] [ProperSpace Y] (o : Y) (f : Y ≃ᵢ Y)
    {x : ℕ → Y} {ξ : VisualBoundary Y}
    (hx : Tendsto (fun n => (Sum.inl (x n) : VisualCompactification Y)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr ξ))) :
    Tendsto (fun n => (Sum.inl (f (x n)) : VisualCompactification Y)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr (isoActBoundary f ξ))) := by
  refine tendsto_inr_basepoint_indep (f o) o ?_
  rw [tendsto_visualCompact_iff (f o)]
  intro k
  change Tendsto (fun n => segPoint (f o) (f (x n)) (k : ℝ)) atTop
    (𝓝 (rayFrom (f o) (isoActBoundary f ξ) (k : ℝ)))
  have hseg : (fun n => segPoint (f o) (f (x n)) (k : ℝ)) =
      (fun n => f (segPoint o (x n) (k : ℝ))) :=
    funext fun n => segPoint_iso f o (x n) (k : ℝ)
  rw [hseg, rayFrom_isoAct f o ξ (Nat.cast_nonneg k)]
  exact (f.continuous.tendsto _).comp ((tendsto_visualCompact_iff o).mp hx k)

/-! ### Proof of Lemma 2.1 -/

private theorem angDist_endpoints_eq_pi {Y : Type} [MetricSpace Y] [CompleteCAT0Space Y]
    [ProperSpace Y] (o : Y) (c : GeodesicLine Y) :
    angDist o c.posEndpoint c.negEndpoint = Real.pi := by
  rw [angDist_basepoint_indep o (c.toFun 0)]
  refine le_antisymm (angDist_le_pi _ _ _) ?_
  unfold angDist
  have hbdd : BddAbove (Set.range fun t : Set.Ioi (0 : ℝ) =>
      compAngle (c.toFun 0) (rayFrom (c.toFun 0) c.posEndpoint t.1)
        (rayFrom (c.toFun 0) c.negEndpoint t.1)) :=
    ⟨Real.pi, by rintro _ ⟨t, rfl⟩; exact compAngle_le_pi _ _ _⟩
  have hle : compAngle (c.toFun 0) (rayFrom (c.toFun 0) c.posEndpoint 1)
      (rayFrom (c.toFun 0) c.negEndpoint 1) ≤
      ⨆ (t : Set.Ioi (0 : ℝ)), compAngle (c.toFun 0) (rayFrom (c.toFun 0) c.posEndpoint t.1)
        (rayFrom (c.toFun 0) c.negEndpoint t.1) :=
    le_ciSup (f := fun t : Set.Ioi (0 : ℝ) =>
      compAngle (c.toFun 0) (rayFrom (c.toFun 0) c.posEndpoint t.1)
        (rayFrom (c.toFun 0) c.negEndpoint t.1)) hbdd ⟨1, zero_lt_one⟩
  have hpos1 : rayFrom (c.toFun 0) c.posEndpoint 1 = c.toFun 1 :=
    rayFrom_unique (c.toFun 0) c.posEndpoint c.posRay rfl rfl zero_le_one
  have hneg1 : rayFrom (c.toFun 0) c.negEndpoint 1 = c.toFun (-1) :=
    rayFrom_unique (c.toFun 0) c.negEndpoint c.negRay
      (by change c.toFun (-0) = c.toFun 0; rw [neg_zero]) rfl zero_le_one
  have hcomp : compAngle (c.toFun 0) (rayFrom (c.toFun 0) c.posEndpoint 1)
      (rayFrom (c.toFun 0) c.negEndpoint 1) = Real.pi := by
    rw [hpos1, hneg1]
    unfold compAngle
    have hd1 : dist (c.toFun 0) (c.toFun 1) = 1 := by rw [c.isometric 0 1]; norm_num
    have hd2 : dist (c.toFun 0) (c.toFun (-1)) = 1 := by rw [c.isometric 0 (-1)]; norm_num
    have hd12 : dist (c.toFun 1) (c.toFun (-1)) = 2 := by rw [c.isometric 1 (-1)]; norm_num
    rw [hd1, hd2, hd12, if_neg (by norm_num)]
    have harg : ((1 : ℝ) ^ 2 + 1 ^ 2 - 2 ^ 2) / (2 * 1 * 1) = -1 := by norm_num
    rw [harg, Real.arccos_neg_one]
  rwa [hcomp] at hle

private theorem lem_2_1_pos_aux
    {Y : Type} [MetricSpace Y] [CompleteCAT0Space Y] [ProperSpace Y]
    (o : Y) (g : Y ≃ᵢ Y) (c : GeodesicLine Y) (τ : ℝ)
    (hτ : 0 < τ) (htrans : ∀ t : ℝ, g (c.toFun t) = c.toFun (t + τ))
    (hr1 : ¬ BoundsFlatHalfPlane c)
    (hBal : Bal95VisibilityInput o) :
    ∀ η : VisualBoundary Y, η ≠ c.posEndpoint →
      angDist o c.posEndpoint η = Real.pi ∧
      titsDist o c.posEndpoint η = ⊤ ∧
      ∃ l : GeodesicLine Y, l.posEndpoint = c.posEndpoint ∧ l.negEndpoint = η ∧
        ¬ BoundsFlatHalfPlane l := by
  have hg_fix : isoActBoundary g c.posEndpoint = c.posEndpoint := by
    change Quotient.mk (asymptoticSetoid Y) (c.posRay.mapIso g) =
      Quotient.mk (asymptoticSetoid Y) c.posRay
    apply Quotient.sound
    refine ⟨|τ|, fun t _ => ?_⟩
    change dist (g (c.toFun t)) (c.toFun t) ≤ |τ|
    rw [htrans t, c.isometric (t + τ) t]
    have hsub : (t + τ) - t = τ := by ring
    rw [hsub]
  have hginv_fix : isoActBoundary g⁻¹ c.posEndpoint = c.posEndpoint := by
    calc isoActBoundary g⁻¹ c.posEndpoint
      _ = isoActBoundary g⁻¹ (isoActBoundary g c.posEndpoint) := by rw [hg_fix]
      _ = c.posEndpoint := isoActBoundary_inv_apply g c.posEndpoint
  have hang_all : ∀ ζ : VisualBoundary Y, ζ ≠ c.posEndpoint →
      angDist o c.posEndpoint ζ = Real.pi := by
    intro ζ hζ
    refine le_antisymm (angDist_le_pi o c.posEndpoint ζ) ?_
    by_contra! hlt
    have hns := (hBal.north_south g c τ hτ htrans hr1).1 ζ hζ
    letI : TopologicalSpace (VisualBoundary Y) := visualBoundaryTopology o
    have hlsc : LowerSemicontinuous (fun z : VisualBoundary Y => angDist o c.posEndpoint z) := by
      have hfun : (fun z : VisualBoundary Y => angDist o c.posEndpoint z) =
          (fun z : VisualBoundary Y => angDist o z c.posEndpoint) :=
        funext fun z => angDist_symm o c.posEndpoint z
      rw [hfun]
      exact lowerSemicontinuous_angDist_left o c.posEndpoint
    have hlt' : angDist o c.posEndpoint ζ < angDist o c.posEndpoint c.negEndpoint := by
      rwa [angDist_endpoints_eq_pi o c]
    obtain ⟨n, hn⟩ := (hns.eventually (hlsc c.negEndpoint (angDist o c.posEndpoint ζ) hlt')).exists
    have heq : angDist o c.posEndpoint (isoActBoundary (g⁻¹ ^ n) ζ) = angDist o c.posEndpoint ζ := by
      calc angDist o c.posEndpoint (isoActBoundary (g⁻¹ ^ n) ζ)
        _ = angDist o (isoActBoundary (g⁻¹ ^ n) c.posEndpoint) (isoActBoundary (g⁻¹ ^ n) ζ) := by
            rw [isoActBoundary_pow_fix g⁻¹ c.posEndpoint hginv_fix n]
        _ = angDist o c.posEndpoint ζ := angDist_isoAct o (g⁻¹ ^ n) c.posEndpoint ζ
    dsimp only at hn
    rw [heq] at hn
    exact lt_irrefl _ hn
  have hno_path : ∀ ζ : VisualBoundary Y, ζ ≠ c.posEndpoint →
      ¬ ∃ γ : Set.Icc (0 : ℝ) 1 → VisualBoundary Y,
        γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = c.posEndpoint ∧
        γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ζ ∧
        (∀ t : Set.Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ s : Set.Icc (0 : ℝ) 1, |s.1 - t.1| < δ → angDist o (γ s) (γ t) < ε) := by
    rintro ζ hζ ⟨γ, hγ0, hγ1, hcont⟩
    let A : Set ℝ := { x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, γ ⟨x, hx⟩ = c.posEndpoint }
    have h0A : (0 : ℝ) ∈ A := ⟨left_mem_Icc.mpr zero_le_one, hγ0⟩
    have hAne : A.Nonempty := ⟨0, h0A⟩
    have hAbdd : BddAbove A := ⟨1, fun x ⟨hx, _⟩ => hx.2⟩
    let xstar : ℝ := sSup A
    have hx0 : 0 ≤ xstar := le_csSup hAbdd h0A
    have hx1 : xstar ≤ 1 := csSup_le hAne (fun x ⟨hx, _⟩ => hx.2)
    let tstar : Set.Icc (0 : ℝ) 1 := ⟨xstar, hx0, hx1⟩
    have hγ_star : γ tstar = c.posEndpoint := by
      obtain ⟨δ, hδ_pos, hδ⟩ := hcont tstar Real.pi Real.pi_pos
      obtain ⟨x, ⟨hx_mem, hγx⟩, hx_gt⟩ :=
        exists_lt_of_lt_csSup hAne (by linarith : xstar - δ < sSup A)
      have hx_le : x ≤ xstar := le_csSup hAbdd ⟨hx_mem, hγx⟩
      have habs : |x - tstar.1| < δ := abs_lt.mpr
        ⟨by change -δ < x - xstar; linarith, by change x - xstar < δ; linarith⟩
      have hlt := hδ ⟨x, hx_mem⟩ habs
      rw [hγx] at hlt
      by_contra hne
      rw [hang_all (γ tstar) hne] at hlt
      exact lt_irrefl _ hlt
    have hx_eq1 : xstar = 1 := by
      by_contra hne1
      have hlt1 : xstar < 1 := lt_of_le_of_ne hx1 hne1
      obtain ⟨δ, hδ_pos, hδ⟩ := hcont tstar Real.pi Real.pi_pos
      let y : ℝ := min 1 (xstar + δ / 2)
      have hy0 : 0 ≤ y := le_min zero_le_one (by linarith)
      have hy1 : y ≤ 1 := min_le_left _ _
      have hy_gt : xstar < y := lt_min hlt1 (by linarith)
      have hy_le : y ≤ xstar + δ / 2 := min_le_right _ _
      have habs : |y - tstar.1| < δ := abs_lt.mpr
        ⟨by change -δ < y - xstar; linarith, by change y - xstar < δ; linarith⟩
      have hlt := hδ ⟨y, hy0, hy1⟩ habs
      rw [hγ_star, angDist_symm] at hlt
      have hγy : γ ⟨y, hy0, hy1⟩ = c.posEndpoint := by
        by_contra hney
        rw [hang_all _ hney] at hlt
        exact lt_irrefl _ hlt
      have hyA : y ∈ A := ⟨⟨hy0, hy1⟩, hγy⟩
      have hy_le_sup : y ≤ xstar := le_csSup hAbdd hyA
      linarith
    have ht_eq : tstar = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext hx_eq1
    rw [ht_eq, hγ1] at hγ_star
    exact hζ hγ_star
  intro η hη
  have htits : titsDist o c.posEndpoint η = ⊤ := by
    unfold titsDist
    suffices hEmpty : { L : ℝ≥0∞ |
      ∃ γ : Set.Icc (0 : ℝ) 1 → VisualBoundary Y,
        γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = c.posEndpoint ∧
        γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = η ∧
        (∀ t : Set.Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ s : Set.Icc (0 : ℝ) 1, |s.1 - t.1| < δ → angDist o (γ s) (γ t) < ε) ∧
        angCurveLength o γ ≤ L } = ∅ by
      rw [hEmpty, sInf_empty]
    ext L
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨γ, h0, h1, hc, _⟩
    exact hno_path η hη ⟨γ, h0, h1, hc⟩
  refine ⟨hang_all η hη, htits, ?_⟩
  have hgt_pi : ENNReal.ofReal Real.pi < titsDist o c.posEndpoint η := by
    rw [htits]; exact ENNReal.ofReal_lt_top
  obtain ⟨l, hl_pos, hl_neg⟩ := hBal.visibility_gt_pi c.posEndpoint η hgt_pi
  refine ⟨l, hl_pos, hl_neg, ?_⟩
  rintro ⟨f, hf0, hfdist⟩
  let θ : Set.Icc (0 : ℝ) 1 → ℝ := fun u => u.1 * Real.pi
  have hθ_mem : ∀ u : Set.Icc (0 : ℝ) 1, θ u ∈ Set.Icc 0 Real.pi := fun u =>
    ⟨mul_nonneg u.2.1 Real.pi_pos.le,
      (mul_le_mul_of_nonneg_right u.2.2 Real.pi_pos.le).trans (one_mul Real.pi).le⟩
  have hθ_sin : ∀ u : Set.Icc (0 : ℝ) 1, 0 ≤ Real.sin (θ u) :=
    fun u => Real.sin_nonneg_of_mem_Icc (hθ_mem u)
  let r_ray : Set.Icc (0 : ℝ) 1 → GeodesicRay Y := fun u =>
    { toFun := fun t => f (t * Real.cos (θ u)) (t * Real.sin (θ u))
      isometric := fun s t hs ht => by
        rw [hfdist _ _ _ _ (mul_nonneg hs (hθ_sin u)) (mul_nonneg ht (hθ_sin u))]
        have hsq : (s * Real.cos (θ u) - t * Real.cos (θ u)) ^ 2 +
            (s * Real.sin (θ u) - t * Real.sin (θ u)) ^ 2 = (s - t) ^ 2 := by
          calc (s * Real.cos (θ u) - t * Real.cos (θ u)) ^ 2 +
              (s * Real.sin (θ u) - t * Real.sin (θ u)) ^ 2
            _ = (s - t) ^ 2 * (Real.cos (θ u) ^ 2 + Real.sin (θ u) ^ 2) := by ring
            _ = (s - t) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        rw [hsq, Real.sqrt_sq_eq_abs] }
  let γ : Set.Icc (0 : ℝ) 1 → VisualBoundary Y :=
    fun u => Quotient.mk (asymptoticSetoid Y) (r_ray u)
  have hγ0 : γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = c.posEndpoint := by
    rw [← hl_pos]
    change Quotient.mk (asymptoticSetoid Y) (r_ray ⟨0, left_mem_Icc.mpr zero_le_one⟩) =
      Quotient.mk (asymptoticSetoid Y) l.posRay
    apply Quotient.sound
    refine ⟨0, fun t _ => ?_⟩
    change dist (f (t * Real.cos (0 * Real.pi)) (t * Real.sin (0 * Real.pi))) (l.toFun t) ≤ 0
    rw [zero_mul, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, hf0 t, dist_self]
  have hγ1 : γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = η := by
    rw [← hl_neg]
    change Quotient.mk (asymptoticSetoid Y) (r_ray ⟨1, right_mem_Icc.mpr zero_le_one⟩) =
      Quotient.mk (asymptoticSetoid Y) l.negRay
    apply Quotient.sound
    refine ⟨0, fun t _ => ?_⟩
    change dist (f (t * Real.cos (1 * Real.pi)) (t * Real.sin (1 * Real.pi))) (l.toFun (-t)) ≤ 0
    rw [one_mul, Real.cos_pi, Real.sin_pi, mul_neg_one, mul_zero, hf0 (-t), dist_self]
  have hγ_lip : ∀ s u : Set.Icc (0 : ℝ) 1, angDist o (γ s) (γ u) ≤ Real.pi * |s.1 - u.1| := by
    intro s u
    rw [angDist_basepoint_indep o (f 0 0)]
    unfold angDist
    haveI : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
    refine ciSup_le fun t => ?_
    have hr_s : rayFrom (f 0 0) (γ s) t.1 = f (t.1 * Real.cos (θ s)) (t.1 * Real.sin (θ s)) :=
      rayFrom_unique (f 0 0) (γ s) (r_ray s)
        (by change f (0 * _) (0 * _) = f 0 0; rw [zero_mul, zero_mul]) rfl t.2.le
    have hr_u : rayFrom (f 0 0) (γ u) t.1 = f (t.1 * Real.cos (θ u)) (t.1 * Real.sin (θ u)) :=
      rayFrom_unique (f 0 0) (γ u) (r_ray u)
        (by change f (0 * _) (0 * _) = f 0 0; rw [zero_mul, zero_mul]) rfl t.2.le
    unfold compAngle
    have hds : dist (f 0 0) (rayFrom (f 0 0) (γ s) t.1) = t.1 :=
      dist_base_rayFrom (f 0 0) (γ s) t.2.le
    have hdu : dist (f 0 0) (rayFrom (f 0 0) (γ u) t.1) = t.1 :=
      dist_base_rayFrom (f 0 0) (γ u) t.2.le
    have ht_ne : t.1 ≠ 0 := t.2.ne'
    rw [hds, hdu, if_neg (by tauto), hr_s, hr_u]
    have hd_sq : dist (f (t.1 * Real.cos (θ s)) (t.1 * Real.sin (θ s)))
        (f (t.1 * Real.cos (θ u)) (t.1 * Real.sin (θ u))) ^ 2 =
        t.1 ^ 2 * (2 - 2 * Real.cos (θ s - θ u)) := by
      rw [hfdist _ _ _ _ (mul_nonneg t.2.le (hθ_sin s)) (mul_nonneg t.2.le (hθ_sin u)),
        Real.sq_sqrt (by positivity)]
      have htrig : (t.1 * Real.cos (θ s) - t.1 * Real.cos (θ u)) ^ 2 +
          (t.1 * Real.sin (θ s) - t.1 * Real.sin (θ u)) ^ 2 =
          t.1 ^ 2 * ((Real.cos (θ s) ^ 2 + Real.sin (θ s) ^ 2) +
            (Real.cos (θ u) ^ 2 + Real.sin (θ u) ^ 2) -
            2 * (Real.cos (θ s) * Real.cos (θ u) + Real.sin (θ s) * Real.sin (θ u))) := by ring
      rw [htrig, Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, ← Real.cos_sub]
      ring
    rw [hd_sq]
    have hquot : (t.1 ^ 2 + t.1 ^ 2 - t.1 ^ 2 * (2 - 2 * Real.cos (θ s - θ u))) /
        (2 * t.1 * t.1) = Real.cos |θ s - θ u| := by
      rw [Real.cos_abs]
      have h2t : (2 * t.1 * t.1 : ℝ) ≠ 0 := by positivity
      calc (t.1 ^ 2 + t.1 ^ 2 - t.1 ^ 2 * (2 - 2 * Real.cos (θ s - θ u))) / (2 * t.1 * t.1)
        _ = (2 * t.1 * t.1) * Real.cos (θ s - θ u) / (2 * t.1 * t.1) := by ring
        _ = Real.cos (θ s - θ u) := mul_div_cancel_left₀ _ h2t
    rw [hquot]
    have habs_le : |θ s - θ u| ≤ Real.pi := abs_le.mpr
      ⟨by linarith [(hθ_mem s).1, (hθ_mem u).2], by linarith [(hθ_mem s).2, (hθ_mem u).1]⟩
    rw [Real.arccos_cos (abs_nonneg _) habs_le]
    have habs_eq : |θ s - θ u| = Real.pi * |s.1 - u.1| := by
      dsimp only [θ]
      rw [← sub_mul, abs_mul, abs_of_pos Real.pi_pos, mul_comm]
    exact habs_eq.le
  refine hno_path η hη ⟨γ, hγ0, hγ1, fun t ε hε => ⟨ε / (Real.pi + 1),
    div_pos hε (by linarith [Real.pi_pos]), fun s hs => ?_⟩⟩
  have h1 := hγ_lip s t
  have h2 : (Real.pi + 1) * (ε / (Real.pi + 1)) = ε :=
    mul_div_cancel₀ ε (by linarith [Real.pi_pos])
  nlinarith [abs_nonneg (s.1 - t.1), Real.pi_pos]

/-- **Lemma 2.1** (Angular and Tits isolation of rank-one endpoints, version 1). -/
theorem lem_2_1_rankOne_isolated
    {Y : Type} [MetricSpace Y] [CompleteCAT0Space Y] [ProperSpace Y]
    (o : Y) (g : Y ≃ᵢ Y) (c : GeodesicLine Y) (τ : ℝ)
    (hτ : 0 < τ) (htrans : ∀ t : ℝ, g (c.toFun t) = c.toFun (t + τ))
    (hr1 : ¬ BoundsFlatHalfPlane c)
    (hBal : Bal95VisibilityInput o) :
    (∀ η : VisualBoundary Y, η ≠ c.posEndpoint →
      angDist o c.posEndpoint η = Real.pi ∧
      titsDist o c.posEndpoint η = ⊤ ∧
      ∃ l : GeodesicLine Y, l.posEndpoint = c.posEndpoint ∧ l.negEndpoint = η ∧
        ¬ BoundsFlatHalfPlane l) ∧
    (∀ η : VisualBoundary Y, η ≠ c.negEndpoint →
      angDist o c.negEndpoint η = Real.pi ∧
      titsDist o c.negEndpoint η = ⊤ ∧
      ∃ l : GeodesicLine Y, l.posEndpoint = c.negEndpoint ∧ l.negEndpoint = η ∧
        ¬ BoundsFlatHalfPlane l) := by
  refine ⟨lem_2_1_pos_aux o g c τ hτ htrans hr1 hBal, ?_⟩
  let c_rev : GeodesicLine Y :=
    { toFun := fun t => c.toFun (-t)
      isometric := fun s t => by
        rw [c.isometric (-s) (-t)]
        have : -s - -t = -(s - t) := by ring
        rw [this, abs_neg] }
  have htrans_rev : ∀ t : ℝ, g⁻¹ (c_rev.toFun t) = c_rev.toFun (t + τ) := by
    intro t
    change g⁻¹ (c.toFun (-t)) = c.toFun (-(t + τ))
    have hgt : g (c.toFun (-(t + τ))) = c.toFun (-t) := by
      rw [htrans (-(t + τ))]
      congr 1; ring
    rw [← hgt]
    exact g.symm_apply_apply _
  have hr1_rev : ¬ BoundsFlatHalfPlane c_rev := by
    rintro ⟨f, hf0, hfdist⟩
    refine hr1 ⟨fun s t => f (-s) t, fun t => ?_, fun s₁ s₂ t₁ t₂ ht₁ ht₂ => ?_⟩
    · dsimp only; rw [hf0 (-t)]; change c.toFun (- -t) = c.toFun t; rw [neg_neg]
    · rw [hfdist (-s₁) (-s₂) t₁ t₂ ht₁ ht₂]
      congr 1; ring
  have hend : c_rev.posEndpoint = c.negEndpoint := rfl
  rw [← hend]
  exact lem_2_1_pos_aux o g⁻¹ c_rev τ hτ htrans_rev hr1_rev hBal

/-! ### Proof of Lemma 2.2 -/

private theorem cat0_concat_ray_dist_le
    {Y : Type} [MetricSpace Y] [CompleteCAT0Space Y]
    (o xn yn : Y) {k M Kc ηM ε : ℝ}
    (hk : 0 < k) (hk_le_M : k ≤ M) (hM_pos : 0 < M)
    (hKc_pos : 0 < Kc) (h4Kc_le : 4 * Kc ≤ M)
    (hηM_eq : ηM = 4 * Kc / M) (hηM_pos : 0 < ηM) (hηM_le1 : ηM ≤ 1)
    (hk_ηM : k ^ 2 * ηM ≤ (ε / 2) ^ 2) (hε : 0 < ε)
    (hnx : M ≤ dist o xn) (hny : M ≤ dist o yn)
    (hnd : 2 * M - Kc < @dist Y _ (@Cslib.CAT0.ray Y _ toCslibCAT0 o xn M)
      (@Cslib.CAT0.ray Y _ toCslibCAT0 o yn M)) :
    letI : Cslib.CompleteCAT0Space Y := toCslibCAT0
    k ≤ dist xn o ∧ k ≤ dist xn yn ∧
    dist (Cslib.CAT0.ray xn o k) (Cslib.CAT0.ray xn yn k) ≤ ε / 2 := by
  letI : Cslib.CompleteCAT0Space Y := toCslibCAT0
  set a : ℝ := dist o xn
  set b : ℝ := dist o yn
  set d : ℝ := dist xn yn
  have ha_pos : 0 < a := hM_pos.trans_le hnx
  have hb_pos : 0 < b := hM_pos.trans_le hny
  have hcos_MM : Cslib.CAT0.cosRay o xn yn M M ≤ -1 + ηM / 2 := by
    have hsq := Cslib.CAT0.dist_ray_ray_sq o xn yn hM_pos hnx hM_pos hny
    have h2M_nonneg : 0 ≤ 2 * M - Kc := by linarith
    have hnd_sq : (2 * M - Kc) ^ 2 ≤
        dist (Cslib.CAT0.ray o xn M) (Cslib.CAT0.ray o yn M) ^ 2 := by nlinarith
    rw [hsq] at hnd_sq
    have hrew : -1 + ηM / 2 = (-2 * M ^ 2 + 4 * M * Kc) / (2 * M ^ 2) := by
      rw [hηM_eq]; field_simp [hM_pos.ne']
    rw [hrew, le_div_iff₀ (by positivity : 0 < 2 * M ^ 2)]
    nlinarith [sq_nonneg Kc]
  have hcos_ab : Cslib.CAT0.cosRay o xn yn a b ≤ -1 + ηM / 2 := by
    have h1 := Cslib.CAT0.cosRay_anti_left o xn yn hM_pos hnx le_rfl hb_pos
    have h2 := Cslib.CAT0.cosRay_anti_right o xn yn hM_pos hM_pos hny le_rfl
    linarith
  have hd_sq_lb : (a + b) ^ 2 - ηM * a * b ≤ d ^ 2 := by
    unfold Cslib.CAT0.cosRay Cslib.CAT0.pairing at hcos_ab
    have hra : Cslib.CAT0.ray o xn a = xn := Cslib.CAT0.ray_dist o xn
    have hrb : Cslib.CAT0.ray o yn b = yn := Cslib.CAT0.ray_dist o yn
    rw [hra, hrb] at hcos_ab
    have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
    have hmul := (div_le_iff₀ hab_pos).mp hcos_ab
    nlinarith
  have ha_le_d : a ≤ d := by
    have hd0 : 0 ≤ d := dist_nonneg
    have h0 : 0 ≤ (2 - ηM) * (a * b) := mul_nonneg (by linarith) (mul_pos ha_pos hb_pos).le
    have h1 : a ^ 2 ≤ d ^ 2 := by nlinarith [sq_nonneg b]
    nlinarith
  have hb_le_d : b ≤ d := by
    have hd0 : 0 ≤ d := dist_nonneg
    have h0 : 0 ≤ (2 - ηM) * (a * b) := mul_nonneg (by linarith) (mul_pos ha_pos hb_pos).le
    have h1 : b ^ 2 ≤ d ^ 2 := by nlinarith [sq_nonneg a]
    nlinarith
  have hd_pos : 0 < d := ha_pos.trans_le ha_le_d
  have hk_le_a : k ≤ a := hk_le_M.trans hnx
  have hk_le_d : k ≤ d := hk_le_a.trans ha_le_d
  have hdxno : dist xn o = a := dist_comm xn o
  have hcos_kk : 1 - Cslib.CAT0.cosRay xn o yn k k ≤ ηM / 2 := by
    have h1 : Cslib.CAT0.cosRay xn o yn a k ≤ Cslib.CAT0.cosRay xn o yn k k :=
      Cslib.CAT0.cosRay_anti_left xn o yn hk hk_le_a hdxno.symm.le hk
    have h2 : Cslib.CAT0.cosRay xn o yn a d ≤ Cslib.CAT0.cosRay xn o yn a k :=
      Cslib.CAT0.cosRay_anti_right xn o yn ha_pos hk hk_le_d le_rfl
    have hcos_ad : 1 - Cslib.CAT0.cosRay xn o yn a d ≤ ηM / 2 := by
      have hray1 : Cslib.CAT0.ray xn o a = o := by rw [← hdxno]; exact Cslib.CAT0.ray_dist xn o
      have hray2 : Cslib.CAT0.ray xn yn d = yn := Cslib.CAT0.ray_dist xn yn
      unfold Cslib.CAT0.cosRay
      rw [hray1, hray2]
      unfold Cslib.CAT0.pairing
      rw [hdxno]
      change 1 - ((a ^ 2 + d ^ 2 - b ^ 2) / 2) / (a * d) ≤ ηM / 2
      have had_pos : 0 < a * d := mul_pos ha_pos hd_pos
      have hd_ub : d ≤ a + b := by
        have htri := dist_triangle xn o yn
        rw [hdxno] at htri; exact htri
      have hnum : 2 * a * d - (a ^ 2 + d ^ 2 - b ^ 2) ≤ ηM * a * d := by
        have hmul1 : 2 * a * d ≤ 2 * a * (a + b) := by nlinarith
        have hmul2 : ηM * a * b ≤ ηM * a * d := by
          have : 0 ≤ ηM * a := mul_nonneg hηM_pos.le ha_pos.le
          nlinarith
        nlinarith
      have hdiv : (2 * a * d - (a ^ 2 + d ^ 2 - b ^ 2)) / (2 * (a * d)) ≤ ηM / 2 := by
        rw [div_le_iff₀ (by positivity : 0 < 2 * (a * d))]; linarith
      have hrew : 1 - ((a ^ 2 + d ^ 2 - b ^ 2) / 2) / (a * d) =
          (2 * a * d - (a ^ 2 + d ^ 2 - b ^ 2)) / (2 * (a * d)) := by
        field_simp [ha_pos.ne', hd_pos.ne']
      rw [hrew]; exact hdiv
    linarith
  have hray_dist : dist (Cslib.CAT0.ray xn o k) (Cslib.CAT0.ray xn yn k) ≤ ε / 2 := by
    have hsq := Cslib.CAT0.dist_ray_ray_sq xn o yn hk (by linarith) hk hk_le_d
    have hsq_le : dist (Cslib.CAT0.ray xn o k) (Cslib.CAT0.ray xn yn k) ^ 2 ≤ (ε / 2) ^ 2 := by
      calc dist (Cslib.CAT0.ray xn o k) (Cslib.CAT0.ray xn yn k) ^ 2
        _ = 2 * k ^ 2 * (1 - Cslib.CAT0.cosRay xn o yn k k) := by rw [hsq]; ring
        _ ≤ 2 * k ^ 2 * (ηM / 2) := mul_le_mul_of_nonneg_left hcos_kk (by positivity)
        _ = k ^ 2 * ηM := by ring
        _ ≤ (ε / 2) ^ 2 := hk_ηM
    have hd0 : 0 ≤ dist (Cslib.CAT0.ray xn o k) (Cslib.CAT0.ray xn yn k) := dist_nonneg
    nlinarith [half_pos hε]
  exact ⟨by linarith, hk_le_d, hray_dist⟩

private theorem tendsto_inr_concat_of_antipodal
    {Y : Type} [MetricSpace Y] [CompleteCAT0Space Y] [ProperSpace Y]
    (o : Y) (α : ℕ → (Y ≃ᵢ Y)) (y : ℕ → Y) (ξ η : VisualBoundary Y) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hu : Tendsto (fun n => (Sum.inl (α n o) : VisualCompactification Y)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr ξ)))
    (hx : Tendsto (fun n => (Sum.inl ((α n)⁻¹ o) : VisualCompactification Y)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr ξ)))
    (hy : Tendsto (fun n => (Sum.inl (y n) : VisualCompactification Y)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr η)))
    (hanti : ∀ R : ℝ, 0 ≤ R → 2 * R - 2 * C₀ ≤ dist (rayFrom o ξ R) (rayFrom o η R)) :
    Tendsto (fun n => (Sum.inl (α n (y n)) : VisualCompactification Y)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr ξ)) := by
  rw [tendsto_visualCompact_iff o]
  intro k
  change Tendsto (fun n => segPoint o (α n (y n)) (k : ℝ)) atTop (𝓝 (rayFrom o ξ (k : ℝ)))
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [Nat.cast_zero, rayFrom_zero]
    have hzero : ∀ n : ℕ, segPoint o (α n (y n)) 0 = o := fun n => by
      have hd := dist_segPoint_left o (α n (y n)) le_rfl
      rw [min_eq_left dist_nonneg, dist_comm] at hd
      exact dist_eq_zero.mp hd
    simp_rw [hzero]
    exact tendsto_const_nhds
  · have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have huk : Tendsto (fun n => segPoint o (α n o) (k : ℝ)) atTop (𝓝 (rayFrom o ξ (k : ℝ))) :=
      (tendsto_visualCompact_iff o).mp hu k
    have hdx := dist_tendsto_atTop_of_tendsto_inr o hx
    have hdy := dist_tendsto_atTop_of_tendsto_inr o hy
    rw [Metric.tendsto_nhds]
    intro ε hε
    let Kc : ℝ := 2 * C₀ + 1
    have hKc_pos : 0 < Kc := by linarith
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max (4 * Kc) (4 * (k : ℝ) ^ 2 * Kc / (ε / 2) ^ 2))
    let M : ℕ := max k M₀
    have hk_le_M : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left k M₀
    have hM_pos : 0 < (M : ℝ) := hk.trans_le hk_le_M
    have hM₀_le : (M₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right k M₀
    have h4Kc_le : 4 * Kc ≤ (M : ℝ) := ((le_max_left _ _).trans hM₀.le).trans hM₀_le
    have hkeps_le : 4 * (k : ℝ) ^ 2 * Kc / (ε / 2) ^ 2 ≤ (M : ℝ) :=
      ((le_max_right _ _).trans hM₀.le).trans hM₀_le
    let ηM : ℝ := 4 * Kc / (M : ℝ)
    have hηM_pos : 0 < ηM := div_pos (by positivity) hM_pos
    have hηM_le1 : ηM ≤ 1 := (div_le_iff₀ hM_pos).mpr (by linarith)
    have hk_ηM : (k : ℝ) ^ 2 * ηM ≤ (ε / 2) ^ 2 := by
      dsimp only [ηM]
      rw [mul_div_assoc', div_le_iff₀ hM_pos]
      have heps2 : 0 < (ε / 2) ^ 2 := by positivity
      have h1 := (div_le_iff₀ heps2).mp hkeps_le
      linarith
    have hxM : Tendsto (fun n => segPoint o ((α n)⁻¹ o) (M : ℝ)) atTop (𝓝 (rayFrom o ξ (M : ℝ))) :=
      (tendsto_visualCompact_iff o).mp hx M
    have hyM : Tendsto (fun n => segPoint o (y n) (M : ℝ)) atTop (𝓝 (rayFrom o η (M : ℝ))) :=
      (tendsto_visualCompact_iff o).mp hy M
    have hdistM : Tendsto
        (fun n => dist (segPoint o ((α n)⁻¹ o) (M : ℝ)) (segPoint o (y n) (M : ℝ))) atTop
        (𝓝 (dist (rayFrom o ξ (M : ℝ)) (rayFrom o η (M : ℝ)))) := hxM.dist hyM
    have hantiM : 2 * (M : ℝ) - Kc < dist (rayFrom o ξ (M : ℝ)) (rayFrom o η (M : ℝ)) := by
      have h := hanti (M : ℝ) hM_pos.le
      dsimp only [Kc]; linarith
    filter_upwards [(Metric.tendsto_nhds.mp huk) (ε / 2) (half_pos hε),
      (Filter.tendsto_atTop.mp hdx) (M : ℝ),
      (Filter.tendsto_atTop.mp hdy) (M : ℝ),
      hdistM.eventually (Ioi_mem_nhds hantiM)] with n hnu hnx hny hnd
    letI : Cslib.CompleteCAT0Space Y := toCslibCAT0
    let xn : Y := (α n)⁻¹ o
    have hseg_xM : segPoint o xn (M : ℝ) = Cslib.CAT0.ray o xn (M : ℝ) := by
      rw [segPoint_eq_cslib_ray o xn hM_pos.le, min_eq_left hnx]
    have hseg_yM : segPoint o (y n) (M : ℝ) = Cslib.CAT0.ray o (y n) (M : ℝ) := by
      rw [segPoint_eq_cslib_ray o (y n) hM_pos.le, min_eq_left hny]
    rw [hseg_xM, hseg_yM] at hnd
    obtain ⟨hk_le_xno, hk_le_d, hray_dist⟩ :=
      cat0_concat_ray_dist_le o xn (y n) hk hk_le_M hM_pos hKc_pos h4Kc_le rfl hηM_pos hηM_le1
        hk_ηM hε hnx hny hnd
    have hseg_eq1 : segPoint o (α n o) (k : ℝ) = α n (Cslib.CAT0.ray xn o (k : ℝ)) := by
      have hαx : α n xn = o := (α n).apply_symm_apply o
      calc segPoint o (α n o) (k : ℝ)
        _ = segPoint (α n xn) (α n o) (k : ℝ) :=
            congr_arg (fun z => segPoint z (α n o) (k : ℝ)) hαx.symm
        _ = α n (segPoint xn o (k : ℝ)) := segPoint_iso (α n) xn o (k : ℝ)
        _ = α n (Cslib.CAT0.ray xn o (k : ℝ)) := by
            rw [segPoint_eq_cslib_ray xn o hk.le, min_eq_left hk_le_xno]
    have hseg_eq2 : segPoint o (α n (y n)) (k : ℝ) = α n (Cslib.CAT0.ray xn (y n) (k : ℝ)) := by
      have hαx : α n xn = o := (α n).apply_symm_apply o
      calc segPoint o (α n (y n)) (k : ℝ)
        _ = segPoint (α n xn) (α n (y n)) (k : ℝ) :=
            congr_arg (fun z => segPoint z (α n (y n)) (k : ℝ)) hαx.symm
        _ = α n (segPoint xn (y n) (k : ℝ)) := segPoint_iso (α n) xn (y n) (k : ℝ)
        _ = α n (Cslib.CAT0.ray xn (y n) (k : ℝ)) := by
            rw [segPoint_eq_cslib_ray xn (y n) hk.le, min_eq_left hk_le_d]
    have hseg_le : dist (segPoint o (α n o) (k : ℝ)) (segPoint o (α n (y n)) (k : ℝ)) ≤ ε / 2 := by
      rw [hseg_eq1, hseg_eq2, (α n).isometry.dist_eq]
      exact hray_dist
    have htri := dist_triangle (segPoint o (α n (y n)) (k : ℝ)) (segPoint o (α n o) (k : ℝ))
      (rayFrom o ξ (k : ℝ))
    have hcomm := dist_comm (segPoint o (α n (y n)) (k : ℝ)) (segPoint o (α n o) (k : ℝ))
    linarith

/-- **Lemma 2.2** (Nondiscrete rank-one limit-set extraction, version 1). -/
theorem lem_2_2_rankOne_extract
    {Y K : Type} [MetricSpace Y] [CompleteCAT0Space Y] [ProperSpace Y] [Group K]
    (ρ : K →* (Y ≃ᵢ Y)) (o : Y) (g : Y ≃ᵢ Y) (c : GeodesicLine Y) (τ : ℝ)
    (hτ : 0 < τ) (htrans : ∀ t : ℝ, g (c.toFun t) = c.toFun (t + τ))
    (hr1 : ¬ BoundsFlatHalfPlane c)
    (hpos : c.posEndpoint ∈ visualLimitSet ρ o)
    (hneg : c.negEndpoint ∈ visualLimitSet ρ o)
    (hBal : Bal95VisibilityInput o)
    (hWTA : WTA26CoreInput) :
    ∃ k : K, IsRankOneIsometry (ρ k) := by
  letI : TopologicalSpace (VisualCompactification Y) := visualCompactTopology o
  haveI : CompactSpace (VisualCompactification Y) := compactSpace_visualCompactTopology o
  haveI : SecondCountableTopology (VisualCompactification Y) :=
    secondCountable_visualCompactTopology o
  obtain ⟨z_pos, hz_pos_mem, hz_pos_lim⟩ := mem_closure_iff_seq_limit.mp hpos
  choose a₀ ha₀ using hz_pos_mem
  have ha₀_lim : Tendsto (fun n => (Sum.inl (ρ (a₀ n) o) : VisualCompactification Y)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr c.posEndpoint)) := by
    simpa only [ha₀] using hz_pos_lim
  obtain ⟨z_neg, hz_neg_mem, hz_neg_lim⟩ := mem_closure_iff_seq_limit.mp hneg
  choose b₀ hb₀ using hz_neg_mem
  have hb₀_lim : Tendsto (fun n => (Sum.inl (ρ (b₀ n) o) : VisualCompactification Y)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr c.negEndpoint)) := by
    simpa only [hb₀] using hz_neg_lim
  obtain ⟨w₁, _, φ₁, hφ₁, hw₁⟩ :=
    isSeqCompact_univ (x := fun n => (Sum.inl ((ρ (a₀ n))⁻¹ o) : VisualCompactification Y))
      (fun _ => trivial)
  let a : ℕ → K := fun n => a₀ (φ₁ n)
  have ha_lim : Tendsto (fun n => (Sum.inl (ρ (a n) o) : VisualCompactification Y)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr c.posEndpoint)) :=
    ha₀_lim.comp hφ₁.tendsto_atTop
  have ha_dist : Tendsto (fun n => dist o (ρ (a n) o)) atTop atTop :=
    dist_tendsto_atTop_of_tendsto_inr o ha_lim
  have ha_inv_dist : Tendsto (fun n => dist o ((ρ (a n))⁻¹ o)) atTop atTop := by
    have heq : (fun n => dist o ((ρ (a n))⁻¹ o)) = (fun n => dist o (ρ (a n) o)) := by
      ext n
      calc dist o ((ρ (a n))⁻¹ o)
        _ = dist (ρ (a n) o) (ρ (a n) ((ρ (a n))⁻¹ o)) := ((ρ (a n)).isometry.dist_eq _ _).symm
        _ = dist (ρ (a n) o) o := congrArg (dist _) ((ρ (a n)).apply_symm_apply o)
        _ = dist o (ρ (a n) o) := dist_comm _ _
    rw [heq]; exact ha_dist
  rcases w₁ with y₁ | ξ
  · exfalso; exact not_tendsto_inl_of_dist_atTop o ha_inv_dist hw₁
  · obtain ⟨w₂, _, φ₂, hφ₂, hw₂⟩ :=
      isSeqCompact_univ (x := fun n => (Sum.inl ((ρ (b₀ n))⁻¹ o) : VisualCompactification Y))
        (fun _ => trivial)
    let b : ℕ → K := fun n => b₀ (φ₂ n)
    have hb_lim : Tendsto (fun n => (Sum.inl (ρ (b n) o) : VisualCompactification Y)) atTop
        (@nhds _ (visualCompactTopology o) (Sum.inr c.negEndpoint)) :=
      hb₀_lim.comp hφ₂.tendsto_atTop
    have hb_dist : Tendsto (fun n => dist o (ρ (b n) o)) atTop atTop :=
      dist_tendsto_atTop_of_tendsto_inr o hb_lim
    have hb_inv_dist : Tendsto (fun n => dist o ((ρ (b n))⁻¹ o)) atTop atTop := by
      have heq : (fun n => dist o ((ρ (b n))⁻¹ o)) = (fun n => dist o (ρ (b n) o)) := by
        ext n
        calc dist o ((ρ (b n))⁻¹ o)
          _ = dist (ρ (b n) o) (ρ (b n) ((ρ (b n))⁻¹ o)) := ((ρ (b n)).isometry.dist_eq _ _).symm
          _ = dist (ρ (b n) o) o := congrArg (dist _) ((ρ (b n)).apply_symm_apply o)
          _ = dist o (ρ (b n) o) := dist_comm _ _
      rw [heq]; exact hb_dist
    rcases w₂ with y₂ | η
    · exfalso; exact not_tendsto_inl_of_dist_atTop o hb_inv_dist hw₂
    · by_cases hξ : ξ ≠ c.posEndpoint
      · obtain ⟨_, _, l, hl_pos, hl_neg, hl_r1⟩ :=
          (lem_2_1_rankOne_isolated o g c τ hτ htrans hr1 hBal).1 ξ hξ
        refine hWTA.closing_rankOne Y K ρ o l hl_r1 ⟨a, ?_, ?_, ha_dist⟩
        · rwa [hl_pos]
        · rw [hl_neg]
          have heq : (fun n => (Sum.inl (ρ (a n)⁻¹ o) : VisualCompactification Y)) =
              ((fun n => (Sum.inl ((ρ (a₀ n))⁻¹ o) : VisualCompactification Y)) ∘ φ₁) := by
            ext n; dsimp [a]; rw [map_inv]
          rwa [heq]
      · push_neg at hξ
        by_cases hη : η ≠ c.negEndpoint
        · obtain ⟨_, _, l, hl_pos, hl_neg, hl_r1⟩ :=
            (lem_2_1_rankOne_isolated o g c τ hτ htrans hr1 hBal).2 η hη
          refine hWTA.closing_rankOne Y K ρ o l hl_r1 ⟨b, ?_, ?_, hb_dist⟩
          · rwa [hl_pos]
          · rw [hl_neg]
            have heq : (fun n => (Sum.inl (ρ (b n)⁻¹ o) : VisualCompactification Y)) =
                ((fun n => (Sum.inl ((ρ (b₀ n))⁻¹ o) : VisualCompactification Y)) ∘ φ₂) := by
              ext n; dsimp [b]; rw [map_inv]
            rwa [heq]
        · push_neg at hη
          rw [hξ] at hw₁
          rw [hη] at hw₂
          have hanti_c : ∀ R : ℝ, 0 ≤ R →
              2 * R - 2 * dist o (c.toFun 0) ≤
                dist (rayFrom o c.posEndpoint R) (rayFrom o c.negEndpoint R) := by
            intro R hR
            have hr_pos : rayFrom (c.toFun 0) c.posEndpoint R = c.toFun R :=
              rayFrom_unique (c.toFun 0) c.posEndpoint c.posRay rfl rfl hR
            have hr_neg : rayFrom (c.toFun 0) c.negEndpoint R = c.toFun (-R) :=
              rayFrom_unique (c.toFun 0) c.negEndpoint c.negRay
                (by change c.toFun (-0) = c.toFun 0; rw [neg_zero]) rfl hR
            have hd_pos : dist (rayFrom o c.posEndpoint R) (c.toFun R) ≤ dist o (c.toFun 0) := by
              rw [← hr_pos]; exact dist_rayFrom_rayFrom_le o (c.toFun 0) c.posEndpoint hR
            have hd_neg : dist (rayFrom o c.negEndpoint R) (c.toFun (-R)) ≤ dist o (c.toFun 0) := by
              rw [← hr_neg]; exact dist_rayFrom_rayFrom_le o (c.toFun 0) c.negEndpoint hR
            have hd_line : dist (c.toFun R) (c.toFun (-R)) = 2 * R := by
              rw [c.isometric R (-R)]
              have : R - -R = 2 * R := by ring
              rw [this, abs_of_nonneg (by linarith)]
            have htri1 := dist_triangle (c.toFun R) (rayFrom o c.posEndpoint R) (c.toFun (-R))
            have htri2 := dist_triangle (rayFrom o c.posEndpoint R) (rayFrom o c.negEndpoint R)
              (c.toFun (-R))
            rw [dist_comm (c.toFun R) (rayFrom o c.posEndpoint R)] at htri1
            linarith
          have hab_pos : Tendsto (fun n => (Sum.inl (ρ (a n * b n) o) : VisualCompactification Y))
              atTop (@nhds _ (visualCompactTopology o) (Sum.inr c.posEndpoint)) := by
            have heq : (fun n => (Sum.inl (ρ (a n * b n) o) : VisualCompactification Y)) =
                (fun n => (Sum.inl (ρ (a n) (ρ (b n) o)) : VisualCompactification Y)) := by
              ext n; rw [map_mul]; rfl
            rw [heq]
            exact tendsto_inr_concat_of_antipodal o (fun n => ρ (a n)) (fun n => ρ (b n) o)
              c.posEndpoint c.negEndpoint dist_nonneg ha_lim hw₁ hb_lim hanti_c
          have hab_neg : Tendsto
              (fun n => (Sum.inl (ρ (a n * b n)⁻¹ o) : VisualCompactification Y))
              atTop (@nhds _ (visualCompactTopology o) (Sum.inr c.negEndpoint)) := by
            have heq : (fun n => (Sum.inl (ρ (a n * b n)⁻¹ o) : VisualCompactification Y)) =
                (fun n => (Sum.inl ((ρ (b n))⁻¹ ((ρ (a n))⁻¹ o)) : VisualCompactification Y)) := by
              ext n; rw [map_inv, map_mul, mul_inv_rev]; rfl
            rw [heq]
            have hinv_inv : (fun n => (Sum.inl (((ρ (b n))⁻¹)⁻¹ o) : VisualCompactification Y)) =
                (fun n => (Sum.inl (ρ (b n) o) : VisualCompactification Y)) := by
              ext n; rw [inv_inv]
            refine tendsto_inr_concat_of_antipodal o (fun n => (ρ (b n))⁻¹)
              (fun n => (ρ (a n))⁻¹ o) c.negEndpoint c.posEndpoint
              (dist_nonneg (x := o) (y := c.toFun 0)) hw₂
              (by rw [hinv_inv]; exact hb_lim) hw₁ (fun R hR => ?_)
            rw [dist_comm (rayFrom o c.negEndpoint R)]; exact hanti_c R hR
          exact hWTA.closing_rankOne Y K ρ o c hr1
            ⟨fun n => a n * b n, hab_pos, hab_neg, dist_tendsto_atTop_of_tendsto_inr o hab_pos⟩

/-! ### Proof of Lemma 2.3 -/

private theorem no_finite_invariant_set_of_nofix
    {Y G : Type} [MetricSpace Y] [Group G] (ρ : G →* (Y ≃ᵢ Y))
    (hnofix : ∀ M : Subgroup G, M.FiniteIndex →
      ∀ ξ : VisualBoundary Y, ∃ g ∈ M, isoActBoundary (ρ g) ξ ≠ ξ)
    {S : Set (VisualBoundary Y)} (hS_fin : S.Finite)
    (hS_inv : ∀ g : G, ∀ ξ ∈ S, isoActBoundary (ρ g) ξ ∈ S) :
    S = ∅ := by
  by_contra hne
  obtain ⟨ξ₀, hξ₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
  let M : Subgroup G :=
    { carrier := { g : G | isoActBoundary (ρ g) ξ₀ = ξ₀ }
      one_mem' := by change isoActBoundary (ρ 1) ξ₀ = ξ₀; rw [map_one, isoActBoundary_one]
      mul_mem' := fun {a b} ha hb => by
        change isoActBoundary (ρ (a * b)) ξ₀ = ξ₀
        rw [map_mul, isoActBoundary_mul, hb, ha]
      inv_mem' := fun {a} ha => by
        change isoActBoundary (ρ a⁻¹) ξ₀ = ξ₀
        calc isoActBoundary (ρ a⁻¹) ξ₀
          _ = isoActBoundary (ρ a)⁻¹ (isoActBoundary (ρ a) ξ₀) := by rw [map_inv, ha]
          _ = ξ₀ := isoActBoundary_inv_apply (ρ a) ξ₀ }
  have hwd : ∀ a b : G, a⁻¹ * b ∈ M →
      (⟨isoActBoundary (ρ a) ξ₀, hS_inv a ξ₀ hξ₀⟩ : S) =
        ⟨isoActBoundary (ρ b) ξ₀, hS_inv b ξ₀ hξ₀⟩ := by
    intro a b hab
    apply Subtype.ext
    have h1 : isoActBoundary (ρ (a⁻¹ * b)) ξ₀ = ξ₀ := hab
    calc isoActBoundary (ρ a) ξ₀
      _ = isoActBoundary (ρ a) (isoActBoundary (ρ (a⁻¹ * b)) ξ₀) := by rw [h1]
      _ = isoActBoundary (ρ (a * (a⁻¹ * b))) ξ₀ := by rw [← isoActBoundary_mul, ← map_mul]
      _ = isoActBoundary (ρ b) ξ₀ := by rw [mul_inv_cancel_left]
  let φ : G ⧸ M → S := Quotient.lift (fun g => ⟨isoActBoundary (ρ g) ξ₀, hS_inv g ξ₀ hξ₀⟩)
    (fun a b hab => hwd a b (QuotientGroup.leftRel_apply.mp hab))
  have hφ_inj : Function.Injective φ := by
    intro q₁ q₂
    refine QuotientGroup.induction_on q₁ fun a => ?_
    refine QuotientGroup.induction_on q₂ fun b h => ?_
    have heq : isoActBoundary (ρ a) ξ₀ = isoActBoundary (ρ b) ξ₀ := congr_arg Subtype.val h
    rw [QuotientGroup.eq]
    change isoActBoundary (ρ (a⁻¹ * b)) ξ₀ = ξ₀
    rw [map_mul, isoActBoundary_mul, map_inv, ← heq, isoActBoundary_inv_apply]
  haveI : Finite S := hS_fin
  haveI : Finite (G ⧸ M) := Finite.of_injective φ hφ_inj
  have hM_fi : M.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨g, hgM, hgne⟩ := hnofix M hM_fi ξ₀
  exact hgne hgM

private theorem visualLimitSet_eq_of_isFiniteRelIndex
    {Y G : Type} [MetricSpace Y] [CompleteCAT0Space Y] [ProperSpace Y] [Group G]
    (ρ : G →* (Y ≃ᵢ Y)) (o : Y) {M H : Subgroup G} (hle : M ≤ H) (hfi : M.IsFiniteRelIndex H) :
    visualLimitSet (ρ.comp M.subtype) o = visualLimitSet (ρ.comp H.subtype) o := by
  letI : TopologicalSpace (VisualCompactification Y) := visualCompactTopology o
  haveI : CompactSpace (VisualCompactification Y) := compactSpace_visualCompactTopology o
  haveI : SecondCountableTopology (VisualCompactification Y) :=
    secondCountable_visualCompactTopology o
  apply Set.Subset.antisymm
  · intro ξ hξ
    refine closure_mono ?_ hξ
    rintro _ ⟨m, rfl⟩
    exact ⟨⟨m.1, hle m.2⟩, rfl⟩
  · intro ξ hξ
    obtain ⟨z, hz_mem, hz_lim⟩ := mem_closure_iff_seq_limit.mp hξ
    choose h hh using hz_mem
    have hh_lim : Tendsto (fun n => (Sum.inl (ρ (h n).1 o) : VisualCompactification Y)) atTop
        (@nhds _ (visualCompactTopology o) (Sum.inr ξ)) := by
      convert hz_lim using 1; ext n; exact hh n
    let M' : Subgroup H := M.subgroupOf H
    haveI : M.IsFiniteRelIndex H := hfi
    haveI : M'.FiniteIndex := Subgroup.IsFiniteRelIndex.to_finiteIndex_subgroupOf
    haveI : Fintype (H ⧸ M') := Subgroup.fintypeQuotientOfFiniteIndex
    have hdecomp : ∀ n : ℕ, ∃ (m : M') (q : H ⧸ M'), h n = m.1 * q.out⁻¹ := by
      intro n
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul M' (h n)⁻¹
      refine ⟨u, QuotientGroup.mk (h n)⁻¹, ?_⟩
      rw [hu]; group
    choose m q hmq using hdecomp
    let C : ℝ := ∑ q' : H ⧸ M', dist (ρ ((q'.out⁻¹ : H).1) o) o
    have hm_lim : Tendsto (fun n => (Sum.inl (ρ (m n).1.1 o) : VisualCompactification Y)) atTop
        (@nhds _ (visualCompactTopology o) (Sum.inr ξ)) := by
      refine tendsto_inr_of_bounded_dist o hh_lim (C := C) (fun n => ?_)
      rw [hmq n]
      change dist (ρ ((m n).1.1 * ((q n).out⁻¹ : H).1) o) (ρ (m n).1.1 o) ≤ C
      rw [map_mul, IsometryEquiv.mul_apply, (ρ (m n).1.1).isometry.dist_eq]
      exact Finset.single_le_sum
        (f := fun q' : H ⧸ M' => dist (ρ ((q'.out⁻¹ : H).1) o) o)
        (fun _ _ => dist_nonneg) (Finset.mem_univ (q n))
    exact mem_closure_of_tendsto hm_lim
      (Filter.Eventually.of_forall fun n => ⟨⟨(m n).1.1, (m n).2⟩, rfl⟩)

/-- **Lemma 2.3** (Nondiscrete commensurated inheritance of non-elementary rank-one dynamics,
version 1). -/
theorem lem_2_3_commensurated_inheritance
    {Y G : Type} [MetricSpace Y] [CompleteCAT0Space Y] [ProperSpace Y] [Group G]
    (ρ : G →* (Y ≃ᵢ Y)) (o : Y)
    (hr1 : ∃ g : G, IsRankOneIsometry (ρ g))
    (hnofix : ∀ M : Subgroup G, M.FiniteIndex →
      ∀ ξ : VisualBoundary Y, ∃ g ∈ M, isoActBoundary (ρ g) ξ ≠ ξ)
    (K : Subgroup G) (hcomm : IsCommensurated K ⊤)
    (hBal : Bal95VisibilityInput o)
    (hWTA : WTA26CoreInput) :
    (∃ y₀ : Y, ∀ k ∈ K, ρ k y₀ = y₀) ∨
    ((∃ k : K, IsRankOneIsometry (ρ k.1)) ∧
     (∀ M : Subgroup K, M.FiniteIndex →
       ∀ ξ : VisualBoundary Y, ∃ k ∈ M, isoActBoundary (ρ k.1) ξ ≠ ξ) ∧
     ContainsF2 K) := by
  by_cases hbdd : Bornology.IsBounded (Set.range (fun k : K => ρ k.1 o))
  · obtain ⟨y₀, hy₀⟩ := exists_fixedPoint_of_isBounded_orbit (ρ.comp K.subtype) hbdd
    exact Or.inl ⟨y₀, fun k hk => hy₀ ⟨k, hk⟩⟩
  · right
    letI : TopologicalSpace (VisualCompactification Y) := visualCompactTopology o
    letI : TopologicalSpace (VisualBoundary Y) := visualBoundaryTopology o
    haveI : CompactSpace (VisualCompactification Y) := compactSpace_visualCompactTopology o
    haveI : SecondCountableTopology (VisualCompactification Y) :=
      secondCountable_visualCompactTopology o
    let Λ_K : Set (VisualBoundary Y) := visualLimitSet (ρ.comp K.subtype) o
    have hΛ_closed : IsClosed Λ_K :=
      isClosed_closure.preimage (isClosedEmbedding_inr_visual o).continuous
    have hΛ_ne : Λ_K.Nonempty := by
      have hunb : ∀ n : ℕ, ∃ k : K, (n : ℝ) < dist o (ρ k.1 o) := by
        intro n
        by_contra! hle
        apply hbdd
        rw [Metric.isBounded_iff_subset_closedBall o]
        refine ⟨(n : ℝ), ?_⟩
        rintro _ ⟨k, rfl⟩
        rw [Metric.mem_closedBall, dist_comm]
        exact hle k
      choose k_seq hk_seq using hunb
      have hdist_top : Tendsto (fun n => dist o (ρ (k_seq n).1 o)) atTop atTop := by
        rw [Filter.tendsto_atTop]
        intro R
        obtain ⟨N, hN⟩ := exists_nat_gt R
        filter_upwards [eventually_ge_atTop N] with n hn
        have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith [hk_seq n]
      obtain ⟨w, _, φ, hφ, hw⟩ :=
        isSeqCompact_univ (x := fun n => (Sum.inl (ρ (k_seq n).1 o) : VisualCompactification Y))
          (fun _ => trivial)
      rcases w with y | ξ₀
      · exfalso; exact not_tendsto_inl_of_dist_atTop o (hdist_top.comp hφ.tendsto_atTop) hw
      · exact ⟨ξ₀, mem_closure_of_tendsto hw
          (Filter.Eventually.of_forall fun n => ⟨k_seq (φ n), rfl⟩)⟩
    have hΛ_inv : ∀ g : G, ∀ ξ ∈ Λ_K, isoActBoundary (ρ g) ξ ∈ Λ_K := by
      intro g ξ hξ
      let Kg : Subgroup G := K.map (MulAut.conj g).toMonoidHom
      have h1 : isoActBoundary (ρ g) ξ ∈ visualLimitSet (ρ.comp Kg.subtype) o := by
        obtain ⟨z, hz_mem, hz_lim⟩ := mem_closure_iff_seq_limit.mp hξ
        choose k hk using hz_mem
        have hk_lim : Tendsto (fun n => (Sum.inl (ρ (k n).1 o) : VisualCompactification Y)) atTop
            (@nhds _ (visualCompactTopology o) (Sum.inr ξ)) := by
          convert hz_lim using 1; ext n; exact hk n
        have hgk_lim := tendsto_inr_isoAct o (ρ g) hk_lim
        have hconj_lim : Tendsto
            (fun n => (Sum.inl (ρ (g * (k n).1 * g⁻¹) o) : VisualCompactification Y)) atTop
            (@nhds _ (visualCompactTopology o) (Sum.inr (isoActBoundary (ρ g) ξ))) := by
          refine tendsto_inr_of_bounded_dist o hgk_lim (C := dist o (ρ g⁻¹ o)) ?_
          intro n
          change dist (ρ g (ρ (k n).1 o)) (ρ (g * (k n).1 * g⁻¹) o) ≤ dist o (ρ g⁻¹ o)
          have heq : ρ (g * (k n).1 * g⁻¹) o = ρ g (ρ (k n).1 (ρ g⁻¹ o)) := by
            simp only [map_mul, IsometryEquiv.mul_apply]
          rw [heq, (ρ g).isometry.dist_eq, (ρ (k n).1).isometry.dist_eq]
        exact mem_closure_of_tendsto hconj_lim (Filter.Eventually.of_forall fun n =>
          ⟨⟨g * (k n).1 * g⁻¹, ⟨(k n).1, (k n).2, rfl⟩⟩, rfl⟩)
      have hrel1 : (K ⊓ Kg).IsFiniteRelIndex K := hcomm.2 g trivial
      have hrel2 : (K ⊓ Kg).IsFiniteRelIndex Kg := by
        have hinv := (hcomm.2 g⁻¹ trivial).map (MulAut.conj g).toMonoidHom
        have heq1 : (K ⊓ K.map (MulAut.conj g⁻¹).toMonoidHom).map (MulAut.conj g).toMonoidHom =
            K ⊓ Kg := by
          ext x
          simp only [Subgroup.mem_map, Subgroup.mem_inf, MulEquiv.coe_toMonoidHom,
            MulAut.conj_apply]
          constructor
          · rintro ⟨y, ⟨hyK, z, hzK, hyz⟩, rfl⟩
            refine ⟨?_, y, hyK, rfl⟩
            rw [← hyz]
            have : g * (g⁻¹ * z * g⁻¹⁻¹) * g⁻¹ = z := by group
            rwa [this]
          · rintro ⟨hxK, y, hyK, rfl⟩
            refine ⟨y, ⟨hyK, g * y * g⁻¹, hxK, by group⟩, rfl⟩
        rwa [heq1] at hinv
      rw [← visualLimitSet_eq_of_isFiniteRelIndex ρ o inf_le_right hrel2,
        visualLimitSet_eq_of_isFiniteRelIndex ρ o inf_le_left hrel1] at h1
      exact h1
    have hΛ_inf : ¬ Λ_K.Finite := fun hfin =>
      hΛ_ne.ne_empty (no_finite_invariant_set_of_nofix ρ hnofix hfin hΛ_inv)
    obtain ⟨g₀, c, τ, hτ, htrans, hr1_c⟩ := hr1
    have hζ_ex : ∃ ζ ∈ Λ_K, ζ ≠ c.posEndpoint ∧ ζ ≠ c.negEndpoint := by
      by_contra! hsub
      apply hΛ_inf
      refine (Set.toFinite ({c.posEndpoint, c.negEndpoint} : Set (VisualBoundary Y))).subset ?_
      intro ζ hζ
      by_cases h : ζ = c.posEndpoint
      · simp [h]
      · simp [hsub ζ hζ h]
    obtain ⟨ζ, hζ_mem, hζ_pos, hζ_neg⟩ := hζ_ex
    have hc_pos_mem : c.posEndpoint ∈ Λ_K := by
      have hns := (hBal.north_south (ρ g₀) c τ hτ htrans hr1_c).2.1 ζ hζ_neg
      exact hΛ_closed.mem_of_tendsto hns
        (Filter.Eventually.of_forall fun n => by
          rw [← map_pow]
          exact hΛ_inv (g₀ ^ n) ζ hζ_mem)
    have hc_neg_mem : c.negEndpoint ∈ Λ_K := by
      have hns := (hBal.north_south (ρ g₀) c τ hτ htrans hr1_c).1 ζ hζ_pos
      exact hΛ_closed.mem_of_tendsto hns
        (Filter.Eventually.of_forall fun n => by
          rw [← map_inv, ← map_pow]
          exact hΛ_inv (g₀⁻¹ ^ n) ζ hζ_mem)
    have hr1_K : ∃ k : K, IsRankOneIsometry (ρ k.1) :=
      lem_2_2_rankOne_extract (ρ.comp K.subtype) o (ρ g₀) c τ hτ htrans hr1_c
        hc_pos_mem hc_neg_mem hBal hWTA
    let F_K : Set (VisualBoundary Y) :=
      { z : VisualBoundary Y | (Set.range (fun k : K => isoActBoundary (ρ k.1) z)).Finite }
    have hFK_fin : F_K.Finite := by
      obtain ⟨kr, cr, τr, hτr, htransr, hr1r⟩ := hr1_K
      refine (Set.toFinite ({cr.posEndpoint, cr.negEndpoint} : Set (VisualBoundary Y))).subset ?_
      intro z hz
      haveI : Finite (Set.range (fun k : K => isoActBoundary (ρ k.1) z)) := hz
      obtain ⟨n₁, n₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
        (fun n : ℕ => (⟨isoActBoundary (ρ ((kr ^ n).1)) z, ⟨kr ^ n, rfl⟩⟩ :
          Set.range (fun k : K => isoActBoundary (ρ k.1) z)))
      have heq_val : isoActBoundary (ρ (kr.1 ^ n₁)) z = isoActBoundary (ρ (kr.1 ^ n₂)) z :=
        congr_arg Subtype.val heq
      have hfix_pos : ∀ {a b : ℕ}, a < b →
          isoActBoundary (ρ (kr.1 ^ a)) z = isoActBoundary (ρ (kr.1 ^ b)) z →
          z = cr.posEndpoint ∨ z = cr.negEndpoint := by
        intro a b hab h_ab
        let d : ℕ := b - a
        have hd : 0 < d := Nat.sub_pos_of_lt hab
        have hab_eq : b = a + d := (Nat.add_sub_of_le hab.le).symm
        rw [hab_eq, pow_add, map_mul, isoActBoundary_mul] at h_ab
        have hzd : isoActBoundary ((ρ kr.1) ^ (d : ℤ)) z = z := by
          rw [zpow_natCast, ← map_pow]
          calc isoActBoundary (ρ (kr.1 ^ d)) z
            _ = isoActBoundary (ρ (kr.1 ^ a))⁻¹
                  (isoActBoundary (ρ (kr.1 ^ a)) (isoActBoundary (ρ (kr.1 ^ d)) z)) :=
                (isoActBoundary_inv_apply _ _).symm
            _ = isoActBoundary (ρ (kr.1 ^ a))⁻¹ (isoActBoundary (ρ (kr.1 ^ a)) z) := by rw [← h_ab]
            _ = z := isoActBoundary_inv_apply _ _
        exact (hBal.north_south (ρ kr.1) cr τr hτr htransr hr1r).2.2 (d : ℤ)
          (Int.natCast_ne_zero.mpr hd.ne') z hzd
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hfix_pos hlt heq_val
      · exact hfix_pos hgt heq_val.symm
    have hFK_inv : ∀ g : G, ∀ z ∈ F_K, isoActBoundary (ρ g) z ∈ F_K := by
      intro g z hz
      let w : VisualBoundary Y := isoActBoundary (ρ g) z
      let S₁ : Set (VisualBoundary Y) :=
        isoActBoundary (ρ g) '' Set.range (fun k : K => isoActBoundary (ρ k.1) z)
      have hS₁_fin : S₁.Finite := hz.image _
      let K' : Subgroup K := (K ⊓ K.map (MulAut.conj g).toMonoidHom).subgroupOf K
      haveI : (K ⊓ K.map (MulAut.conj g).toMonoidHom).IsFiniteRelIndex K := hcomm.2 g trivial
      haveI : K'.FiniteIndex := Subgroup.IsFiniteRelIndex.to_finiteIndex_subgroupOf
      haveI : Finite (K ⧸ K') := Subgroup.finite_quotient_of_finiteIndex
      refine (Set.finite_iUnion (fun q : K ⧸ K' =>
        hS₁_fin.image (isoActBoundary (ρ (q.out : K).1)))).subset ?_
      rintro _ ⟨k, rfl⟩
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul K' k
      have hk_eq : k = (QuotientGroup.mk k : K ⧸ K').out * (u⁻¹ : K').1 := by
        change k = (QuotientGroup.mk k : K ⧸ K').out * u.1⁻¹
        rw [hu]; group
      have hu_mem : (u⁻¹ : K').1.1 ∈ K.map (MulAut.conj g).toMonoidHom := (u⁻¹ : K').2.2
      obtain ⟨k₀, hk₀, hconj⟩ := hu_mem
      refine Set.mem_iUnion.mpr ⟨QuotientGroup.mk k, ?_⟩
      change isoActBoundary (ρ k.1) w ∈
        isoActBoundary (ρ ((QuotientGroup.mk k : K ⧸ K').out : K).1) '' S₁
      have hk1 : k.1 = ((QuotientGroup.mk k : K ⧸ K').out : K).1 * (u⁻¹ : K').1.1 :=
        congr_arg Subtype.val hk_eq
      rw [hk1]
      rw [map_mul, isoActBoundary_mul]
      refine Set.mem_image_of_mem _ ?_
      change isoActBoundary (ρ (u⁻¹ : K').1.1) (isoActBoundary (ρ g) z) ∈ S₁
      rw [← hconj]
      change isoActBoundary (ρ (g * k₀ * g⁻¹)) (isoActBoundary (ρ g) z) ∈ S₁
      have hact : isoActBoundary (ρ (g * k₀ * g⁻¹)) (isoActBoundary (ρ g) z) =
          isoActBoundary (ρ g) (isoActBoundary (ρ k₀) z) := by
        rw [← isoActBoundary_mul, ← map_mul]
        have : g * k₀ * g⁻¹ * g = g * k₀ := by group
        rw [this, map_mul, isoActBoundary_mul]
      rw [hact]
      exact Set.mem_image_of_mem _ ⟨⟨k₀, hk₀⟩, rfl⟩
    have hFK_empty : F_K = ∅ := no_finite_invariant_set_of_nofix ρ hnofix hFK_fin hFK_inv
    have hnofix_K : ∀ M : Subgroup K, M.FiniteIndex →
        ∀ ξ : VisualBoundary Y, ∃ k ∈ M, isoActBoundary (ρ k.1) ξ ≠ ξ := by
      intro M hM ξ
      by_contra! hfixM
      have hξ_FK : ξ ∈ F_K := by
        haveI : M.FiniteIndex := hM
        haveI : Finite (K ⧸ M) := Subgroup.finite_quotient_of_finiteIndex
        refine (Set.finite_range (fun q : K ⧸ M => isoActBoundary (ρ (q.out : K).1) ξ)).subset ?_
        rintro _ ⟨k, rfl⟩
        obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul M k
        have hk_eq : k = (QuotientGroup.mk k : K ⧸ M).out * (u⁻¹ : M).1 := by
          change k = (QuotientGroup.mk k : K ⧸ M).out * u.1⁻¹
          rw [hu]; group
        refine ⟨QuotientGroup.mk k, ?_⟩
        dsimp only
        conv_rhs => rw [hk_eq]
        change isoActBoundary (ρ ((QuotientGroup.mk k : K ⧸ M).out : K).1) ξ =
          isoActBoundary (ρ (((QuotientGroup.mk k : K ⧸ M).out : K).1 * (u⁻¹ : M).1.1)) ξ
        rw [map_mul, isoActBoundary_mul, hfixM (u⁻¹ : M).1 (u⁻¹ : M).2]
      rw [hFK_empty] at hξ_FK
      exact hξ_FK
    exact ⟨hr1_K, hnofix_K,
      hWTA.freeSubgroup_of_rankOne_nofix Y K (ρ.comp K.subtype) hr1_K hnofix_K⟩

/-! ### Private Helpers: Group Theory, Amenability, `IsVirtuallyAbelian`, and `ContainsF2` -/

private def subgroupOfEquivLe {G : Type*} [Group G] {A B : Subgroup G} (h : A ≤ B) :
    A.subgroupOf B ≃* A where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, h x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private noncomputable def equivMapOfInjective {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (φ : G₁ →* G₂) (hφ : Function.Injective φ) (K : Subgroup G₁) :
    K ≃* K.map φ where
  toFun x := ⟨φ x.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨y.2.choose, y.2.choose_spec.1⟩
  left_inv x := Subtype.ext (hφ (⟨φ x.1, ⟨x.1, x.2, rfl⟩⟩ : K.map φ).2.choose_spec.2)
  right_inv y := Subtype.ext y.2.choose_spec.2
  map_mul' a b := Subtype.ext (map_mul φ a.1 b.1)

private theorem isVirtuallyAbelian_of_finite (G : Type*) [Group G] [Finite G] :
    IsVirtuallyAbelian G := by
  refine ⟨⊥, Subgroup.finiteIndex_of_finite, fun x y => ?_⟩
  have hx : x = 1 := Subtype.ext (Subgroup.mem_bot.mp x.2)
  have hy : y = 1 := Subtype.ext (Subgroup.mem_bot.mp y.2)
  rw [hx, hy]

private theorem isVirtuallyAbelian_subgroup {G : Type*} [Group G] (H : Subgroup G)
    (h : IsVirtuallyAbelian G) : IsVirtuallyAbelian H := by
  obtain ⟨A, hA_fi, hA_comm⟩ := h
  haveI : A.FiniteIndex := hA_fi
  refine ⟨A.subgroupOf H, inferInstance, fun x y => ?_⟩
  have hxy := hA_comm ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
  exact Subtype.ext (Subtype.ext (by simpa using congr_arg Subtype.val hxy))

private theorem isVirtuallyAbelian_of_finiteIndex {G : Type*} [Group G] {K : Subgroup G}
    (hK_fi : K.FiniteIndex) (h : IsVirtuallyAbelian K) : IsVirtuallyAbelian G := by
  obtain ⟨A, hA_fi, hA_comm⟩ := h
  haveI : K.FiniteIndex := hK_fi
  haveI : A.FiniteIndex := hA_fi
  have hAK_fi : (A.map K.subtype).FiniteIndex := by
    haveI : Finite (K ⧸ A) := Subgroup.finite_quotient_of_finiteIndex
    haveI : Finite (G ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
    have hfin_prod : Finite ((G ⧸ K) × (K ⧸ A)) := inferInstance
    let φ : G ⧸ (A.map K.subtype) → (G ⧸ K) × (K ⧸ A) := fun q =>
      (QuotientGroup.mk q.out,
        QuotientGroup.mk ⟨(QuotientGroup.mk q.out : G ⧸ K).out⁻¹ * q.out, by
          have := QuotientGroup.mk_out_eq_mul K q.out
          rcases this with ⟨u, hu⟩
          have : (QuotientGroup.mk q.out : G ⧸ K).out⁻¹ * q.out = u.1⁻¹ := by rw [hu]; group
          rw [this]; exact inv_mem u.2⟩)
    haveI : Finite (G ⧸ (A.map K.subtype)) := Finite.of_injective φ (by
      intro q₁ q₂ heq
      have h1 : (QuotientGroup.mk q₁.out : G ⧸ K) = QuotientGroup.mk q₂.out :=
        congr_arg Prod.fst heq
      have h2 := congr_arg Prod.snd heq
      dsimp only [φ] at h2
      rw [QuotientGroup.eq] at h2
      have hmem : q₁.out⁻¹ * q₂.out ∈ A.map K.subtype := by
        have h2' : (((QuotientGroup.mk q₁.out : G ⧸ K).out⁻¹ * q₁.out)⁻¹ *
            ((QuotientGroup.mk q₂.out : G ⧸ K).out⁻¹ * q₂.out)) ∈ A.map K.subtype :=
          ⟨_, h2, rfl⟩
        rw [h1] at h2'
        have hsimp : ((QuotientGroup.mk q₂.out : G ⧸ K).out⁻¹ * q₁.out)⁻¹ *
            ((QuotientGroup.mk q₂.out : G ⧸ K).out⁻¹ * q₂.out) = q₁.out⁻¹ * q₂.out := by group
        rwa [hsimp] at h2'
      rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, QuotientGroup.eq]
      exact hmem)
    exact Subgroup.finiteIndex_of_finite_quotient
  refine ⟨A.map K.subtype, hAK_fi, fun x y => ?_⟩
  obtain ⟨a, haA, hax⟩ := x.2
  obtain ⟨b, hbA, hby⟩ := y.2
  apply Subtype.ext
  change x.1 * y.1 = y.1 * x.1
  rw [← hax, ← hby]
  change (a * b : K).1 = (b * a : K).1
  have hab := hA_comm ⟨a, haA⟩ ⟨b, hbA⟩
  exact congr_arg (fun z : A => z.1.1) hab

private theorem isVirtuallyAbelian_congr {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (h : IsVirtuallyAbelian G₁) : IsVirtuallyAbelian G₂ := by
  obtain ⟨A, hA_fi, hA_comm⟩ := h
  haveI : A.FiniteIndex := hA_fi
  haveI : Finite (G₁ ⧸ A) := Subgroup.finite_quotient_of_finiteIndex
  have hAe_fi : (A.map e.toMonoidHom).FiniteIndex := by
    let ψ : G₂ ⧸ A.map e.toMonoidHom → G₁ ⧸ A := fun q => QuotientGroup.mk (e.symm q.out)
    haveI : Finite (G₂ ⧸ A.map e.toMonoidHom) := Finite.of_injective ψ (by
      intro q₁ q₂ heq
      rw [QuotientGroup.eq] at heq
      rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, QuotientGroup.eq]
      refine ⟨e.symm q₁.out⁻¹ * e.symm q₂.out, by simpa [map_inv] using heq, ?_⟩
      simp [map_mul, map_inv])
    exact Subgroup.finiteIndex_of_finite_quotient
  refine ⟨A.map e.toMonoidHom, hAe_fi, fun x y => ?_⟩
  obtain ⟨a, haA, hax⟩ := x.2
  obtain ⟨b, hbA, hby⟩ := y.2
  apply Subtype.ext
  change x.1 * y.1 = y.1 * x.1
  rw [← hax, ← hby]
  change e a * e b = e b * e a
  rw [← map_mul, ← map_mul]
  have hab := hA_comm ⟨a, haA⟩ ⟨b, hbA⟩
  exact congr_arg (fun z : A => e z.1) hab

private theorem containsF2_of_injective {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (φ : G₁ →* G₂) (hφ : Function.Injective φ) (h : ContainsF2 G₁) : ContainsF2 G₂ := by
  obtain ⟨f, hf⟩ := h
  exact ⟨φ.comp f, hφ.comp hf⟩

private theorem toWord_mk_singleton_mul (i : Fin 2) (b : Bool) (w : FreeGroup (Fin 2))
    (hw : w.toWord.head? ≠ some (i, !b)) :
    (FreeGroup.mk [(i, b)] * w).toWord = (i, b) :: w.toWord := by
  rw [FreeGroup.toWord_mk_mul_eq, if_neg hw]

private theorem head_toWord_pow_mul (i : Fin 2) (b : Bool) (m : ℕ) (w : FreeGroup (Fin 2))
    (hw : w.toWord.head? ≠ some (i, !b)) :
    ((FreeGroup.mk [(i, b)]) ^ (m + 1) * w).toWord.head? = some (i, b) := by
  induction m with
  | zero =>
    rw [pow_one, toWord_mk_singleton_mul i b w hw, List.head?_cons]
  | succ m ih =>
    rw [pow_succ', mul_assoc, toWord_mk_singleton_mul i b _ _, List.head?_cons]
    rw [ih]
    intro h; cases b <;> simp at h

private theorem containsF2_of_finiteIndex {G : Type*} [Group G] {K : Subgroup G}
    (hK_fi : K.FiniteIndex) (h : ContainsF2 G) : ContainsF2 K := by
  obtain ⟨f, hf⟩ := h
  haveI : K.FiniteIndex := hK_fi
  let M : Subgroup (FreeGroup (Fin 2)) := K.comap f
  haveI : M.FiniteIndex := inferInstance
  haveI : Finite (FreeGroup (Fin 2) ⧸ M) := Subgroup.finite_quotient_of_finiteIndex
  have hex_pow : ∀ i : Fin 2, ∃ m : ℕ, FreeGroup.of i ^ (m + 1) ∈ M := by
    intro i
    obtain ⟨n₁, n₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ => (QuotientGroup.mk (FreeGroup.of i ^ n) : FreeGroup (Fin 2) ⧸ M))
    have haux : ∀ {a b : ℕ}, a < b →
        (QuotientGroup.mk (FreeGroup.of i ^ a) : FreeGroup (Fin 2) ⧸ M) =
          QuotientGroup.mk (FreeGroup.of i ^ b) →
        ∃ m : ℕ, FreeGroup.of i ^ (m + 1) ∈ M := by
      intro a b hab hq
      let m : ℕ := b - a - 1
      have hb_eq : b = a + (m + 1) := by omega
      have hmem := QuotientGroup.eq.mp hq
      rw [hb_eq, pow_add, inv_mul_cancel_left] at hmem
      exact ⟨m, hmem⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact haux hlt heq
    · exact haux hgt heq.symm
  choose m hm using hex_pow
  let a : Fin 2 → FreeGroup (Fin 2) := fun i => FreeGroup.of i ^ (m i + 1)
  let X_set : Fin 2 → Set (FreeGroup (Fin 2)) :=
    fun i => { w | w.toWord.head? = some (i, true) }
  let Y_set : Fin 2 → Set (FreeGroup (Fin 2)) :=
    fun i => { w | w.toWord.head? = some (i, false) }
  have hψ_inj : Function.Injective (FreeGroup.lift a) := by
    refine FreeGroup.injective_lift_of_ping_pong a X_set Y_set
      (fun i => ⟨FreeGroup.of i, by simp [X_set]⟩)
      (fun i j hij => Set.disjoint_left.mpr fun w hwi hwj => by
        rw [Set.mem_setOf_eq] at hwi hwj
        rw [hwi] at hwj; injection hwj with hpair; injection hpair with heqi _; exact hij heqi)
      (fun i j hij => Set.disjoint_left.mpr fun w hwi hwj => by
        rw [Set.mem_setOf_eq] at hwi hwj
        rw [hwi] at hwj; injection hwj with hpair; injection hpair with heqi _; exact hij heqi)
      (fun i j => Set.disjoint_left.mpr fun w hwi hwj => by
        rw [Set.mem_setOf_eq] at hwi hwj
        rw [hwi] at hwj; injection hwj with hpair; injection hpair with _ htf; exact Bool.noConfusion htf)
      (fun i => ?_) (fun i => ?_)
    · rintro _ ⟨w, hw, rfl⟩
      exact head_toWord_pow_mul i true (m i) w hw
    · rintro _ ⟨w, hw, rfl⟩
      change ((a i)⁻¹ * w).toWord.head? = some (i, false)
      have hinv : (a i)⁻¹ = (FreeGroup.mk [(i, false)]) ^ (m i + 1) := by
        dsimp only [a]
        rw [← inv_pow]
        rfl
      rw [hinv]
      exact head_toWord_pow_mul i false (m i) w hw
  have hψ_mem : ∀ w : FreeGroup (Fin 2), f (FreeGroup.lift a w) ∈ K := by
    intro w
    change FreeGroup.lift a w ∈ M
    have hrng : (FreeGroup.lift a).range ≤ M := by
      refine FreeGroup.range_lift_le ?_
      rintro _ ⟨i, rfl⟩
      exact hm i
    exact hrng ⟨w, rfl⟩
  let φ : FreeGroup (Fin 2) →* K :=
    { toFun := fun w => ⟨f (FreeGroup.lift a w), hψ_mem w⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp) }
  refine ⟨φ, fun x y hxy => hψ_inj (hf (congr_arg Subtype.val hxy))⟩

private theorem mean_abs_le {G : Type*} [Group G] {m : (G → ℝ) → ℝ}
    (hpos : ∀ f : G → ℝ, (∀ g, 0 ≤ f g) → (∃ C, ∀ g, |f g| ≤ C) → 0 ≤ m f)
    (hone : m (fun _ => 1) = 1)
    (hlin : ∀ (a b : ℝ) (f₁ f₂ : G → ℝ),
      (∃ C₁, ∀ g, |f₁ g| ≤ C₁) → (∃ C₂, ∀ g, |f₂ g| ≤ C₂) →
      m (fun g => a * f₁ g + b * f₂ g) = a * m f₁ + b * m f₂)
    (f : G → ℝ) (C : ℝ) (hC : ∀ g, |f g| ≤ C) :
    |m f| ≤ C := by
  have h1_bdd : ∃ C₁ : ℝ, ∀ g : G, |(1 : ℝ)| ≤ C₁ := ⟨1, fun _ => by norm_num⟩
  have hf_bdd : ∃ C₂ : ℝ, ∀ g : G, |f g| ≤ C₂ := ⟨C, hC⟩
  have h_upper : m f ≤ C := by
    have h0 := hpos (fun g => C * 1 + (-1) * f g)
      (fun g => by linarith [(abs_le.mp (hC g)).2])
      ⟨2 * C, fun g => abs_le.mpr ⟨by linarith [(abs_le.mp (hC g)).1, (abs_le.mp (hC g)).2],
        by linarith [(abs_le.mp (hC g)).1, (abs_le.mp (hC g)).2]⟩⟩
    rw [hlin C (-1) (fun _ => 1) f h1_bdd hf_bdd, hone] at h0
    linarith
  have h_lower : -C ≤ m f := by
    have h0 := hpos (fun g => C * 1 + 1 * f g)
      (fun g => by linarith [(abs_le.mp (hC g)).1])
      ⟨2 * C, fun g => abs_le.mpr ⟨by linarith [(abs_le.mp (hC g)).1, (abs_le.mp (hC g)).2],
        by linarith [(abs_le.mp (hC g)).1, (abs_le.mp (hC g)).2]⟩⟩
    rw [hlin C 1 (fun _ => 1) f h1_bdd hf_bdd, hone] at h0
    linarith
  exact abs_le.mpr ⟨h_lower, h_upper⟩

private theorem isAmenable_congr {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (h : IsAmenable G₁) : IsAmenable G₂ := by
  obtain ⟨m₁, hpos, hone, hlin, hinv⟩ := h
  refine ⟨fun f => m₁ (fun x => f (e x)), ?_, hone, ?_, ?_⟩
  · intro f hf0 ⟨C, hC⟩
    exact hpos _ (fun x => hf0 (e x)) ⟨C, fun x => hC (e x)⟩
  · intro a b f₁ f₂ ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
    exact hlin a b (fun x => f₁ (e x)) (fun x => f₂ (e x))
      ⟨C₁, fun x => hC₁ (e x)⟩ ⟨C₂, fun x => hC₂ (e x)⟩
  · intro h₂ f ⟨C, hC⟩
    have heq : (fun x : G₁ => f (h₂ * e x)) = (fun x : G₁ => f (e (e.symm h₂ * x))) := by
      ext x; rw [map_mul, e.apply_symm_apply]
    dsimp only
    rw [heq]
    exact hinv (e.symm h₂) (fun x => f (e x)) ⟨C, fun x => hC (e x)⟩

private theorem isAmenable_of_finite (G : Type*) [Group G] [Finite G] : IsAmenable G := by
  cases nonempty_fintype G
  have hcard_pos : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun f => (∑ g : G, f g) / (Fintype.card G : ℝ), ?_, ?_, ?_, ?_⟩
  · intro f hf0 _
    exact div_nonneg (Finset.sum_nonneg fun g _ => hf0 g) hcard_pos.le
  · simp [div_self hcard_pos.ne']
  · intro a b f₁ f₂ _ _
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  · intro h f _
    dsimp only
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft h) f

private theorem isAmenable_of_forall_fg {G : Type*} [Group G]
    (hfg_amen : ∀ H : Subgroup G, Group.FG H → IsAmenable H) :
    IsAmenable G := by
  let I := { H : Subgroup G // Group.FG H }
  haveI : Nonempty I := ⟨⟨⊥, Subgroup.FG.bot⟩⟩
  haveI : IsDirectedOrder I := ⟨fun H₁ H₂ =>
    ⟨⟨H₁.1 ⊔ H₂.1, Subgroup.FG.sup H₁.2 H₂.2⟩,
      (le_sup_left : H₁.1 ≤ H₁.1 ⊔ H₂.1), (le_sup_right : H₂.1 ≤ H₁.1 ⊔ H₂.1)⟩⟩
  haveI : (atTop : Filter I).NeBot := atTop_neBot
  let ω : Ultrafilter I := Ultrafilter.of (atTop : Filter I)
  have hω_le : (ω : Filter I) ≤ atTop := Ultrafilter.of_le (atTop : Filter I)
  haveI : (ω : Filter I).NeBot := ω.neBot
  choose m_sub hm using fun (H : I) => hfg_amen H.1 H.2
  let M : I → (G → ℝ) → ℝ := fun H f => m_sub H (fun x : H.1 => f x.1)
  have hM_tendsto : ∀ (f : G → ℝ) (C : ℝ), (∀ g, |f g| ≤ C) →
      Tendsto (fun H : I => M H f) (ω : Filter I)
        (𝓝 (Filter.limUnder (ω : Filter I) (fun H : I => M H f))) := by
    intro f C hC
    have hmem : ∀ H : I, M H f ∈ Set.Icc (-C) C := fun H =>
      abs_le.mp (mean_abs_le (hm H).1 (hm H).2.1 (hm H).2.2.1 (fun x : H.1 => f x.1) C
        (fun x => hC x.1))
    have hmap_mem : Set.Icc (-C) C ∈ ω.map (fun H : I => M H f) :=
      Filter.mem_map.mpr (Filter.Eventually.of_forall hmem)
    obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (ω.map (fun H : I => M H f)) hmap_mem
    exact tendsto_nhds_limUnder ⟨x, hx⟩
  refine ⟨fun f => Filter.limUnder (ω : Filter I) (fun H : I => M H f), ?_, ?_, ?_, ?_⟩
  · intro f hf0 ⟨C, hC⟩
    exact ge_of_tendsto' (hM_tendsto f C hC) fun H =>
      (hm H).1 (fun x => f x.1) (fun x => hf0 x.1) ⟨C, fun x => hC x.1⟩
  · have hconst : (fun H : I => M H (fun _ => 1)) = fun _ => (1 : ℝ) :=
      funext fun H => (hm H).2.1
    dsimp only
    rw [hconst]
    exact tendsto_const_nhds.limUnder_eq
  · intro a b f₁ f₂ ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
    have ht1 := hM_tendsto f₁ C₁ hC₁
    have ht2 := hM_tendsto f₂ C₂ hC₂
    have hlin_eq : (fun H : I => M H (fun g => a * f₁ g + b * f₂ g)) =
        (fun H : I => a * M H f₁ + b * M H f₂) :=
      funext fun H => (hm H).2.2.1 a b (fun x => f₁ x.1) (fun x => f₂ x.1)
        ⟨C₁, fun x => hC₁ x.1⟩ ⟨C₂, fun x => hC₂ x.1⟩
    dsimp only
    rw [hlin_eq]
    exact ((ht1.const_mul a).add (ht2.const_mul b)).limUnder_eq
  · intro h f ⟨C, hC⟩
    let H₀ : I := ⟨Subgroup.closure ({h} : Set G), Subgroup.isMulFG_iff.mpr ⟨{h}, by simp⟩⟩
    have hev : ∀ᶠ H : I in (ω : Filter I), M H (fun g => f (h * g)) = M H f := by
      refine hω_le ((eventually_ge_atTop H₀).mono fun H hH => ?_)
      have hh : h ∈ H.1 := hH (Subgroup.subset_closure (Set.mem_singleton h))
      exact (hm H).2.2.2 ⟨h, hh⟩ (fun x : H.1 => f x.1) ⟨C, fun x => hC x.1⟩
    exact (Filter.Tendsto.congr' (hev.mono fun _ h => h.symm) (hM_tendsto f C hC)).limUnder_eq

private theorem isAmenable_of_ker_and_range {G Q : Type*} [Group G] [Group Q]
    (φ : G →* Q) (hker : IsAmenable φ.ker) (hrng : IsAmenable φ.range) :
    IsAmenable G := by
  obtain ⟨mN, hN_pos, hN_one, hN_lin, hN_inv⟩ := hker
  obtain ⟨mR, hR_pos, hR_one, hR_lin, hR_inv⟩ := hrng
  let F : (G → ℝ) → φ.range → ℝ := fun f r => mN (fun n : φ.ker => f (r.2.choose * n.1))
  have hF_indep : ∀ (f : G → ℝ) (C : ℝ), (∀ x, |f x| ≤ C) →
      ∀ (r : φ.range) (g : G), φ g = r.1 → F f r = mN (fun n : φ.ker => f (g * n.1)) := by
    intro f C hC r g hg
    let u : G := r.2.choose
    have hu : φ u = r.1 := r.2.choose_spec
    have hn₀_mem : u⁻¹ * g ∈ φ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hu, hg, inv_mul_cancel]
    let n₀ : φ.ker := ⟨u⁻¹ * g, hn₀_mem⟩
    have heq : (fun n : φ.ker => f (g * n.1)) = (fun n : φ.ker => f (u * (n₀ * n).1)) := by
      ext n
      change f (g * n.1) = f (u * ((u⁻¹ * g) * n.1))
      rw [← mul_assoc, mul_inv_cancel_left]
    rw [heq]
    exact (hN_inv n₀ (fun n : φ.ker => f (u * n.1)) ⟨C, fun n => hC _⟩).symm
  have hF_bdd : ∀ (f : G → ℝ) (C : ℝ), (∀ x, |f x| ≤ C) → ∀ r : φ.range, |F f r| ≤ C :=
    fun f C hC r => mean_abs_le hN_pos hN_one hN_lin _ C (fun n => hC _)
  refine ⟨fun f => mR (F f), ?_, ?_, ?_, ?_⟩
  · intro f hf0 ⟨C, hC⟩
    exact hR_pos (F f) (fun r => hN_pos _ (fun n => hf0 _) ⟨C, fun n => hC _⟩)
      ⟨C, hF_bdd f C hC⟩
  · have hF1 : F (fun _ => 1) = fun _ => 1 := funext fun _ => hN_one
    dsimp only
    rw [hF1, hR_one]
  · intro a b f₁ f₂ ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
    have hF_lin : F (fun g => a * f₁ g + b * f₂ g) = fun r => a * F f₁ r + b * F f₂ r :=
      funext fun r => hN_lin a b _ _ ⟨C₁, fun _ => hC₁ _⟩ ⟨C₂, fun _ => hC₂ _⟩
    dsimp only
    rw [hF_lin]
    exact hR_lin a b (F f₁) (F f₂) ⟨C₁, hF_bdd f₁ C₁ hC₁⟩ ⟨C₂, hF_bdd f₂ C₂ hC₂⟩
  · intro h f ⟨C, hC⟩
    let rh : φ.range := ⟨φ h, ⟨h, rfl⟩⟩
    have hF_shift : F (fun x => f (h * x)) = fun r => F f (rh * r) := by
      ext r
      have hφ_mul : φ (h * r.2.choose) = (rh * r).1 := by
        change φ (h * r.2.choose) = φ h * r.1
        rw [map_mul, r.2.choose_spec]
      rw [hF_indep f C hC (rh * r) (h * r.2.choose) hφ_mul]
      dsimp only [F]
      congr 1; ext n; rw [mul_assoc]
    dsimp only
    rw [hF_shift]
    exact hR_inv rh (F f) ⟨C, hF_bdd f C hC⟩

/-! ### Proof of Proposition 2.4 -/

private noncomputable def mkSymmetricProb {H : Type*} [Group H] (hfg : Group.FG H) :
    SymmetricFinSuppGenProb H := by
  let S₀ : Finset H := (Group.isMulFG_iff.mp hfg).choose
  have hS₀ : Subgroup.closure (S₀ : Set H) = ⊤ := (Group.isMulFG_iff.mp hfg).choose_spec
  let supp : Finset H := S₀ ∪ S₀.image (fun x => x⁻¹) ∪ {1}
  have h1_mem : (1 : H) ∈ supp := by simp [supp]
  have hcard_pos : 0 < (supp.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, h1_mem⟩)
  have hsymm_mem : ∀ x : H, x ∈ supp → x⁻¹ ∈ supp := by
    intro x hx
    simp only [supp, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hx ⊢
    rcases hx with ((hx0 | ⟨y, hy0, rfl⟩) | rfl)
    · exact Or.inl (Or.inr ⟨x, hx0, rfl⟩)
    · rw [inv_inv]; exact Or.inl (Or.inl hy0)
    · rw [inv_one]; exact Or.inr rfl
  refine
    { prob := fun h => if h ∈ supp then 1 / (supp.card : ℝ) else 0
      support := supp
      prob_nonneg := fun h => by split_ifs <;> positivity
      mem_support_iff := fun h => by
        split_ifs with hh
        · exact ⟨fun _ => div_pos zero_lt_one hcard_pos, fun _ => hh⟩
        · exact ⟨fun hc => (hh hc).elim, fun hc => (lt_irrefl (0 : ℝ) hc).elim⟩
      sum_eq_one := by
        have hsum : ∑ h ∈ supp, (if h ∈ supp then 1 / (supp.card : ℝ) else 0) =
            ∑ _h ∈ supp, (1 / (supp.card : ℝ)) :=
          Finset.sum_congr rfl fun h hh => if_pos hh
        rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcard_pos.ne']
      symm := fun h => by
        have hiff : h⁻¹ ∈ supp ↔ h ∈ supp :=
          ⟨fun hi => inv_inv h ▸ hsymm_mem h⁻¹ hi, hsymm_mem h⟩
        by_cases hh : h ∈ supp
        · rw [if_pos (hiff.mpr hh), if_pos hh]
        · rw [if_neg (mt hiff.mp hh), if_neg hh]
      generates := by
        rw [eq_top_iff, ← hS₀]
        refine Subgroup.closure_mono ?_
        intro x hx
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ hx)) }

/-- **Proposition 2.4** (Mixed-factor master-product reduction, version 1):
Proved internally from `AB98CapraceInput`, `TitsLinearInput`, and the geometric atomic steps in
`MCF26ProductEngineInput` (constructing the initial `ProductReductionState` internally!). -/
theorem prop_2_4_mixed_factor_master
    {X Γ : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group Γ]
    (ρ : Γ →* (X ≃ᵢ X)) (hgeom : IsGeometricAction ρ)
    (L : Subgroup Γ) (Y : Set X)
    (hY_closed : IsClosed Y) (hY_conv : IsGeodConvex Y)
    (hY_inv : ∀ g ∈ L, ∀ y ∈ Y, ρ g y ∈ Y)
    (hY_coc : IsCocompactOn (ρ.comp L.subtype) Y)
    (S : ProductSplittingData ρ L Y)
    (o_fac : ∀ i : Fin S.k, S.factor i)
    (I_B : Set (Fin S.k))
    (hAdm : ∀ i ∈ I_B,
      ∀ C : Set (@VisualBoundary (S.factor i) (S.factor_metric i).toPseudoMetricSpace),
        @IsTitsComponent (S.factor i) (S.factor_metric i) (o_fac i) C →
        @HasTitsDiamGePi (S.factor i) (S.factor_metric i) (o_fac i) C →
        @IsAdmissibleTitsComponent (S.factor i) (S.factor_metric i) (o_fac i) C)
    (K₀ : Subgroup S.L₀)
    (hfix : ∀ r : Fin S.k, r ∉ I_B → ∃ x_r : S.factor r, ∀ g ∈ K₀, S.projFac r g x_r = x_r)
    (hAB : AB98CapraceInput ρ)
    (hTit : TitsLinearInput)
    (hMCF : MCF26ProductEngineInput) :
    IsVirtuallyAbelian K₀ ∨ ContainsF2 K₀ := by
  by_contra! hnot
  rcases hnot with ⟨hnoVA, hnoF2⟩
  have hX_ne : Nonempty X := ⟨S.hY'_min.1.some⟩
  let ι₀ : S.L₀ →* Γ := L.subtype.comp S.L₀.subtype
  have hι₀_inj : Function.Injective ι₀ := L.subtype_injective.comp S.L₀.subtype_injective
  have hK₀_nonamen : ¬ IsAmenable K₀ := by
    intro hAmen
    have hAmen' : IsAmenable (K₀.map ι₀) :=
      isAmenable_congr (equivMapOfInjective ι₀ hι₀_inj K₀) hAmen
    have hVA' := hAB.virtuallyAbelian_of_amenable hX_ne hgeom (K₀.map ι₀) hAmen'
    exact hnoVA (isVirtuallyAbelian_congr (equivMapOfInjective ι₀ hι₀_inj K₀).symm hVA')
  have hex_K0' : ∃ H : Subgroup K₀, Group.FG H ∧ ¬ IsAmenable H := by
    by_contra! hall
    exact hK₀_nonamen (isAmenable_of_forall_fg hall)
  obtain ⟨K₀_sub, hK₀_sub_fg, hK₀_sub_nonamen⟩ := hex_K0'
  let K₀' : Subgroup S.L₀ := K₀_sub.map K₀.subtype
  have hK₀'_le : K₀' ≤ K₀ := by
    rintro _ ⟨x, _, rfl⟩; exact x.2
  have eK₀' : K₀_sub ≃* K₀' := equivMapOfInjective K₀.subtype K₀.subtype_injective K₀_sub
  haveI : Group.FG K₀_sub := hK₀_sub_fg
  haveI : Group.FG K₀' := IsMulFG.of_surjective eK₀'.toMonoidHom eK₀'.surjective
  have hK₀'_nonamen : ¬ IsAmenable K₀' := fun h => hK₀_sub_nonamen (isAmenable_congr eK₀'.symm h)
  have hK₀'_noF2 : ¬ ContainsF2 K₀' := fun h =>
    hnoF2 (containsF2_of_injective (Subgroup.inclusion hK₀'_le)
      (Subgroup.inclusion_injective hK₀'_le) h)
  let φ_euc : K₀' →* (EuclideanSpace ℝ (Fin S.m) ≃ᵢ EuclideanSpace ℝ (Fin S.m)) :=
    S.projEuc.comp K₀'.subtype
  have hrng_amen : IsAmenable φ_euc.range :=
    hTit.amenable_of_fg_no_F2_euc S.m K₀' φ_euc hK₀'_noF2
  have hker_nonamen : ¬ IsAmenable φ_euc.ker := fun hker =>
    hK₀'_nonamen (isAmenable_of_ker_and_range φ_euc hker hrng_amen)
  have hex_K1_sub : ∃ M : Subgroup φ_euc.ker, Group.FG M ∧ ¬ IsAmenable M := by
    by_contra! hall
    exact hker_nonamen (isAmenable_of_forall_fg hall)
  obtain ⟨M_sub, hM_fg, hM_nonamen⟩ := hex_K1_sub
  let ι_ker : φ_euc.ker →* S.L₀ := K₀'.subtype.comp φ_euc.ker.subtype
  have hι_ker_inj : Function.Injective ι_ker :=
    K₀'.subtype_injective.comp φ_euc.ker.subtype_injective
  let K₁ : Subgroup S.L₀ := M_sub.map ι_ker
  have eK₁ : M_sub ≃* K₁ := equivMapOfInjective ι_ker hι_ker_inj M_sub
  haveI : Group.FG M_sub := hM_fg
  have hK₁_fg : Group.FG K₁ := IsMulFG.of_surjective eK₁.toMonoidHom eK₁.surjective
  have hK₁_nonamen : ¬ IsAmenable K₁ := fun h => hM_nonamen (isAmenable_congr eK₁.symm h)
  have hK₁_le_K₀ : K₁ ≤ K₀ := by
    rintro _ ⟨m, _, rfl⟩
    exact hK₀'_le m.1.2
  have hK₁_fixEuc : ∀ g ∈ K₁, S.projEuc g 0 = 0 := by
    rintro _ ⟨m, _, rfl⟩
    have hm_ker : φ_euc m.1 = 1 := m.2
    change (φ_euc m.1) 0 = 0
    rw [hm_ker]; rfl
  have hK₁_fixIR : ∀ r : Fin S.k, r ∉ I_B → ∃ x'_r : S.factor r, ∀ g ∈ K₁, S.projFac r g x'_r = x'_r :=
    fun r hr => by
      obtain ⟨x_r, hx_r⟩ := hfix r hr
      exact ⟨x_r, fun g hg => hx_r g (hK₁_le_K₀ hg)⟩
  -- Construct GeometricProductSetup on S.Y'
  have hY'_proper : ProperSpace S.Y' := ProperSpace.of_isClosed S.hY'_min.2.1
  have hY'_cat0 : CompleteCAT0Space S.Y' :=
    { toCompleteSpace := @complete_of_proper S.Y' _ hY'_proper
      exists_mid := fun x v => by
        obtain ⟨m₀, hm₀⟩ := CompleteCAT0Space.exists_mid x.1 v.1
        have hm_mem : m₀ ∈ S.Y' := S.hY'_min.2.2.1 x.1 x.2 v.1 v.2 (1 / 2)
          ⟨by norm_num, by norm_num⟩ m₀ hm₀
        exact ⟨⟨m₀, hm_mem⟩, fun z => hm₀ z.1⟩ }
  let ρ' : S.L₀ →* (S.Y' ≃ᵢ S.Y') :=
    { toFun := fun g =>
        { toEquiv :=
            { toFun := fun y => ⟨ρ g.1.1 y.1, S.hY'_min.2.2.2.1 g.1 y.1 y.2⟩
              invFun := fun y => ⟨ρ (g.1⁻¹).1 y.1, S.hY'_min.2.2.2.1 g.1⁻¹ y.1 y.2⟩
              left_inv := fun y => Subtype.ext (by
                change ρ g.1.1⁻¹ (ρ g.1.1 y.1) = y.1
                rw [map_inv]; exact (ρ g.1.1).symm_apply_apply y.1)
              right_inv := fun y => Subtype.ext (by
                change ρ g.1.1 (ρ g.1.1⁻¹ y.1) = y.1
                rw [map_inv]; exact (ρ g.1.1).apply_symm_apply y.1) }
          isometry_toFun := Isometry.of_dist_eq fun x y => (ρ g.1.1).isometry.dist_eq x.1 y.1 }
      map_one' := by
        ext y
        change (ρ 1) y.1 = y.1; rw [map_one]; rfl
      map_mul' := fun g₁ g₂ => by
        ext y
        change ρ (g₁.1.1 * g₂.1.1) y.1 = ρ g₁.1.1 (ρ g₂.1.1 y.1)
        rw [map_mul]; rfl }
  have hρ'_pd : IsProperlyDiscontinuousAction ρ' := by
    intro K hK
    let KX : Set X := Subtype.val '' K
    have hKX : IsCompact KX := hK.image continuous_subtype_val
    refine ((hgeom.1 KX hKX).preimage hι₀_inj.injOn).subset ?_
    rintro g ⟨y', ⟨y, hyK, hy'⟩, hy'K⟩
    exact ⟨(ρ' g y).1, ⟨y.1, ⟨y, hyK, rfl⟩, rfl⟩, ⟨y', hy'K, congr_arg Subtype.val hy'.symm⟩⟩
  have hρ'_coc : IsCocompactOn ρ' Set.univ := by
    obtain ⟨KY, _, hKY_comp, hKY_cov⟩ := hY_coc
    let proj : X → X := projConvex S.hY'_min.2.1 S.hY'_min.1 S.hY'_min.2.2.1
    have hproj_cont : Continuous proj :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
        simpa only [NNReal.coe_one, one_mul] using
          dist_projConvex_projConvex_le S.hY'_min.2.1 S.hY'_min.1 S.hY'_min.2.2.1 x y).continuous
    have hproj_id : ∀ y ∈ S.Y', proj y = y := fun y hy =>
      (eq_projConvex_of_dist_le S.hY'_min.2.1 S.hY'_min.1 S.hY'_min.2.2.1 hy
        (fun q _ => by rw [dist_self]; exact dist_nonneg)).symm
    have hproj_equiv : ∀ (l : L) (x : X), proj (ρ l.1 x) = ρ l.1 (proj x) := by
      intro l x
      symm
      refine eq_projConvex_of_dist_le S.hY'_min.2.1 S.hY'_min.1 S.hY'_min.2.2.1
        (S.hY'_min.2.2.2.1 l (proj x) (projConvex_mem _ _ _ x)) fun q hq => ?_
      rw [(ρ l.1).isometry.dist_eq]
      have hq' : ρ (l⁻¹).1 q ∈ S.Y' := S.hY'_min.2.2.2.1 l⁻¹ q hq
      have hle := dist_projConvex_le S.hY'_min.2.1 S.hY'_min.1 S.hY'_min.2.2.1 x hq'
      have heq : dist x (ρ (l⁻¹).1 q) = dist (ρ l.1 x) q := by
        calc dist x (ρ (l⁻¹).1 q)
          _ = dist (ρ l.1 x) (ρ l.1 (ρ l.1⁻¹ q)) := ((ρ l.1).isometry.dist_eq _ _).symm
          _ = dist (ρ l.1 x) q := by
              rw [map_inv]; exact congrArg (dist _) ((ρ l.1).apply_symm_apply q)
      rwa [← heq]
    let proj' : X → S.Y' := fun x => ⟨proj x, projConvex_mem _ _ _ x⟩
    have hproj'_cont : Continuous proj' := hproj_cont.subtype_mk _
    let K₁' : Set S.Y' := proj' '' KY
    have hK₁'_comp : IsCompact K₁' := hKY_comp.image hproj'_cont
    let actL : L → S.Y' → S.Y' := fun u w => ⟨ρ u.1 w.1, S.hY'_min.2.2.2.1 u w.1 w.2⟩
    have hactL_cont : ∀ u : L, Continuous (actL u) := fun u =>
      ((ρ u.1).continuous.comp continuous_subtype_val).subtype_mk _
    haveI : S.L₀.FiniteIndex := S.L₀_finIdx
    haveI : Finite (L ⧸ S.L₀) := Subgroup.finite_quotient_of_finiteIndex
    let K₂' : Set S.Y' := ⋃ q : L ⧸ S.L₀, actL (q.out)⁻¹ '' K₁'
    refine ⟨K₂', Set.subset_univ _,
      isCompact_iUnion (fun q => hK₁'_comp.image (hactL_cont _)), fun y _ => ?_⟩
    obtain ⟨l, hl⟩ := hKY_cov y.1 (S.hY'_sub y.2)
    have hly_mem : (⟨ρ l.1 y.1, S.hY'_min.2.2.2.1 l y.1 y.2⟩ : S.Y') ∈ K₁' := by
      refine ⟨ρ l.1 y.1, hl, Subtype.ext ?_⟩
      change proj (ρ l.1 y.1) = ρ l.1 y.1
      rw [hproj_equiv l y.1, hproj_id y.1 y.2]
    obtain ⟨g, hg⟩ := QuotientGroup.mk_out_eq_mul S.L₀ l
    refine ⟨g⁻¹, Set.mem_iUnion.mpr ⟨QuotientGroup.mk l, ?_⟩⟩
    refine ⟨⟨ρ l.1 y.1, S.hY'_min.2.2.2.1 l y.1 y.2⟩, hly_mem, Subtype.ext ?_⟩
    have hgeq : (g⁻¹ : S.L₀).1 = ((QuotientGroup.mk l : L ⧸ S.L₀).out)⁻¹ * l := by
      change g.1⁻¹ = ((QuotientGroup.mk l : L ⧸ S.L₀).out)⁻¹ * l
      rw [hg]; group
    change ρ (((QuotientGroup.mk l : L ⧸ S.L₀).out)⁻¹ : L).1 (ρ l.1 y.1) = ρ (g⁻¹ : S.L₀).1.1 y.1
    rw [hgeq]
    change ρ (((QuotientGroup.mk l : L ⧸ S.L₀).out)⁻¹ : L).1 (ρ l.1 y.1) =
      ρ ((((QuotientGroup.mk l : L ⧸ S.L₀).out)⁻¹ : L).1 * l.1) y.1
    rw [map_mul, IsometryEquiv.mul_apply]
  let setup : GeometricProductSetup S.factor S.factor_metric S.L₀ S.projEuc S.projFac :=
    { Y' := S.Y'
      instMetric := inferInstance
      instCAT0 := hY'_cat0
      instProper := hY'_proper
      ρ' := ρ'
      hρ'_geom := ⟨hρ'_pd, hρ'_coc⟩
      splitEquiv := S.splitEquiv
      split_isom := S.split_isom
      proj_compat := S.proj_compat }
  -- Finite geometric Tits dimension on each factor
  have hex_dfac : ∀ i : Fin S.k,
      ∃ d : ℕ, @HasGeomTitsDimLE (S.factor i) (S.factor_metric i) (o_fac i) Set.univ d := by
    intro i
    letI : MetricSpace (S.factor i) := S.factor_metric i
    haveI : CompleteCAT0Space (S.factor i) := S.factor_cat0 i
    haveI : ProperSpace (S.factor i) := S.factor_proper i
    exact hMCF.cocompact_finite_geomTitsDim (S.factor i) S.L₀ (S.projFac i) (o_fac i)
      (S.proj_cocompact i)
  choose d_fac hd_fac using hex_dfac
  have hd_fac_IB : ∀ i ∈ I_B,
      @HasGeomTitsDimLE (S.factor i) (S.factor_metric i) (o_fac i) Set.univ (d_fac i) :=
    fun i _ => hd_fac i
  -- Construct initial ProductReductionState
  have hfin0_eq : ∀ u : EuclideanSpace ℝ (Fin 0), u = 0 :=
    fun u => PiLp.ext fun j => Fin.elim0 j
  let st₀ : ProductReductionState S.factor S.factor_metric S.projEuc S.projFac I_B K₁ d_fac :=
    { δ := 1
      K' := K₁
      hK'_sub := fun g hg => ⟨g, hg, by simp⟩
      hK'_fg := hK₁_fg
      hK'_nonamen := hK₁_nonamen
      hK'_fixEuc := ⟨0, hK₁_fixEuc⟩
      hK'_fixIR := hK₁_fixIR
      flatDim := fun _ => 0
      P_set := fun _ => Set.univ
      W_type := S.factor
      W_metric := S.factor_metric
      W_cat0 := S.factor_cat0
      W_proper := S.factor_proper
      W_nonempty := S.factor_nonempty
      P_closed := fun i _ =>
        @isClosed_univ (S.factor i) (S.factor_metric i).toUniformSpace.toTopologicalSpace
      P_conv := fun _ _ _ _ _ _ _ _ _ _ => trivial
      P_inv := fun _ _ _ _ _ _ => trivial
      P_split := fun i _ =>
        { toFun := fun x => (0, x.1)
          invFun := fun p => ⟨p.2, trivial⟩
          left_inv := fun x => Subtype.ext rfl
          right_inv := fun p => Prod.ext (hfin0_eq p.1).symm rfl }
      P_isom := fun i _ x y => by
        letI : MetricSpace (S.factor i) := S.factor_metric i
        change dist x.1 y.1 =
          Real.sqrt (dist (0 : EuclideanSpace ℝ (Fin 0)) 0 ^ 2 + dist x.1 y.1 ^ 2)
        rw [dist_self]
        norm_num
      W_act := fun i _ => (S.projFac i).comp K₁.subtype
      P_act_triv_euc := fun _ _ _ _ => rfl
      W_dichot := fun i _ => Or.inr (S.factor_unbounded i)
      P_eq_univ_of_r0 := fun _ _ _ _ => rfl
      flatDim_le := fun _ _ _ => Nat.zero_le _ }
  -- Minimize complexity via Nat.find
  have hex_comp : ∃ c : ℕ,
      ∃ st : ProductReductionState S.factor S.factor_metric S.projEuc S.projFac I_B K₁ d_fac,
        st.complexity = c :=
    ⟨st₀.complexity, st₀, rfl⟩
  let c_min : ℕ := Nat.find hex_comp
  obtain ⟨st, hst_eq⟩ := Nat.find_spec hex_comp
  have hst_min : ∀ st' : ProductReductionState S.factor S.factor_metric S.projEuc S.projFac
      I_B K₁ d_fac, ¬ (st'.complexity < st.complexity) := by
    intro st' hlt
    rw [hst_eq] at hlt
    exact Nat.find_min hex_comp hlt ⟨st', rfl⟩
  -- st.K' cannot contain F2 (back-conjugate into K₁ ≤ K₀)
  have hnoF2_st : ¬ ContainsF2 st.K' := by
    intro hF2
    have hconj_mem : ∀ g : st.K', st.δ⁻¹ * g.1 * st.δ ∈ K₀ := by
      intro g
      obtain ⟨k, hk, hgk⟩ := st.hK'_sub g.2
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hgk
      change st.δ⁻¹ * g.1 * st.δ ∈ K₀
      rw [← hgk]
      have : st.δ⁻¹ * (st.δ * k * st.δ⁻¹) * st.δ = k := by group
      rw [this]
      exact hK₁_le_K₀ hk
    let ψ : st.K' →* K₀ :=
      { toFun := fun g => ⟨st.δ⁻¹ * g.1 * st.δ, hconj_mem g⟩
        map_one' := Subtype.ext (by change st.δ⁻¹ * 1 * st.δ = 1; group)
        map_mul' := fun a b => Subtype.ext (by
          change st.δ⁻¹ * (a.1 * b.1) * st.δ = (st.δ⁻¹ * a.1 * st.δ) * (st.δ⁻¹ * b.1 * st.δ)
          group) }
    have hψ_inj : Function.Injective ψ := by
      intro a b hab
      apply Subtype.ext
      have hval : st.δ⁻¹ * a.1 * st.δ = st.δ⁻¹ * b.1 * st.δ := congr_arg Subtype.val hab
      calc a.1 = st.δ * (st.δ⁻¹ * a.1 * st.δ) * st.δ⁻¹ := by group
        _ = st.δ * (st.δ⁻¹ * b.1 * st.δ) * st.δ⁻¹ := by rw [hval]
        _ = b.1 := by group
    exact hnoF2 (containsF2_of_injective ψ hψ_inj hF2)
  -- Exclude st.complexity = 0 by proper discontinuity and nonamenability
  have hpos_comp : 0 < st.complexity := by
    refine Nat.pos_of_ne_zero fun hzero => ?_
    have hno_unbdd : ∀ i ∈ I_B, ¬ st.isUnbdd i := by
      intro i hi hunb
      have hle := st.flatDim_le i hi hunb
      have hterm : 1 ≤ d_fac i + 1 - st.flatDim i := by omega
      have hsum_le : (if i ∈ I_B ∧ st.isUnbdd i then d_fac i + 1 - st.flatDim i else 0) ≤
          st.complexity := by
        unfold ProductReductionState.complexity
        exact Finset.single_le_sum
          (f := fun j => if j ∈ I_B ∧ st.isUnbdd j then d_fac j + 1 - st.flatDim j else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [if_pos ⟨hi, hunb⟩, hzero] at hsum_le
      omega
    obtain ⟨o'₀, ho'₀⟩ := st.hK'_fixEuc
    have hex_xfac : ∀ i : Fin S.k, ∃ xi : S.factor i, ∀ g : st.K', S.projFac i g.1 xi = xi := by
      intro i
      by_cases hi : i ∈ I_B
      · have hsub_W : Subsingleton (st.W_type i) :=
          (st.W_dichot i hi).resolve_right (hno_unbdd i hi)
        let wi : st.W_type i := (st.W_nonempty i).some
        let pi : st.P_set i := (st.P_split i hi).symm (0, wi)
        refine ⟨pi.1, fun g => ?_⟩
        have hact := st.P_act_triv_euc i hi g pi
        have hpi_eq : st.P_split i hi pi = (0, wi) := (st.P_split i hi).apply_symm_apply _
        rw [hpi_eq] at hact
        dsimp only at hact
        have hw_eq : st.W_act i hi g wi = wi := @Subsingleton.elim _ hsub_W _ _
        rw [hw_eq, ← hpi_eq] at hact
        exact congr_arg Subtype.val ((st.P_split i hi).injective hact)
      · obtain ⟨xi, hxi⟩ := st.hK'_fixIR i hi
        exact ⟨xi, fun g => hxi g.1 g.2⟩
    choose xfac hxfac using hex_xfac
    let y_fix : S.Y' := S.splitEquiv.symm (o'₀, xfac)
    have hy_fix : ∀ g : st.K', ρ' g.1 y_fix = y_fix := by
      intro g
      apply S.splitEquiv.injective
      rw [setup.proj_compat g.1 y_fix]
      dsimp only [y_fix]
      rw [S.splitEquiv.apply_symm_apply]
      exact Prod.ext (ho'₀ g.1 g.2) (funext fun i => hxfac i g)
    have hfin_set : (st.K' : Set S.L₀).Finite := by
      refine (hρ'_pd {y_fix} isCompact_singleton).subset ?_
      intro g hg
      exact ⟨y_fix, ⟨y_fix, rfl, hy_fix ⟨g, hg⟩⟩, rfl⟩
    haveI : Finite st.K' := hfin_set
    exact st.hK'_nonamen (isAmenable_of_finite st.K')
  -- Fresh symmetric probability measure μ on st.K' and MCF26 3-case dispatch
  let μ : SymmetricFinSuppGenProb st.K' := mkSymmetricProb st.hK'_fg
  by_cases hcase2 : ∃ (j : Fin S.k) (hj : j ∈ I_B), st.isUnbdd j ∧ st.hasBdryFix j hj
  · obtain ⟨st', hlt⟩ := hMCF.case2_bdryFix_drop S.factor_cat0 S.factor_proper setup hd_fac_IB
      st hnoF2_st hcase2
    exact hst_min st' hlt
  · have hno_bf : ∀ (i : Fin S.k) (hi : i ∈ I_B), st.isUnbdd i → ¬ st.hasBdryFix i hi :=
      fun i hi hunb hbf => hcase2 ⟨i, hi, hunb, hbf⟩
    by_cases hcase3 : ∃ (j : Fin S.k) (hj : j ∈ I_B), st.isUnbdd j ∧
        ∃ o_W : st.W_type j,
          @HasZeroWalkDrift (st.W_type j) st.K' (st.W_metric j) _ (st.W_act j hj) μ o_W
    · obtain ⟨st', hlt⟩ := hMCF.case3_zeroDrift_drop S.factor_cat0 S.factor_proper setup hd_fac_IB
        st μ hnoF2_st hno_bf hcase3
      exact hst_min st' hlt
    · have hterm := hMCF.terminal_five_class S.factor_cat0 S.factor_proper S.factor_irred setup
        hd_fac_IB hAdm st μ hpos_comp fun i hi hunb =>
          ⟨hno_bf i hi hunb, fun o_W hzd => hcase3 ⟨i, hi, hunb, o_W, hzd⟩⟩
      rcases hterm with hF2 | ⟨st', hlt⟩
      · exact hnoF2_st hF2
      · exact hst_min st' hlt

/-! ### Proofs of Theorem 1.1(2) and Theorem 1.1(1) -/

private theorem isCommensurated_comap {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (φ : G₁ →* G₂) {A B : Subgroup G₂} (h : IsCommensurated A B) :
    IsCommensurated (A.comap φ) (B.comap φ) := by
  refine ⟨Subgroup.comap_mono h.1, fun b hb => ?_⟩
  have heq : (A.comap φ) ⊓ (A.comap φ).map (MulAut.conj b).toMonoidHom =
      (A ⊓ A.map (MulAut.conj (φ b)).toMonoidHom).comap φ := by
    ext x
    simp only [Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨φ y, hy, by simp [map_mul]⟩
    · rintro ⟨a, ha, hax⟩
      refine ⟨b⁻¹ * x * b, ?_, by group⟩
      have : φ (b⁻¹ * x * b) = a := by
        rw [map_mul, map_mul, map_inv, ← hax]
        group
      rwa [this]
  rw [heq]
  exact (h.2 (φ b) hb).comap φ

private theorem le_of_isCommensuratedChain {G : Type*} [Group G] {H L : Subgroup G}
    (h : IsCommensuratedChain H L) : H ≤ L := by
  rcases h with ⟨r, C, hC0, hCr, hCstep⟩
  have hall : ∀ n : ℕ, (hn : n ≤ r) → C 0 ≤ C ⟨n, Nat.lt_succ_of_le hn⟩ := by
    intro n
    induction n with
    | zero => intro _; exact le_rfl
    | succ n ih =>
      intro hn1
      have hn : n ≤ r := Nat.le_of_succ_le hn1
      let j : Fin r := ⟨n, hn1⟩
      exact (ih hn).trans (hCstep j).1
  rw [← hC0, ← hCr]
  exact hall r le_rfl

/-- **Theorem 1.1(2)** (`[CLS26a, CLS26b]`-free and `[KL20]`-free mixed-factor version, version 1). -/
theorem theorem_1_1_part2_proved
    {X Γ : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group Γ]
    (ρ : Γ →* (X ≃ᵢ X)) (hgeom : IsGeometricAction ρ)
    (L : Subgroup Γ) (Y : Set X)
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hY_conv : IsGeodConvex Y)
    (hY_inv : ∀ g ∈ L, ∀ y ∈ Y, ρ g y ∈ Y)
    (hY_coc : IsCocompactOn (ρ.comp L.subtype) Y)
    (hY_unbdd : ¬ Bornology.IsBounded Y)
    (S : ProductSplittingData ρ L Y)
    (o_fac : ∀ i : Fin S.k, S.factor i)
    (hAdm : ∀ i : Fin S.k,
      (∀ g : S.L₀, ¬ @IsRankOneIsometry (S.factor i) (S.factor_metric i) (S.projFac i g)) →
      ∀ C : Set (@VisualBoundary (S.factor i) (S.factor_metric i).toPseudoMetricSpace),
        @IsTitsComponent (S.factor i) (S.factor_metric i) (o_fac i) C →
        @HasTitsDiamGePi (S.factor i) (S.factor_metric i) (o_fac i) C →
        @IsAdmissibleTitsComponent (S.factor i) (S.factor_metric i) (o_fac i) C)
    (H : Subgroup Γ) (hchain : IsCommensuratedChain H L)
    (hBal : ∀ i : Fin S.k,
      @Bal95VisibilityInput (S.factor i) (S.factor_metric i) (S.factor_cat0 i) (S.factor_proper i) (o_fac i))
    (hAB : AB98CapraceInput ρ)
    (hTit : TitsLinearInput)
    (hWTA : WTA26CoreInput)
    (hMCF : MCF26ProductEngineInput) :
    IsVirtuallyAbelian H ∨ ContainsF2 H := by
  have hH_le_L : H ≤ L := le_of_isCommensuratedChain hchain
  rcases hchain with ⟨r, C, hC0, hCr, hCstep⟩
  let ι₀ : S.L₀ →* Γ := L.subtype.comp S.L₀.subtype
  let D : Fin (r + 1) → Subgroup S.L₀ := fun j => (C j).comap ι₀
  have hD_last : ∀ g : S.L₀, g ∈ D (Fin.last r) := by
    intro g
    change g.1.1 ∈ C (Fin.last r)
    rw [hCr]; exact g.1.2
  have hD_step : ∀ j : Fin r, IsCommensurated (D j.castSucc) (D j.succ) :=
    fun j => isCommensurated_comap ι₀ (hCstep j)
  -- Relate D 0 to finite-index subgroup of H
  let L₀' : Subgroup Γ := S.L₀.map L.subtype
  have hL₀'_sub : L₀'.subgroupOf L = S.L₀ := by
    ext x
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map]
    exact ⟨fun ⟨y, hy, hyx⟩ => L.subtype_injective hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  haveI : S.L₀.FiniteIndex := S.L₀_finIdx
  haveI : L₀'.IsFiniteRelIndex L :=
    Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr (by rwa [hL₀'_sub])
  haveI : L₀'.IsFiniteRelIndex H := Subgroup.isFiniteRelIndex_of_le_right L₀' hH_le_L
  have hH₀_fi : (L₀'.subgroupOf H).FiniteIndex := Subgroup.IsFiniteRelIndex.to_finiteIndex_subgroupOf
  let eD0 : D 0 ≃* L₀'.subgroupOf H :=
    { toFun := fun g => ⟨⟨g.1.1.1, by have hg2 : g.1.1.1 ∈ C 0 := g.2; rwa [hC0] at hg2⟩,
        ⟨g.1.1, g.1.2, rfl⟩⟩
      invFun := fun x =>
        ⟨⟨⟨x.1.1, hH_le_L x.1.2⟩, by
          obtain ⟨y, hy, hyx⟩ := x.2
          have : (⟨x.1.1, hH_le_L x.1.2⟩ : L) = y := Subtype.ext hyx.symm
          rwa [this]⟩,
         by change x.1.1 ∈ C 0; rw [hC0]; exact x.1.2⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext (Subtype.ext rfl))
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      map_mul' := fun _ _ => rfl }
  have htransfer : IsVirtuallyAbelian (D 0) ∨ ContainsF2 (D 0) →
      IsVirtuallyAbelian H ∨ ContainsF2 H := by
    rintro (hVA | hF2)
    · exact Or.inl (isVirtuallyAbelian_of_finiteIndex hH₀_fi (isVirtuallyAbelian_congr eD0 hVA))
    · exact Or.inr (containsF2_of_injective
        ((L₀'.subgroupOf H).subtype.comp eD0.toMonoidHom)
        ((L₀'.subgroupOf H).subtype_injective.comp eD0.injective) hF2)
  -- Partition factors into I_R and I_B
  let I_R : Set (Fin S.k) :=
    { i : Fin S.k | ∃ g : S.L₀, @IsRankOneIsometry (S.factor i) (S.factor_metric i) (S.projFac i g) }
  let I_B : Set (Fin S.k) := I_Rᶜ
  -- Downward induction along D on each rank-one factor i ∈ I_R
  have hIR_dichot : ∀ i ∈ I_R,
      (∃ xi : S.factor i, ∀ g ∈ D 0, S.projFac i g xi = xi) ∨ ContainsF2 (D 0) := by
    intro i hi
    letI : MetricSpace (S.factor i) := S.factor_metric i
    haveI : CompleteCAT0Space (S.factor i) := S.factor_cat0 i
    haveI : ProperSpace (S.factor i) := S.factor_proper i
    have hind : ∀ n : ℕ, ∀ hn : n ≤ r,
        let idx : Fin (r + 1) := ⟨r - n, by omega⟩
        (∃ xi : S.factor i, ∀ g ∈ D idx, S.projFac i g xi = xi) ∨
        ((∃ g : D idx, IsRankOneIsometry (S.projFac i g.1)) ∧
         (∀ M : Subgroup (D idx), M.FiniteIndex →
           ∀ ξ : VisualBoundary (S.factor i),
             ∃ g ∈ M, isoActBoundary (S.projFac i g.1) ξ ≠ ξ)) := by
      intro n
      induction n with
      | zero =>
        intro _
        dsimp only
        have hidx : (⟨r - 0, by omega⟩ : Fin (r + 1)) = Fin.last r := Fin.ext (Nat.sub_zero r)
        rw [hidx]
        right
        obtain ⟨g₀, hg₀⟩ := hi
        refine ⟨⟨⟨g₀, hD_last g₀⟩, hg₀⟩, fun M hM ξ => ?_⟩
        haveI : M.FiniteIndex := hM
        have hsurj : Function.Surjective (D (Fin.last r)).subtype :=
          fun g => ⟨⟨g, hD_last g⟩, rfl⟩
        have hM₀_fi : (M.map (D (Fin.last r)).subtype).FiniteIndex :=
          Subgroup.FiniteIndex.map_of_surjective M hsurj
        obtain ⟨g, ⟨m, hmM, rfl⟩, hne⟩ := S.proj_nofix_finIdx i _ hM₀_fi ξ
        exact ⟨m, hmM, hne⟩
      | succ n ih =>
        intro hn1
        have hn : n ≤ r := Nat.le_of_succ_le hn1
        let j : Fin r := ⟨r - (n + 1), by omega⟩
        have hsucc : j.succ = (⟨r - n, by omega⟩ : Fin (r + 1)) := Fin.ext (by dsimp [j]; omega)
        have hcast : j.castSucc = (⟨r - (n + 1), by omega⟩ : Fin (r + 1)) := rfl
        have hih := ih hn
        dsimp only at hih ⊢
        rw [← hsucc] at hih
        rw [← hcast]
        have hcomm_j := hD_step j
        rcases hih with ⟨xi, hxi⟩ | ⟨hr1_j, hnofix_j⟩
        · exact Or.inl ⟨xi, fun g hg => hxi g (hcomm_j.1 hg)⟩
        · let K_sub : Subgroup (D j.succ) := (D j.castSucc).subgroupOf (D j.succ)
          have htop : (D j.succ).comap (D j.succ).subtype = (⊤ : Subgroup (D j.succ)) := by
            ext x; simp
          have hcomm_sub : IsCommensurated K_sub ⊤ := by
            rw [← htop]; exact isCommensurated_comap (D j.succ).subtype hcomm_j
          rcases lem_2_3_commensurated_inheritance ((S.projFac i).comp (D j.succ).subtype)
            (o_fac i) hr1_j hnofix_j K_sub hcomm_sub (hBal i) hWTA with
            ⟨y₀, hy₀⟩ | ⟨⟨k, hk_r1⟩, hnofix_K, _⟩
          · exact Or.inl ⟨y₀, fun g hg => hy₀ ⟨g, hcomm_j.1 hg⟩ hg⟩
          · right
            refine ⟨⟨⟨k.1.1, k.2⟩, hk_r1⟩, fun M hM ξ => ?_⟩
            haveI : M.FiniteIndex := hM
            let eK : K_sub ≃* D j.castSucc := subgroupOfEquivLe hcomm_j.1
            let M' : Subgroup K_sub := M.comap eK.toMonoidHom
            obtain ⟨k', hk'M', hne'⟩ := hnofix_K M' inferInstance ξ
            exact ⟨eK k', hk'M', hne'⟩
    have h0 := hind r le_rfl
    dsimp only at h0
    have h0_eq : (⟨r - r, by omega⟩ : Fin (r + 1)) = 0 := Fin.ext (Nat.sub_self r)
    rw [h0_eq] at h0
    rcases h0 with hfix0 | ⟨hr1_0, hnofix_0⟩
    · exact Or.inl hfix0
    · exact Or.inr (hWTA.freeSubgroup_of_rankOne_nofix (S.factor i) (D 0)
        ((S.projFac i).comp (D 0).subtype) hr1_0 hnofix_0)
  by_cases hex_F2 : ContainsF2 (D 0)
  · exact htransfer (Or.inr hex_F2)
  · have hfix_D0 : ∀ r_idx : Fin S.k, r_idx ∉ I_B →
        ∃ xr : S.factor r_idx, ∀ g ∈ D 0, S.projFac r_idx g xr = xr := by
      intro r_idx hr_idx
      have hr_IR : r_idx ∈ I_R := Set.notMem_compl_iff.mp hr_idx
      exact (hIR_dichot r_idx hr_IR).resolve_right hex_F2
    have hAdm_IB : ∀ i ∈ I_B,
        ∀ C : Set (@VisualBoundary (S.factor i) (S.factor_metric i).toPseudoMetricSpace),
          @IsTitsComponent (S.factor i) (S.factor_metric i) (o_fac i) C →
          @HasTitsDiamGePi (S.factor i) (S.factor_metric i) (o_fac i) C →
          @IsAdmissibleTitsComponent (S.factor i) (S.factor_metric i) (o_fac i) C :=
      fun i hi => hAdm i (fun g hg => hi ⟨g, hg⟩)
    exact htransfer (prop_2_4_mixed_factor_master ρ hgeom L Y hY_closed hY_conv hY_inv hY_coc
      S o_fac I_B hAdm_IB (D 0) hfix_D0 hAB hTit hMCF)

/-- **Theorem 1.1(1)** (Unrestricted arbitrary-rank Tits alternative for sub-commensurated
subgroups, version 1). -/
theorem theorem_1_1_part1_proved
    {X Γ : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group Γ]
    (ρ : Γ →* (X ≃ᵢ X)) (hgeom : IsGeometricAction ρ)
    (L : Subgroup Γ) (hL_cc : IsConvexCocompact ρ L)
    (H : Subgroup Γ) (hchain : IsCommensuratedChain H L)
    (hBal : ∀ (Y : Type) [MetricSpace Y] [CompleteCAT0Space Y] [ProperSpace Y] (o : Y),
      Bal95VisibilityInput o)
    (hAB : AB98CapraceInput ρ)
    (hTit : TitsLinearInput)
    (hWTA : WTA26CoreInput)
    (hCLS : WTA26CLSRecognitionInput)
    (hMCF : MCF26ProductEngineInput) :
    IsVirtuallyAbelian H ∨ ContainsF2 H := by
  rcases hL_cc with ⟨Y, hY_ne, hY_closed, hY_conv, hY_inv, hY_coc⟩
  by_cases hY_bdd : Bornology.IsBounded Y
  · obtain ⟨y₀, hy₀⟩ := hY_ne
    obtain ⟨R, hR⟩ := hY_bdd.subset_closedBall y₀
    have hY_comp : IsCompact Y := (isCompact_closedBall y₀ R).of_isClosed_subset hY_closed hR
    have hH_le_L : H ≤ L := le_of_isCommensuratedChain hchain
    have hH_fin : (H : Set Γ).Finite := by
      refine (hgeom.1 Y hY_comp).subset ?_
      intro g hg
      exact ⟨ρ g y₀, ⟨y₀, hy₀, rfl⟩, hY_inv g (hH_le_L hg) y₀ hy₀⟩
    haveI : Finite H := hH_fin
    exact Or.inl (isVirtuallyAbelian_of_finite H)
  · obtain ⟨S⟩ := hWTA.product_splitting X Γ ρ L Y hgeom hY_ne hY_closed hY_conv
      hY_inv hY_coc hY_bdd
    let o_fac : ∀ i : Fin S.k, S.factor i := fun i => (S.factor_nonempty i).some
    have hAdm : ∀ i : Fin S.k,
        (∀ g : S.L₀, ¬ @IsRankOneIsometry (S.factor i) (S.factor_metric i) (S.projFac i g)) →
        ∀ C : Set (@VisualBoundary (S.factor i) (S.factor_metric i).toPseudoMetricSpace),
          @IsTitsComponent (S.factor i) (S.factor_metric i) (o_fac i) C →
          @HasTitsDiamGePi (S.factor i) (S.factor_metric i) (o_fac i) C →
          @IsAdmissibleTitsComponent (S.factor i) (S.factor_metric i) (o_fac i) C := by
      intro i hno_r1
      letI : MetricSpace (S.factor i) := S.factor_metric i
      haveI : CompleteCAT0Space (S.factor i) := S.factor_cat0 i
      haveI : ProperSpace (S.factor i) := S.factor_proper i
      refine hCLS.admissible_of_no_rankOne (S.factor i) S.L₀ (S.projFac i) (o_fac i)
        (S.factor_irred i) (S.factor_unbounded i) (S.proj_cocompact i) (S.proj_minimal i)
        (fun ξ => ?_) hno_r1
      obtain ⟨g, _, hg⟩ := S.proj_nofix_finIdx i (⊤ : Subgroup S.L₀) inferInstance ξ
      exact ⟨g, hg⟩
    exact theorem_1_1_part2_proved ρ hgeom L Y hY_ne hY_closed hY_conv hY_inv hY_coc hY_bdd
      S o_fac hAdm H hchain
      (fun i => @hBal (S.factor i) (S.factor_metric i) (S.factor_cat0 i) (S.factor_proper i)
        (o_fac i))
      hAB hTit hWTA hMCF

/-! ### Proofs of Corollary 2.5(1)–(3) -/

/-- **Corollary 2.5(1)** (Centralizers of finite sets are convex-cocompact, version 1). -/
theorem cor_2_5_centralizer_convexCocompact_proved
    {X Γ : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Nonempty X] [Group Γ]
    (ρ : Γ →* (X ≃ᵢ X)) (hgeom : IsGeometricAction ρ)
    (F : Finset Γ) :
    IsConvexCocompact ρ (centralizerFinset' F) := by
  let o : X := Classical.arbitrary X
  let R : ℝ := ∑ s ∈ F, dist o (ρ s o)
  let Y : Set X := { x : X | ∀ s ∈ F, dist x (ρ s x) ≤ R }
  have hoY : o ∈ Y := fun s hs =>
    Finset.single_le_sum (f := fun t => dist o (ρ t o)) (fun _ _ => dist_nonneg) hs
  have hY_closed : IsClosed Y := by
    have heq : Y = ⋂ s ∈ F, { x : X | dist x (ρ s x) ≤ R } := by ext x; simp [Y]
    rw [heq]
    exact isClosed_biInter fun s _ =>
      isClosed_le (continuous_id.dist (ρ s).continuous) continuous_const
  have hY_conv : IsGeodConvex Y := by
    intro x hx y hy t ht b hb s hs
    letI : Cslib.CompleteCAT0Space X := toCslibCAT0
    have hb_eq : b = Cslib.CAT0.geod x y t :=
      IsPointAt.unique ht hb (isPointAt_iff_cslib.mpr (Cslib.CAT0.isPointAt_geod x y ht.1 ht.2))
    have hsb_eq : ρ s b = Cslib.CAT0.geod (ρ s x) (ρ s y) t :=
      IsPointAt.unique ht (isPointAt_iso (ρ s) hb)
        (isPointAt_iff_cslib.mpr (Cslib.CAT0.isPointAt_geod (ρ s x) (ρ s y) ht.1 ht.2))
    rw [hsb_eq, hb_eq]
    have hconv := dist_geod_geod_convex x y (ρ s x) (ρ s y) ht.1 ht.2
    have hxs : dist x (ρ s x) ≤ R := hx s hs
    have hys : dist y (ρ s y) ≤ R := hy s hs
    nlinarith [ht.1, ht.2]
  have hY_inv : ∀ g ∈ centralizerFinset' F, ∀ y ∈ Y, ρ g y ∈ Y := by
    intro g hg y hy s hs
    have hcomm_gs : s * g = g * s := (hg s hs).symm
    have heq : ρ s (ρ g y) = ρ g (ρ s y) := by
      change (ρ s * ρ g) y = (ρ g * ρ s) y
      rw [← map_mul, ← map_mul, hcomm_gs]
    rw [heq, (ρ g).isometry.dist_eq]
    exact hy s hs
  obtain ⟨K₀, _, hK₀_comp, hK₀_cov⟩ := hgeom.2
  obtain ⟨D₀, hD₀⟩ := hK₀_comp.isBounded.subset_closedBall o
  let D : ℝ := max 0 D₀
  have hD_cov : ∀ x : X, ∃ γ : Γ, dist o (ρ γ x) ≤ D := by
    intro x
    obtain ⟨γ, hγ⟩ := hK₀_cov x trivial
    refine ⟨γ, ?_⟩
    have hd := Metric.mem_closedBall.mp (hD₀ hγ)
    rw [dist_comm]
    exact hd.trans (le_max_right 0 D₀)
  let B : Set Γ := { g : Γ | dist o (ρ g o) ≤ 2 * D + R }
  have hB_fin : B.Finite := by
    let rad : ℝ := max 0 (2 * D + R)
    have ho_mem : o ∈ Metric.closedBall o rad := by
      rw [Metric.mem_closedBall, dist_self]; exact le_max_left _ _
    refine (hgeom.1 (Metric.closedBall o rad) (isCompact_closedBall o rad)).subset ?_
    intro g hg
    have hgo_mem : ρ g o ∈ Metric.closedBall o rad := by
      rw [Metric.mem_closedBall, dist_comm]; exact hg.trans (le_max_right _ _)
    exact ⟨ρ g o, ⟨o, ho_mem, rfl⟩, hgo_mem⟩
  haveI : Finite B := hB_fin
  let Q := { φ : F → B // ∃ γ : Γ, ∀ s : F, γ * s.1 * γ⁻¹ = (φ s).1 }
  haveI : Fintype Q := Fintype.ofFinite Q
  let R_K : ℝ := (∑ q : Q, dist (ρ q.2.choose o) o) + D
  let K : Set X := Metric.closedBall o R_K ∩ Y
  refine ⟨Y, ⟨o, hoY⟩, hY_closed, hY_conv, hY_inv,
    ⟨K, Set.inter_subset_right, (isCompact_closedBall o R_K).inter_right hY_closed, fun y hy => ?_⟩⟩
  obtain ⟨γ, hγ⟩ := hD_cov y
  have hconj_B : ∀ s : F, γ * s.1 * γ⁻¹ ∈ B := by
    intro s
    change dist o (ρ (γ * s.1 * γ⁻¹) o) ≤ 2 * D + R
    have h1 : dist (ρ γ y) (ρ γ (ρ s.1 y)) = dist y (ρ s.1 y) := (ρ γ).isometry.dist_eq _ _
    have h2 : dist (ρ γ (ρ s.1 y)) (ρ (γ * s.1 * γ⁻¹) o) = dist (ρ γ y) o := by
      have heq : ρ (γ * s.1 * γ⁻¹) o = ρ γ (ρ s.1 ((ρ γ)⁻¹ o)) := by
        simp only [map_mul, map_inv, IsometryEquiv.mul_apply]
      rw [heq, (ρ γ).isometry.dist_eq, (ρ s.1).isometry.dist_eq]
      calc dist y ((ρ γ)⁻¹ o)
        _ = dist (ρ γ y) (ρ γ ((ρ γ)⁻¹ o)) := ((ρ γ).isometry.dist_eq _ _).symm
        _ = dist (ρ γ y) o := congrArg (dist _) ((ρ γ).apply_symm_apply o)
    have htri1 := dist_triangle o (ρ γ y) (ρ (γ * s.1 * γ⁻¹) o)
    have htri2 := dist_triangle (ρ γ y) (ρ γ (ρ s.1 y)) (ρ (γ * s.1 * γ⁻¹) o)
    have hys : dist y (ρ s.1 y) ≤ R := hy s.1 s.2
    have hγ' : dist (ρ γ y) o ≤ D := by rwa [dist_comm]
    linarith
  let q : Q := ⟨fun s => ⟨γ * s.1 * γ⁻¹, hconj_B s⟩, ⟨γ, fun _ => rfl⟩⟩
  let γ₀ : Γ := q.2.choose
  have hγ₀ : ∀ s : F, γ₀ * s.1 * γ₀⁻¹ = γ * s.1 * γ⁻¹ := q.2.choose_spec
  have hc_mem : γ₀⁻¹ * γ ∈ centralizerFinset' F := by
    intro s hs
    have hs_eq := hγ₀ ⟨s, hs⟩
    calc (γ₀⁻¹ * γ) * s = γ₀⁻¹ * (γ * s * γ⁻¹) * γ := by group
      _ = γ₀⁻¹ * (γ₀ * s * γ₀⁻¹) * γ := by rw [← hs_eq]
      _ = s * (γ₀⁻¹ * γ) := by group
  refine ⟨⟨γ₀⁻¹ * γ, hc_mem⟩, ?_, hY_inv (γ₀⁻¹ * γ) hc_mem y hy⟩
  rw [Metric.mem_closedBall]
  change dist (ρ (γ₀⁻¹ * γ) y) o ≤ R_K
  have hd_eq : dist (ρ (γ₀⁻¹ * γ) y) o = dist (ρ γ y) (ρ γ₀ o) := by
    rw [map_mul, map_inv, IsometryEquiv.mul_apply]
    calc dist ((ρ γ₀)⁻¹ (ρ γ y)) o
      _ = dist (ρ γ₀ ((ρ γ₀)⁻¹ (ρ γ y))) (ρ γ₀ o) := ((ρ γ₀).isometry.dist_eq _ _).symm
      _ = dist (ρ γ y) (ρ γ₀ o) := congrArg (fun z => dist z (ρ γ₀ o)) ((ρ γ₀).apply_symm_apply (ρ γ y))
  rw [hd_eq]
  have htri := dist_triangle (ρ γ y) o (ρ γ₀ o)
  rw [dist_comm (ρ γ y) o, dist_comm o (ρ γ₀ o)] at htri
  have hsum_le : dist (ρ γ₀ o) o ≤ ∑ q' : Q, dist (ρ q'.2.choose o) o :=
    Finset.single_le_sum (f := fun q' : Q => dist (ρ q'.2.choose o) o)
      (fun _ _ => dist_nonneg) (Finset.mem_univ q)
  dsimp only [R_K]
  linarith

/-- **Corollary 2.5(2)–(3)** (Normalizers, commensurators, commensurability, overgroups, and
amenable sub-commensurated subgroups). -/
theorem cor_2_5_part2_and_3_proved
    {X Γ : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Nonempty X] [Group Γ]
    (ρ : Γ →* (X ≃ᵢ X)) (hgeom : IsGeometricAction ρ)
    (hBal : ∀ (Y : Type) [MetricSpace Y] [CompleteCAT0Space Y] [ProperSpace Y] (o : Y),
      Bal95VisibilityInput o)
    (hAB : AB98CapraceInput ρ)
    (hTit : TitsLinearInput)
    (hWTA : WTA26CoreInput)
    (hCLS : WTA26CLSRecognitionInput)
    (hMCF : MCF26ProductEngineInput) :
    (∀ (H L : Subgroup Γ), IsConvexCocompact ρ L → IsCommensurated H L →
      IsVirtuallyAbelian H ∨ ContainsF2 H) ∧
    (∀ (H H' L : Subgroup Γ), IsConvexCocompact ρ L → IsCommensuratedChain H' L →
      ((H ⊓ H').subgroupOf H).FiniteIndex ∧ ((H ⊓ H').subgroupOf H').FiniteIndex →
      IsVirtuallyAbelian H ∨ ContainsF2 H) ∧
    (∀ (H N L : Subgroup Γ), IsConvexCocompact ρ L → IsCommensuratedChain N L →
      N ≤ H → ¬ IsVirtuallyAbelian N → ContainsF2 H) ∧
    (∀ (H L : Subgroup Γ), IsConvexCocompact ρ L → IsCommensuratedChain H L →
      IsAmenable H → IsVirtuallyAbelian H) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H L hL_cc hHL
    have hchain : IsCommensuratedChain H L :=
      ⟨1, fun i : Fin 2 => if i.1 = 0 then H else L, rfl, if_neg one_ne_zero, fun i => by
        have hi0 : i.1 = 0 := Nat.lt_one_iff.mp i.2
        have hc : (i.castSucc).1 = 0 := hi0
        have hs : (i.succ).1 = 1 := by change i.1 + 1 = 1; rw [hi0]
        dsimp only
        rw [if_pos hc, if_neg (by rw [hs]; exact one_ne_zero)]
        exact hHL⟩
    exact theorem_1_1_part1_proved ρ hgeom L hL_cc H hchain hBal hAB hTit hWTA hCLS hMCF
  · intro H H' L hL_cc hchain ⟨hfi_H, hfi_H'⟩
    let eH : (H ⊓ H').subgroupOf H ≃* (H ⊓ H' : Subgroup Γ) := subgroupOfEquivLe inf_le_left
    let eH' : (H ⊓ H').subgroupOf H' ≃* (H ⊓ H' : Subgroup Γ) := subgroupOfEquivLe inf_le_right
    rcases theorem_1_1_part1_proved ρ hgeom L hL_cc H' hchain hBal hAB hTit hWTA hCLS hMCF with
      hVA' | hF2'
    · have hVA_sub' := isVirtuallyAbelian_subgroup ((H ⊓ H').subgroupOf H') hVA'
      have hVA_sub := isVirtuallyAbelian_congr (eH'.trans eH.symm) hVA_sub'
      exact Or.inl (isVirtuallyAbelian_of_finiteIndex hfi_H hVA_sub)
    · have hF2_sub' := containsF2_of_finiteIndex hfi_H' hF2'
      have hF2_sub := containsF2_of_injective (eH'.trans eH.symm).toMonoidHom
        (eH'.trans eH.symm).injective hF2_sub'
      exact Or.inr (containsF2_of_injective ((H ⊓ H').subgroupOf H).subtype
        ((H ⊓ H').subgroupOf H).subtype_injective hF2_sub)
  · intro H N L hL_cc hchain hNH hnoVA
    rcases theorem_1_1_part1_proved ρ hgeom L hL_cc N hchain hBal hAB hTit hWTA hCLS hMCF with
      hVA | hF2
    · exact (hnoVA hVA).elim
    · exact containsF2_of_injective (Subgroup.inclusion hNH) (Subgroup.inclusion_injective hNH) hF2
  · intro H _ _ _ hAmen
    exact hAB.virtuallyAbelian_of_amenable ‹Nonempty X› hgeom H hAmen

end CatZeroRigidity
