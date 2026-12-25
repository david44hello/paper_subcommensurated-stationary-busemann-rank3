-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CatZeroRigidity.Defs.Rank3
public import CatZeroRigidity.Proofs.Dynamics
public import CatZeroRigidity.Proofs.RandomWalk
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UrysohnsLemma

/-!
# Proof of Theorem 1.3(3)(a) (Prop 4.1) and Theorem 1.3(3)(d) / Proposition 4.5(1)–(3)

Proves from Lean's three standard axioms only:
- `theorem_1_3_part3a_proved` (Proposition 4.1): Full support duality via asymptotic independence
  of the right random walk `(Z_n o, Z_n⁻¹ o)` (using `Proofs/RandomWalk.lean`) + Urysohn bump
  functions on compact `X̄`, and exclusion of rank-one joining lines in `V`.
- `finite_inter_sphericalCircle`: two distinct spherical circles `C_{a₁, r₁}, C_{a₂, r₂} ⊂ S²`
  (`r₁, r₂ ∈ (0, π)`) intersect in a finite set (at most 2 points).
- `theorem_1_3_part3d_and_prop_4_5_proved` (Proposition 4.5(1)–(3)): Fixed-source finite saturated
  broken-development circle envelope `E_{θ_M}(x)` (deriving last internal vertices from
  `vertex_decomposition`!), full-`ν`-measure support envelope, finite-witness criterion, AND finite
  angular distance spectrum `{∠_T(x, z) | x, z ∈ S'}` — without assuming `τ` is visually continuous
  or visual-Borel!
-/

@[expose] public section

namespace CatZeroRigidity

open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators Classical

/-! ### 1. Helpers and proof for Theorem 1.3(3)(a) / Proposition 4.1 -/

private theorem foldl_eq_of_mem {α : Type*} (L : List ℕ) (f₁ f₂ : α → ℕ → α) (init : α)
    (h : ∀ i ∈ L, ∀ acc, f₁ acc i = f₂ acc i) :
    L.foldl f₁ init = L.foldl f₂ init := by
  induction L generalizing init with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.foldl_cons]
    rw [h a (by simp), ih _ (fun i hi => h i (by simp [hi]))]

private def finStep {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    (rwData : STA26RandomWalkData ρ o μ) (M : ℕ) (ω : rwData.Ω) : Fin M → μ.support :=
  fun j => ⟨rwData.step j.1 ω, rwData.step_mem j.1 ω⟩

private theorem measurableSet_preimage_finStep
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    (rwData : STA26RandomWalkData ρ o μ) (M : ℕ) (S : Set (Fin M → μ.support)) :
    @MeasurableSet rwData.Ω rwData.instMeasΩ (finStep rwData M ⁻¹' S) := by
  letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
  have h_eq : finStep rwData M ⁻¹' S =
      ⋃ (a : Fin M → μ.support),
        if a ∈ S then ⋂ j : Fin M, { ω : rwData.Ω | rwData.step j.1 ω = (a j).1 } else ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro hω
      refine ⟨finStep rwData M ω, ?_⟩
      rw [if_pos hω]
      exact Set.mem_iInter.mpr fun _ => rfl
    · rintro ⟨a, ha⟩
      by_cases haS : a ∈ S
      · rw [if_pos haS] at ha
        have hall := Set.mem_iInter.mp ha
        have heq : finStep rwData M ω = a := funext fun j => Subtype.ext (hall j)
        rwa [heq]
      · rw [if_neg haS] at ha
        exact ha.elim
  rw [h_eq]
  refine MeasurableSet.iUnion fun a => ?_
  by_cases haS : a ∈ S
  · rw [if_pos haS]
    exact MeasurableSet.iInter fun j => rwData.step_measurable j.1 (a j).1
  · rw [if_neg haS]
    exact MeasurableSet.empty

private theorem measurable_of_factors_finStep
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    (rwData : STA26RandomWalkData ρ o μ) {β : Type*} [MeasurableSpace β]
    (M : ℕ) (F : (Fin M → μ.support) → β) {g : rwData.Ω → β}
    (hg : ∀ ω, g ω = F (finStep rwData M ω)) :
    @Measurable rwData.Ω β rwData.instMeasΩ _ g := by
  letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
  intro s _
  have hpre : g ⁻¹' s = finStep rwData M ⁻¹' (F ⁻¹' s) := by
    ext ω; simp [hg ω]
  rw [hpre]
  exact measurableSet_preimage_finStep rwData M (F ⁻¹' s)

private def rightWalkFromFinStep {H : Type} [Group H] {μ : SymmetricFinSuppGenProb H}
    {M : ℕ} (k : ℕ) (v : Fin M → μ.support) : H :=
  (List.range k).foldl (fun acc i => acc * (if h : i < M then (v ⟨i, h⟩).1 else 1)) 1

private theorem rightWalk_eq_fromFinStep
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    (rwData : STA26RandomWalkData ρ o μ) {M k : ℕ} (hk : k ≤ M) (ω : rwData.Ω) :
    rightWalk rwData k ω = rightWalkFromFinStep k (finStep rwData M ω) := by
  unfold rightWalk rightWalkFromFinStep
  refine foldl_eq_of_mem (List.range k) _ _ 1 fun i hi acc => ?_
  have hiM : i < M := Nat.lt_of_lt_of_le (List.mem_range.mp hi) hk
  simp [finStep, dif_pos hiM]

private def revWalkFromFinStep {H : Type} [Group H] {μ : SymmetricFinSuppGenProb H}
    {M : ℕ} (n k : ℕ) (v : Fin M → μ.support) : H :=
  (List.range k).foldl
    (fun acc i => acc * (if h : n - 1 - i < M then (v ⟨n - 1 - i, h⟩).1 else 1)⁻¹) 1

private theorem revWalk_eq_fromFinStep
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    (rwData : STA26RandomWalkData ρ o μ) {M n k : ℕ} (hn : n < M) (ω : rwData.Ω) :
    revWalk rwData n k ω = revWalkFromFinStep n k (finStep rwData M ω) := by
  unfold revWalk revWalkFromFinStep
  refine foldl_eq_of_mem (List.range k) _ _ 1 fun i _ acc => ?_
  have hiM : n - 1 - i < M := by omega
  simp [finStep, dif_pos hiM]

private theorem integrable_of_factors_finStep
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    (rwData : STA26RandomWalkData ρ o μ) (M : ℕ) (F : (Fin M → μ.support) → ℝ)
    {g : rwData.Ω → ℝ} (hg : ∀ ω, g ω = F (finStep rwData M ω))
    (C : ℝ) (hC : ∀ ω, |g ω| ≤ C) :
    letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
    Integrable g rwData.P := by
  letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
  haveI : IsProbabilityMeasure rwData.P := rwData.hP_prob
  refine Integrable.of_bound (measurable_of_factors_finStep rwData M F hg).aestronglyMeasurable C ?_
  exact Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω

private theorem walk_tendsto_integral_single
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    (rwData : STA26RandomWalkData ρ o μ)
    (η_inf : rwData.Ω → VisualBoundary X)
    (hη_meas : @Measurable rwData.Ω (VisualBoundary X) rwData.instMeasΩ
      (@borel _ (visualBoundaryTopology o)) η_inf)
    (hη_conv :
      letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
      letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
      ∀ᵐ ω ∂rwData.P, Tendsto
        (fun n => (Sum.inl (ρ (rightWalk rwData n ω) o) : VisualCompactification X))
        atTop (𝓝 (Sum.inr (η_inf ω))))
    (hη_law : ∀ B : Set (VisualBoundary X),
      @MeasurableSet _ (@borel _ (visualBoundaryTopology o)) B →
      rwData.P (η_inf ⁻¹' B) = rwData.nu B)
    (f : VisualCompactification X → ℝ)
    (hf_cont : @Continuous _ _ (visualCompactTopology o) _ f)
    (hf_bdd : ∀ z, |f z| ≤ 1) :
    letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
    letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
    Tendsto (fun n : ℕ => ∫ ω, f (Sum.inl (ρ (rightWalk rwData n ω) o)) ∂rwData.P)
      atTop (𝓝 (∫ w, f (Sum.inr w) ∂rwData.nu)) := by
  letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
  haveI : IsProbabilityMeasure rwData.P := rwData.hP_prob
  rw [← walk_integral_eta_inf rwData η_inf hη_meas hη_law f hf_cont]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (measurable_of_factors_finStep rwData n
      (fun v => f (Sum.inl (ρ (rightWalkFromFinStep n v) o)))
      (fun ω => by rw [rightWalk_eq_fromFinStep rwData le_rfl])).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun n => Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hf_bdd _)
    (hη_conv.mono fun ω hω => (hf_cont.tendsto _).comp hω)

private theorem walk_tendsto_integral_diff_fixed
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    (rwData : STA26RandomWalkData ρ o μ)
    (η_inf : rwData.Ω → VisualBoundary X)
    (hη_conv :
      letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
      letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
      ∀ᵐ ω ∂rwData.P, Tendsto
        (fun n => (Sum.inl (ρ (rightWalk rwData n ω) o) : VisualCompactification X))
        atTop (𝓝 (Sum.inr (η_inf ω))))
    (f : VisualCompactification X → ℝ)
    (hf_cont : @Continuous _ _ (visualCompactTopology o) _ f)
    (hf_bdd : ∀ z, |f z| ≤ 1) (N : ℕ) :
    letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
    Tendsto
      (fun n : ℕ => ∫ ω, |f (Sum.inl (ρ (rightWalk rwData n ω) o)) -
        f (Sum.inl (ρ (rightWalk rwData N ω) o))| ∂rwData.P)
      atTop
      (𝓝 (∫ ω, |f (Sum.inr (η_inf ω)) -
        f (Sum.inl (ρ (rightWalk rwData N ω) o))| ∂rwData.P)) := by
  letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
  letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
  haveI : IsProbabilityMeasure rwData.P := rwData.hP_prob
  refine tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
    (fun n => (measurable_of_factors_finStep rwData (max n N)
      (fun v => |f (Sum.inl (ρ (rightWalkFromFinStep n v) o)) -
        f (Sum.inl (ρ (rightWalkFromFinStep N v) o))|)
      (fun ω => by
        rw [rightWalk_eq_fromFinStep rwData (le_max_left n N),
          rightWalk_eq_fromFinStep rwData (le_max_right n N)])).aestronglyMeasurable)
    (integrable_const (2 : ℝ))
    (fun n => Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_abs]
      have h1 := abs_le.mp (hf_bdd (Sum.inl (ρ (rightWalk rwData n ω) o)))
      have h2 := abs_le.mp (hf_bdd (Sum.inl (ρ (rightWalk rwData N ω) o)))
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    (hη_conv.mono fun ω hω => (((hf_cont.tendsto _).comp hω).sub tendsto_const_nhds).abs)

private theorem walk_tendsto_integral_tail_zero
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    (rwData : STA26RandomWalkData ρ o μ)
    (η_inf : rwData.Ω → VisualBoundary X)
    (hη_meas : @Measurable rwData.Ω (VisualBoundary X) rwData.instMeasΩ
      (@borel _ (visualBoundaryTopology o)) η_inf)
    (hη_conv :
      letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
      letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
      ∀ᵐ ω ∂rwData.P, Tendsto
        (fun n => (Sum.inl (ρ (rightWalk rwData n ω) o) : VisualCompactification X))
        atTop (𝓝 (Sum.inr (η_inf ω))))
    (f : VisualCompactification X → ℝ)
    (hf_cont : @Continuous _ _ (visualCompactTopology o) _ f)
    (hf_bdd : ∀ z, |f z| ≤ 1) :
    letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
    Tendsto
      (fun N : ℕ => ∫ ω, |f (Sum.inr (η_inf ω)) -
        f (Sum.inl (ρ (rightWalk rwData N ω) o))| ∂rwData.P)
      atTop (𝓝 0) := by
  letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : BorelSpace (VisualBoundary X) := ⟨rfl⟩
  letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
  haveI : IsProbabilityMeasure rwData.P := rwData.hP_prob
  have hmeas_eta : Measurable (fun ω => f (Sum.inr (η_inf ω))) :=
    (hf_cont.comp (isClosedEmbedding_inr_visual o).continuous).measurable.comp hη_meas
  have hzero : (0 : ℝ) = ∫ _ : rwData.Ω, (0 : ℝ) ∂rwData.P := (integral_zero rwData.Ω ℝ).symm
  rw [hzero]
  refine tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
    (fun N => continuous_abs.comp_aestronglyMeasurable
      (hmeas_eta.aestronglyMeasurable.sub
        (measurable_of_factors_finStep rwData N
          (fun v => f (Sum.inl (ρ (rightWalkFromFinStep N v) o)))
          (fun ω => by rw [rightWalk_eq_fromFinStep rwData le_rfl])).aestronglyMeasurable))
    (integrable_const (2 : ℝ))
    (fun N => Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_abs]
      have h1 := abs_le.mp (hf_bdd (Sum.inr (η_inf ω)))
      have h2 := abs_le.mp (hf_bdd (Sum.inl (ρ (rightWalk rwData N ω) o)))
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    (hη_conv.mono fun ω hω => by
      have hlim : Tendsto
          (fun N => |f (Sum.inr (η_inf ω)) - f (Sum.inl (ρ (rightWalk rwData N ω) o))|)
          atTop (𝓝 |f (Sum.inr (η_inf ω)) - f (Sum.inr (η_inf ω))|) :=
        (tendsto_const_nhds.sub ((hf_cont.tendsto _).comp hω)).abs
      rwa [sub_self, abs_zero] at hlim)

private theorem walk_tendsto_joint_prod
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    (rwData : STA26RandomWalkData ρ o μ)
    (φ ψ : VisualCompactification X → ℝ)
    (hφ_cont : @Continuous _ _ (visualCompactTopology o) _ φ)
    (hψ_cont : @Continuous _ _ (visualCompactTopology o) _ ψ)
    (hφ_bdd : ∀ z, |φ z| ≤ 1) (hψ_bdd : ∀ z, |ψ z| ≤ 1) :
    letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
    letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
    Tendsto
      (fun n : ℕ => ∫ ω, φ (Sum.inl (ρ (rightWalk rwData n ω) o)) *
        ψ (Sum.inl (ρ (rightWalk rwData n ω)⁻¹ o)) ∂rwData.P)
      atTop
      (𝓝 ((∫ w, φ (Sum.inr w) ∂rwData.nu) * (∫ w, ψ (Sum.inr w) ∂rwData.nu))) := by
  letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
  haveI : IsProbabilityMeasure rwData.P := rwData.hP_prob
  obtain ⟨η_inf, hη_meas, hη_conv, _, hη_law⟩ := rwData.walk_tendsto_ae
  have hC_conv : Tendsto
      (fun N : ℕ => (∫ ω, φ (Sum.inl (ρ (rightWalk rwData N ω) o)) ∂rwData.P) *
        (∫ ω, ψ (Sum.inl (ρ (rightWalk rwData N ω) o)) ∂rwData.P))
      atTop
      (𝓝 ((∫ w, φ (Sum.inr w) ∂rwData.nu) * (∫ w, ψ (Sum.inr w) ∂rwData.nu))) :=
    (walk_tendsto_integral_single rwData η_inf hη_meas hη_conv hη_law φ hφ_cont hφ_bdd).mul
      (walk_tendsto_integral_single rwData η_inf hη_meas hη_conv hη_law ψ hψ_cont hψ_bdd)
  have htail_φ := walk_tendsto_integral_tail_zero rwData η_inf hη_meas hη_conv φ hφ_cont hφ_bdd
  have htail_ψ := walk_tendsto_integral_tail_zero rwData η_inf hη_meas hη_conv ψ hψ_cont hψ_bdd
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hC_conv (ε / 3) (by linarith)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htail_φ (ε / 6) (by linarith)
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp htail_ψ (ε / 6) (by linarith)
  let N : ℕ := max N₁ (max N₂ N₃)
  have hCN : |((∫ ω, φ (Sum.inl (ρ (rightWalk rwData N ω) o)) ∂rwData.P) *
      (∫ ω, ψ (Sum.inl (ρ (rightWalk rwData N ω) o)) ∂rwData.P)) -
      ((∫ w, φ (Sum.inr w) ∂rwData.nu) * (∫ w, ψ (Sum.inr w) ∂rwData.nu))| < ε / 3 := by
    simpa only [Real.dist_eq] using hN₁ N (le_max_left _ _)
  have hN_φ : ∫ ω, |φ (Sum.inr (η_inf ω)) -
      φ (Sum.inl (ρ (rightWalk rwData N ω) o))| ∂rwData.P < ε / 6 := by
    have h := hN₂ N ((le_max_left N₂ N₃).trans (le_max_right N₁ _))
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have hN_ψ : ∫ ω, |ψ (Sum.inr (η_inf ω)) -
      ψ (Sum.inl (ρ (rightWalk rwData N ω) o))| ∂rwData.P < ε / 6 := by
    have h := hN₃ N ((le_max_right N₂ N₃).trans (le_max_right N₁ _))
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have hdiff_φ := walk_tendsto_integral_diff_fixed rwData η_inf hη_conv φ hφ_cont hφ_bdd N
  have hdiff_ψ := walk_tendsto_integral_diff_fixed rwData η_inf hη_conv ψ hψ_cont hψ_bdd N
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hdiff_φ (ε / 6) (by linarith)
  obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hdiff_ψ (ε / 6) (by linarith)
  refine ⟨max (2 * N + 1) (max M₁ M₂), fun n hn => ?_⟩
  have h2Nn : 2 * N < n := Nat.lt_of_succ_le ((le_max_left _ _).trans hn)
  have hNn : N ≤ n := by omega
  have hnM₁ : M₁ ≤ n := (le_max_left M₁ M₂).trans ((le_max_right _ _).trans hn)
  have hnM₂ : M₂ ≤ n := (le_max_right M₁ M₂).trans ((le_max_right _ _).trans hn)
  have hn_φ : ∫ ω, |φ (Sum.inl (ρ (rightWalk rwData n ω) o)) -
      φ (Sum.inl (ρ (rightWalk rwData N ω) o))| ∂rwData.P < ε / 3 := by
    have h := hM₁ n hnM₁
    rw [Real.dist_eq] at h
    have habs := (abs_le.mp h.le).2
    linarith
  have hn_ψ : ∫ ω, |ψ (Sum.inl (ρ (rightWalk rwData n ω) o)) -
      ψ (Sum.inl (ρ (rightWalk rwData N ω) o))| ∂rwData.P < ε / 3 := by
    have h := hM₂ n hnM₂
    rw [Real.dist_eq] at h
    have habs := (abs_le.mp h.le).2
    linarith
  have hnn1 : n < n + 1 := Nat.lt_succ_self n
  have hNn1 : N ≤ n + 1 := hNn.trans (Nat.le_succ n)
  have hint₁ : Integrable
      (fun ω => φ (Sum.inl (ρ (rightWalk rwData n ω) o)) *
        ψ (Sum.inl (ρ (rightWalk rwData n ω)⁻¹ o))) rwData.P :=
    integrable_of_factors_finStep rwData n
      (fun v => φ (Sum.inl (ρ (rightWalkFromFinStep n v) o)) *
        ψ (Sum.inl (ρ (rightWalkFromFinStep n v)⁻¹ o)))
      (fun ω => by rw [rightWalk_eq_fromFinStep rwData (le_refl n)])
      1 (fun ω => by
        rw [abs_mul]
        nlinarith [abs_nonneg (φ (Sum.inl (ρ (rightWalk rwData n ω) o))),
          abs_nonneg (ψ (Sum.inl (ρ (rightWalk rwData n ω)⁻¹ o))),
          hφ_bdd (Sum.inl (ρ (rightWalk rwData n ω) o)),
          hψ_bdd (Sum.inl (ρ (rightWalk rwData n ω)⁻¹ o))])
  have hint₂ : Integrable
      (fun ω => φ (Sum.inl (ρ (rightWalk rwData N ω) o)) *
        ψ (Sum.inl (ρ (revWalk rwData n N ω) o))) rwData.P :=
    integrable_of_factors_finStep rwData (n + 1)
      (fun v => φ (Sum.inl (ρ (rightWalkFromFinStep N v) o)) *
        ψ (Sum.inl (ρ (revWalkFromFinStep n N v) o)))
      (fun ω => by
        rw [rightWalk_eq_fromFinStep rwData hNn1,
          revWalk_eq_fromFinStep rwData hnn1])
      1 (fun ω => by
        rw [abs_mul]
        nlinarith [abs_nonneg (φ (Sum.inl (ρ (rightWalk rwData N ω) o))),
          abs_nonneg (ψ (Sum.inl (ρ (revWalk rwData n N ω) o))),
          hφ_bdd (Sum.inl (ρ (rightWalk rwData N ω) o)),
          hψ_bdd (Sum.inl (ρ (revWalk rwData n N ω) o))])
  have hint_dφ : Integrable
      (fun ω => |φ (Sum.inl (ρ (rightWalk rwData n ω) o)) -
        φ (Sum.inl (ρ (rightWalk rwData N ω) o))|) rwData.P :=
    integrable_of_factors_finStep rwData n
      (fun v => |φ (Sum.inl (ρ (rightWalkFromFinStep n v) o)) -
        φ (Sum.inl (ρ (rightWalkFromFinStep N v) o))|)
      (fun ω => by
        rw [rightWalk_eq_fromFinStep rwData (le_refl n),
          rightWalk_eq_fromFinStep rwData hNn])
      2 (fun ω => by
        rw [abs_abs]
        have h1 := abs_le.mp (hφ_bdd (Sum.inl (ρ (rightWalk rwData n ω) o)))
        have h2 := abs_le.mp (hφ_bdd (Sum.inl (ρ (rightWalk rwData N ω) o)))
        exact abs_le.mpr ⟨by linarith, by linarith⟩)
  have hint_dψ : Integrable
      (fun ω => |ψ (Sum.inl (ρ (rightWalk rwData n ω)⁻¹ o)) -
        ψ (Sum.inl (ρ (revWalk rwData n N ω) o))|) rwData.P :=
    integrable_of_factors_finStep rwData (n + 1)
      (fun v => |ψ (Sum.inl (ρ (rightWalkFromFinStep n v)⁻¹ o)) -
        ψ (Sum.inl (ρ (revWalkFromFinStep n N v) o))|)
      (fun ω => by
        rw [rightWalk_eq_fromFinStep rwData (Nat.le_succ n),
          revWalk_eq_fromFinStep rwData hnn1])
      2 (fun ω => by
        rw [abs_abs]
        have h1 := abs_le.mp (hψ_bdd (Sum.inl (ρ (rightWalk rwData n ω)⁻¹ o)))
        have h2 := abs_le.mp (hψ_bdd (Sum.inl (ρ (revWalk rwData n N ω) o)))
        exact abs_le.mpr ⟨by linarith, by linarith⟩)
  have hdiff_bound :
      |(∫ ω, φ (Sum.inl (ρ (rightWalk rwData n ω) o)) *
          ψ (Sum.inl (ρ (rightWalk rwData n ω)⁻¹ o)) ∂rwData.P) -
        (∫ ω, φ (Sum.inl (ρ (rightWalk rwData N ω) o)) *
          ψ (Sum.inl (ρ (revWalk rwData n N ω) o)) ∂rwData.P)| ≤
      (∫ ω, |φ (Sum.inl (ρ (rightWalk rwData n ω) o)) -
          φ (Sum.inl (ρ (rightWalk rwData N ω) o))| ∂rwData.P) +
      (∫ ω, |ψ (Sum.inl (ρ (rightWalk rwData n ω) o)) -
          ψ (Sum.inl (ρ (rightWalk rwData N ω) o))| ∂rwData.P) := by
    rw [← integral_sub hint₁ hint₂, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← walk_step_rev_symm rwData N n hNn ψ, ← integral_add hint_dφ hint_dψ]
    refine integral_mono (hint₁.sub hint₂).norm (hint_dφ.add hint_dψ) fun ω => ?_
    dsimp only [Pi.sub_apply, Pi.add_apply]
    rw [Real.norm_eq_abs]
    set a := φ (Sum.inl (ρ (rightWalk rwData n ω) o))
    set b := φ (Sum.inl (ρ (rightWalk rwData N ω) o))
    set c := ψ (Sum.inl (ρ (rightWalk rwData n ω)⁻¹ o))
    set d := ψ (Sum.inl (ρ (revWalk rwData n N ω) o))
    have hsplit : a * c - b * d = (a - b) * c + b * (c - d) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg (a - b), abs_nonneg (c - d),
      hψ_bdd (Sum.inl (ρ (rightWalk rwData n ω)⁻¹ o)),
      hφ_bdd (Sum.inl (ρ (rightWalk rwData N ω) o))]
  rw [walk_step_indep_block rwData N n h2Nn φ ψ] at hdiff_bound
  rw [Real.dist_eq]
  set An := ∫ ω, φ (Sum.inl (ρ (rightWalk rwData n ω) o)) *
    ψ (Sum.inl (ρ (rightWalk rwData n ω)⁻¹ o)) ∂rwData.P
  set CN := (∫ ω, φ (Sum.inl (ρ (rightWalk rwData N ω) o)) ∂rwData.P) *
    (∫ ω, ψ (Sum.inl (ρ (rightWalk rwData N ω) o)) ∂rwData.P)
  set L := (∫ w, φ (Sum.inr w) ∂rwData.nu) * (∫ w, ψ (Sum.inr w) ∂rwData.nu)
  have htri : |An - L| ≤ |An - CN| + |CN - L| := by
    have : An - L = (An - CN) + (CN - L) := by ring
    rw [this]
    exact abs_add_le _ _
  linarith

private theorem integral_pos_of_topSupport {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X)
    (nu : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)))
    (hprob : @IsProbabilityMeasure _ (@borel _ (visualBoundaryTopology o)) nu)
    {ξ : VisualBoundary X} (hξ : ξ ∈ topSupport o nu)
    (φ : VisualCompactification X → ℝ)
    (hφ_cont : @Continuous _ _ (visualCompactTopology o) _ φ)
    (hφ_nonneg : ∀ z, 0 ≤ φ z) (hφ_le_one : ∀ z, φ z ≤ 1)
    (hφ_ξ : φ (Sum.inr ξ) = 1) :
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
    letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
    0 < ∫ w, φ (Sum.inr w) ∂nu := by
  letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : BorelSpace (VisualBoundary X) := ⟨rfl⟩
  haveI : IsProbabilityMeasure nu := hprob
  have hg_cont : Continuous (fun w : VisualBoundary X => φ (Sum.inr w)) :=
    hφ_cont.comp (isClosedEmbedding_inr_visual o).continuous
  have hg_int : Integrable (fun w : VisualBoundary X => φ (Sum.inr w)) nu :=
    Integrable.of_bound hg_cont.measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg _)]
        exact hφ_le_one _)
  let W : Set (VisualBoundary X) := { w : VisualBoundary X | (1 / 2 : ℝ) < φ (Sum.inr w) }
  have hW_open : IsOpen W := isOpen_Ioi.preimage hg_cont
  have hξW : ξ ∈ W := by
    change (1 / 2 : ℝ) < φ (Sum.inr ξ)
    rw [hφ_ξ]; norm_num
  have hW_pos : 0 < nu W := hξ W hW_open hξW
  have hW_real_pos : 0 < nu.real W := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hW_pos.ne' (measure_ne_top nu W)
  have hmono : ∫ w, W.indicator (fun _ => (1 / 2 : ℝ)) w ∂nu ≤
      ∫ w, φ (Sum.inr w) ∂nu := by
    refine integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun w => by
        change (0 : ℝ) ≤ W.indicator (fun _ => (1 / 2 : ℝ)) w
        by_cases hw : w ∈ W
        · simp only [Set.indicator, if_pos hw]; norm_num
        · simp only [Set.indicator, if_neg hw]; exact le_rfl)
      hg_int
      (Filter.Eventually.of_forall fun w => by
        by_cases hw : w ∈ W
        · simp only [Set.indicator, if_pos hw]; exact le_of_lt hw
        · simp only [Set.indicator, if_neg hw]; exact hφ_nonneg _)
  rw [integral_indicator_const (1 / 2 : ℝ) hW_open.measurableSet, smul_eq_mul] at hmono
  linarith

private theorem walk_tendsto_escape_zero
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    (rwData : STA26RandomWalkData ρ o μ) (m : ℕ) :
    letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
    Tendsto
      (fun n : ℕ => ∫ ω,
        (if (m : ℝ) < dist o (ρ (rightWalk rwData n ω) o) then (0 : ℝ) else 1) ∂rwData.P)
      atTop (𝓝 0) := by
  letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
  haveI : IsProbabilityMeasure rwData.P := rwData.hP_prob
  obtain ⟨_, _, _, hη_drift, _⟩ := rwData.walk_tendsto_ae
  suffices h : Tendsto
      (fun n : ℕ => ∫ ω,
        (if (m : ℝ) < dist o (ρ (rightWalk rwData n ω) o) then (0 : ℝ) else 1) ∂rwData.P)
      atTop (𝓝 (∫ _ : rwData.Ω, (0 : ℝ) ∂rwData.P)) by
    rwa [integral_zero rwData.Ω ℝ] at h
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (measurable_of_factors_finStep rwData n
      (fun v => if (m : ℝ) < dist o (ρ (rightWalkFromFinStep n v) o) then (0 : ℝ) else 1)
      (fun ω => by rw [rightWalk_eq_fromFinStep rwData le_rfl])).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun n => Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      split_ifs <;> norm_num)
    (hη_drift.mono fun ω hω => ?_)
  let d : ℝ := rwData.drift / 2
  have hd_pos : 0 < d := by dsimp [d]; linarith [rwData.drift_pos]
  have hev₁ : ∀ᶠ n : ℕ in atTop, d < dist o (ρ (rightWalk rwData n ω) o) / (n : ℝ) :=
    hω.eventually (Ioi_mem_nhds (by dsimp [d]; linarith [rwData.drift_pos]))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev₁
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((m : ℝ) * d⁻¹)
  have hd_inv : ((m : ℝ) * d⁻¹) * d = (m : ℝ) := by
    rw [mul_assoc, inv_mul_cancel₀ hd_pos.ne', mul_one]
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨max N₁ (max N₂ 1), fun n hn => ?_⟩)
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_left N₂ 1).trans ((le_max_right N₁ _).trans hn)
  have hn_pos_nat : 1 ≤ n := (le_max_right N₂ 1).trans ((le_max_right N₁ _).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn₂_real : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn₂
  have h1 : d < dist o (ρ (rightWalk rwData n ω) o) / (n : ℝ) := hN₁ n hn₁
  have hdiv : (dist o (ρ (rightWalk rwData n ω) o) / (n : ℝ)) * (n : ℝ) =
      dist o (ρ (rightWalk rwData n ω) o) := div_mul_cancel₀ _ hn_pos.ne'
  have hgt : (m : ℝ) < dist o (ρ (rightWalk rwData n ω) o) := by nlinarith
  dsimp only []
  rw [if_pos hgt]

private theorem isoActBoundary_mul {Y : Type*} [PseudoMetricSpace Y] (g₁ g₂ : Y ≃ᵢ Y)
    (w : VisualBoundary Y) :
    isoActBoundary (g₁ * g₂) w = isoActBoundary g₁ (isoActBoundary g₂ w) :=
  Quotient.inductionOn w fun _ => rfl

private theorem isoActBoundary_one {Y : Type*} [PseudoMetricSpace Y] (w : VisualBoundary Y) :
    isoActBoundary (1 : Y ≃ᵢ Y) w = w :=
  Quotient.inductionOn w fun _ => rfl

/-- **Theorem 1.3(3)(a) / Proposition 4.1** (Full support duality and exclusion of rank-one
joining lines in `V`, version 1). -/
theorem theorem_1_3_part3a_proved
    {X Γ : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group Γ]
    (ρ : Γ →* (X ≃ᵢ X)) (o : X)
    (hgeom : IsGeometricAction ρ) (hRank : HasFlatRankLE X 3)
    (H : Subgroup Γ) (hH_fg : Group.FG H) (hH_nonamen : ¬ IsAmenable H) (hH_noF2 : ¬ ContainsF2 H)
    (μ : SymmetricFinSuppGenProb H)
    (V : Set X) (ho : o ∈ V) (hV_min : IsMinimalCarrier (ρ.comp H.subtype) V)
    (rwData : STA26RandomWalkData (ρ.comp H.subtype) o μ)
    (hNoFin : STA26bNoFiniteOrbitRank3Input ρ)
    (hWTA : WTA26CoreInput) :
    (∀ ξ ∈ topSupport o rwData.nu, ∀ ζ ∈ topSupport o rwData.nu,
      IsDualBoundaryPair (ρ.comp H.subtype) o ξ ζ) ∧
    (∀ c : GeodesicLine X, (∀ t : ℝ, c.toFun t ∈ V) →
      c.posEndpoint ∈ topSupport o rwData.nu → c.negEndpoint ∈ topSupport o rwData.nu →
      BoundsFlatHalfPlaneIn V c) := by
  let ρH : H →* (X ≃ᵢ X) := ρ.comp H.subtype
  have hdual_all : ∀ ξ ∈ topSupport o rwData.nu, ∀ ζ ∈ topSupport o rwData.nu,
      IsDualBoundaryPair ρH o ξ ζ := by
    intro ξ hξ ζ hζ
    letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
    haveI : CompactSpace (VisualCompactification X) := compactSpace_visualCompactTopology o
    haveI : T2Space (VisualCompactification X) := t2Space_visualCompactTopology o
    haveI : SecondCountableTopology (VisualCompactification X) :=
      secondCountable_visualCompactTopology o
    letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
    haveI : IsProbabilityMeasure rwData.P := rwData.hP_prob
    obtain ⟨U, hU_open, hU_basis⟩ :=
      (nhds_basis_opens (Sum.inr ξ : VisualCompactification X)).exists_antitone_subbasis
    obtain ⟨U', hU'_open, hU'_basis⟩ :=
      (nhds_basis_opens (Sum.inr ζ : VisualCompactification X)).exists_antitone_subbasis
    have hex_step : ∀ m : ℕ, ∃ k : H,
        (Sum.inl (ρH k o) : VisualCompactification X) ∈ U m ∧
        (Sum.inl (ρH k⁻¹ o) : VisualCompactification X) ∈ U' m ∧
        (m : ℝ) < dist o (ρH k o) := by
      intro m
      obtain ⟨φ, hφ0, hφ1, hφIcc⟩ := exists_continuous_zero_one_of_isClosed
        (hU_open m).2.isClosed_compl isClosed_singleton
        (Set.disjoint_singleton_right.mpr fun h => h (hU_open m).1)
      obtain ⟨ψ, hψ0, hψ1, hψIcc⟩ := exists_continuous_zero_one_of_isClosed
        (hU'_open m).2.isClosed_compl isClosed_singleton
        (Set.disjoint_singleton_right.mpr fun h => h (hU'_open m).1)
      have hφ_bdd : ∀ z, |φ z| ≤ 1 := fun z => by
        rw [abs_of_nonneg (hφIcc z).1]; exact (hφIcc z).2
      have hψ_bdd : ∀ z, |ψ z| ≤ 1 := fun z => by
        rw [abs_of_nonneg (hψIcc z).1]; exact (hψIcc z).2
      have hIφ_pos :
          letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
          letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
          0 < ∫ w, φ (Sum.inr w) ∂rwData.nu :=
        integral_pos_of_topSupport o rwData.nu rwData.hnu_stat.1 hξ φ φ.continuous
          (fun z => (hφIcc z).1) (fun z => (hφIcc z).2) (hφ1 (Set.mem_singleton _))
      have hIψ_pos :
          letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
          letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
          0 < ∫ w, ψ (Sum.inr w) ∂rwData.nu :=
        integral_pos_of_topSupport o rwData.nu rwData.hnu_stat.1 hζ ψ ψ.continuous
          (fun z => (hψIcc z).1) (fun z => (hψIcc z).2) (hψ1 (Set.mem_singleton _))
      let I_prod : ℝ :=
        letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
        letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
        (∫ w, φ (Sum.inr w) ∂rwData.nu) * (∫ w, ψ (Sum.inr w) ∂rwData.nu)
      have hI_pos : 0 < I_prod := mul_pos hIφ_pos hIψ_pos
      have hjoint := walk_tendsto_joint_prod rwData φ ψ φ.continuous ψ.continuous hφ_bdd hψ_bdd
      have hesc := walk_tendsto_escape_zero rwData m
      have hdiff_tendsto : Tendsto
          (fun n : ℕ =>
            (∫ ω, φ (Sum.inl (ρH (rightWalk rwData n ω) o)) *
              ψ (Sum.inl (ρH (rightWalk rwData n ω)⁻¹ o)) ∂rwData.P) -
            (∫ ω, (if (m : ℝ) < dist o (ρH (rightWalk rwData n ω) o) then (0 : ℝ) else 1)
              ∂rwData.P))
          atTop (𝓝 (I_prod - 0)) := hjoint.sub hesc
      rw [sub_zero] at hdiff_tendsto
      obtain ⟨n, hn_pos⟩ :=
        (hdiff_tendsto.eventually (Ioi_mem_nhds hI_pos)).exists
      let G : rwData.Ω → ℝ := fun ω =>
        φ (Sum.inl (ρH (rightWalk rwData n ω) o)) *
        ψ (Sum.inl (ρH (rightWalk rwData n ω)⁻¹ o)) *
        (if (m : ℝ) < dist o (ρH (rightWalk rwData n ω) o) then (1 : ℝ) else 0)
      have hint_prod : Integrable
          (fun ω => φ (Sum.inl (ρH (rightWalk rwData n ω) o)) *
            ψ (Sum.inl (ρH (rightWalk rwData n ω)⁻¹ o))) rwData.P :=
        integrable_of_factors_finStep rwData n
          (fun v => φ (Sum.inl (ρH (rightWalkFromFinStep n v) o)) *
            ψ (Sum.inl (ρH (rightWalkFromFinStep n v)⁻¹ o)))
          (fun ω => by rw [rightWalk_eq_fromFinStep rwData le_rfl])
          1 (fun ω => by
            rw [abs_mul]
            nlinarith [abs_nonneg (φ (Sum.inl (ρH (rightWalk rwData n ω) o))),
              abs_nonneg (ψ (Sum.inl (ρH (rightWalk rwData n ω)⁻¹ o))),
              hφ_bdd (Sum.inl (ρH (rightWalk rwData n ω) o)),
              hψ_bdd (Sum.inl (ρH (rightWalk rwData n ω)⁻¹ o))])
      have hint_esc : Integrable
          (fun ω => if (m : ℝ) < dist o (ρH (rightWalk rwData n ω) o) then (0 : ℝ) else 1)
          rwData.P :=
        integrable_of_factors_finStep rwData n
          (fun v => if (m : ℝ) < dist o (ρH (rightWalkFromFinStep n v) o) then (0 : ℝ) else 1)
          (fun ω => by rw [rightWalk_eq_fromFinStep rwData le_rfl])
          1 (fun ω => by split_ifs <;> norm_num)
      have hint_G : Integrable G rwData.P :=
        integrable_of_factors_finStep rwData n
          (fun v => φ (Sum.inl (ρH (rightWalkFromFinStep n v) o)) *
            ψ (Sum.inl (ρH (rightWalkFromFinStep n v)⁻¹ o)) *
            (if (m : ℝ) < dist o (ρH (rightWalkFromFinStep n v) o) then (1 : ℝ) else 0))
          (fun ω => by dsimp only [G]; rw [rightWalk_eq_fromFinStep rwData le_rfl])
          1 (fun ω => by
            dsimp only [G]
            split_ifs
            · rw [mul_one, abs_mul]
              nlinarith [abs_nonneg (φ (Sum.inl (ρH (rightWalk rwData n ω) o))),
                abs_nonneg (ψ (Sum.inl (ρH (rightWalk rwData n ω)⁻¹ o))),
                hφ_bdd (Sum.inl (ρH (rightWalk rwData n ω) o)),
                hψ_bdd (Sum.inl (ρH (rightWalk rwData n ω)⁻¹ o))]
            · rw [mul_zero, abs_zero]; norm_num)
      have hG_int_pos : 0 < ∫ ω, G ω ∂rwData.P := by
        have hle :
            (∫ ω, φ (Sum.inl (ρH (rightWalk rwData n ω) o)) *
              ψ (Sum.inl (ρH (rightWalk rwData n ω)⁻¹ o)) ∂rwData.P) -
            (∫ ω, (if (m : ℝ) < dist o (ρH (rightWalk rwData n ω) o) then (0 : ℝ) else 1)
              ∂rwData.P) ≤ ∫ ω, G ω ∂rwData.P := by
          rw [← integral_sub hint_prod hint_esc]
          refine integral_mono (hint_prod.sub hint_esc) hint_G fun ω => ?_
          dsimp only [Pi.sub_apply, G]
          split_ifs
          · linarith
          · have h1 := (hφIcc (Sum.inl (ρH (rightWalk rwData n ω) o))).1
            have h2 := (hφIcc (Sum.inl (ρH (rightWalk rwData n ω) o))).2
            have h3 := (hψIcc (Sum.inl (ρH (rightWalk rwData n ω)⁻¹ o))).1
            have h4 := (hψIcc (Sum.inl (ρH (rightWalk rwData n ω)⁻¹ o))).2
            nlinarith
        exact lt_of_lt_of_le hn_pos hle
      have ⟨ω, hω_ne⟩ : ∃ ω : rwData.Ω, G ω ≠ 0 := by
        by_contra hall
        push_neg at hall
        have hG0 : G = fun _ => (0 : ℝ) := funext hall
        rw [hG0, integral_zero] at hG_int_pos
        exact lt_irrefl 0 hG_int_pos
      refine ⟨rightWalk rwData n ω, ?_, ?_, ?_⟩
      · by_contra hnotU
        have h0 : φ (Sum.inl (ρH (rightWalk rwData n ω) o)) = 0 := hφ0 hnotU
        apply hω_ne
        dsimp only [G]; rw [h0, zero_mul, zero_mul]
      · by_contra hnotU'
        have h0 : ψ (Sum.inl (ρH (rightWalk rwData n ω)⁻¹ o)) = 0 := hψ0 hnotU'
        apply hω_ne
        dsimp only [G]; rw [h0, mul_zero, zero_mul]
      · by_contra hnotGt
        apply hω_ne
        dsimp only [G]; rw [if_neg hnotGt, mul_zero]
    choose k hk_U hk_U' hk_dist using hex_step
    refine ⟨k, ?_, ?_, ?_⟩
    · rw [hU_basis.toHasBasis.tendsto_right_iff]
      intro i _
      exact Filter.eventually_atTop.mpr ⟨i, fun m hm => hU_basis.antitone hm (hk_U m)⟩
    · rw [hU'_basis.toHasBasis.tendsto_right_iff]
      intro i _
      exact Filter.eventually_atTop.mpr ⟨i, fun m hm => hU'_basis.antitone hm (hk_U' m)⟩
    · rw [Filter.tendsto_atTop]
      intro B
      obtain ⟨M, hM⟩ := exists_nat_gt B
      refine Filter.eventually_atTop.mpr ⟨M, fun m hm => ?_⟩
      have hMm : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith [hk_dist m]
  refine ⟨hdual_all, ?_⟩
  intro c hcV hc_pos hc_neg
  by_contra hnot_flat
  have hV_closed : IsClosed V := hV_min.2.1
  have hV_conv : IsGeodConvex V := hV_min.2.2.1
  have hV_inv : ∀ h : H, ∀ v ∈ V, ρH h v ∈ V := hV_min.2.2.2.1
  haveI : ProperSpace V := ProperSpace.of_isClosed hV_closed
  haveI : CompleteCAT0Space V :=
    { exists_mid := fun x v =>
        let ⟨m, hm⟩ := CompleteCAT0Space.exists_mid x.1 v.1
        ⟨⟨m, hV_conv x.1 x.2 v.1 v.2 (1 / 2) ⟨by norm_num, by norm_num⟩ m hm⟩, fun z => hm z.1⟩ }
  let oV : V := ⟨o, ho⟩
  let ρV : H →* (V ≃ᵢ V) :=
    { toFun := fun h =>
        { toFun := fun v => ⟨ρH h v.1, hV_inv h v.1 v.2⟩
          invFun := fun v => ⟨ρH h⁻¹ v.1, hV_inv h⁻¹ v.1 v.2⟩
          left_inv := fun v => Subtype.ext (by
            change ((ρH h⁻¹ * ρH h) v.1) = v.1
            rw [← map_mul, inv_mul_cancel, map_one]
            rfl)
          right_inv := fun v => Subtype.ext (by
            change ((ρH h * ρH h⁻¹) v.1) = v.1
            rw [← map_mul, mul_inv_cancel, map_one]
            rfl)
          isometry_toFun := Isometry.of_dist_eq fun x y => (ρH h).isometry.dist_eq x.1 y.1 }
      map_one' := IsometryEquiv.ext fun v => Subtype.ext (by
        change (ρH 1) v.1 = v.1
        rw [map_one]
        rfl)
      map_mul' := fun h₁ h₂ => IsometryEquiv.ext fun v => Subtype.ext (by
        change (ρH (h₁ * h₂)) v.1 = (ρH h₁) ((ρH h₂) v.1)
        rw [map_mul]
        rfl) }
  let cV : GeodesicLine V :=
    { toFun := fun t => ⟨c.toFun t, hcV t⟩
      isometric := fun s t => c.isometric s t }
  have hcV_not_flat : ¬ BoundsFlatHalfPlane cV := by
    rintro ⟨fV, hfV0, hfV_dist⟩
    exact hnot_flat ⟨fun s t => (fV s t).1, fun t => congrArg Subtype.val (hfV0 t),
      fun s t _ => (fV s t).2, hfV_dist⟩
  let embRay : GeodesicRay V → GeodesicRay X := fun r =>
    { toFun := fun t => (r.toFun t).1
      isometric := r.isometric }
  let embBdry : VisualBoundary V → VisualBoundary X :=
    Quotient.map embRay fun _ _ h => h
  have hemb_iso : ∀ (h : H) (ξ : VisualBoundary V),
      embBdry (isoActBoundary (ρV h) ξ) = isoActBoundary (ρH h) (embBdry ξ) :=
    fun _ ξ => Quotient.inductionOn ξ fun _ => rfl
  have hseg_coe : ∀ (v : V) (r : ℝ), (segPoint oV v r).1 = segPoint o v.1 r := by
    intro v r
    let α : ℝ := if dist o v.1 = 0 then 0 else min 1 (max 0 (r / dist o v.1))
    have hα : α ∈ Set.Icc (0 : ℝ) 1 := by
      by_cases hd : dist o v.1 = 0
      · simp only [α, if_pos hd]; exact ⟨le_rfl, zero_le_one⟩
      · simp only [α, if_neg hd]; exact ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩
    have hpX : IsPointAt o v.1 α (segPoint o v.1 r) := isPointAt_segPoint o v.1 r
    have hmem : segPoint o v.1 r ∈ V := hV_conv o ho v.1 v.2 α hα (segPoint o v.1 r) hpX
    have hpV₁ : IsPointAt oV v α ⟨segPoint o v.1 r, hmem⟩ := fun z => hpX z.1
    have hpV₂ : IsPointAt oV v α (segPoint oV v r) := isPointAt_segPoint oV v r
    exact congrArg Subtype.val (IsPointAt.unique hα hpV₂ hpV₁)
  have hray_coe : ∀ (ξ : VisualBoundary V) {t : ℝ}, 0 ≤ t →
      (rayFrom oV ξ t).1 = rayFrom o (embBdry ξ) t := by
    intro ξ t ht
    have h0 : (embRay (rayFromRay oV ξ)).toFun 0 = o := by
      change ((rayFromRay oV ξ).toFun 0).1 = o
      rw [rayFromRay_zero]
    have hq : Quotient.mk (asymptoticSetoid X) (embRay (rayFromRay oV ξ)) = embBdry ξ :=
      congrArg embBdry (rayFromRay_mk oV ξ)
    have hunq := rayFrom_unique o (embBdry ξ) (embRay (rayFromRay oV ξ)) h0 hq ht
    rw [hunq, rayFrom_eq_rayFromRay]
  let embComp : VisualCompactification V → VisualCompactification X := fun z =>
    match z with
    | Sum.inl v => Sum.inl v.1
    | Sum.inr ξ => Sum.inr (embBdry ξ)
  have hrad_coe : ∀ (z : VisualCompactification V) (n : ℕ),
      (radialPoint oV z (n : ℝ)).1 = radialPoint o (embComp z) (n : ℝ) := by
    intro z n
    cases z with
    | inl v => exact hseg_coe v (n : ℝ)
    | inr ξ => exact hray_coe ξ (Nat.cast_nonneg n)
  have htendsto_emb : ∀ (u : ℕ → VisualCompactification V) (z : VisualCompactification V),
      Tendsto (fun m => embComp (u m)) atTop (@nhds _ (visualCompactTopology o) (embComp z)) →
      Tendsto u atTop (@nhds _ (visualCompactTopology oV) z) := by
    intro u z h
    rw [visualCompactTopology, nhds_induced, tendsto_comap_iff, tendsto_pi_nhds] at h ⊢
    intro n
    rw [tendsto_subtype_rng]
    simpa only [Function.comp_apply, hrad_coe] using h n
  have hdualV : IsDualBoundaryPair ρV oV cV.posEndpoint cV.negEndpoint := by
    obtain ⟨k, hk_pos, hk_neg, hk_dist⟩ := hdual_all c.posEndpoint hc_pos c.negEndpoint hc_neg
    have hc_pos_eq : embComp (Sum.inr cV.posEndpoint) = Sum.inr c.posEndpoint := rfl
    have hc_neg_eq : embComp (Sum.inr cV.negEndpoint) = Sum.inr c.negEndpoint := rfl
    refine ⟨k, ?_, ?_, hk_dist⟩
    · refine htendsto_emb (fun m => Sum.inl (ρV (k m) oV)) (Sum.inr cV.posEndpoint) ?_
      rw [hc_pos_eq]
      exact hk_pos
    · refine htendsto_emb (fun m => Sum.inl (ρV (k m)⁻¹ oV)) (Sum.inr cV.negEndpoint) ?_
      rw [hc_neg_eq]
      exact hk_neg
  have hrank1 : ∃ k : H, IsRankOneIsometry (ρV k) :=
    hWTA.closing_rankOne V H ρV oV cV hcV_not_flat hdualV
  have hnofix : ∀ (M : Subgroup H), M.FiniteIndex →
      ∀ ξ : VisualBoundary V, ∃ g ∈ M, isoActBoundary (ρV g) ξ ≠ ξ := by
    intro M hM_fin ξ
    haveI : M.FiniteIndex := hM_fin
    by_contra hfix
    push_neg at hfix
    let orbQuot : (H ⧸ M) → VisualBoundary X :=
      Quotient.lift (fun h : H => isoActBoundary (ρ h.1) (embBdry ξ)) fun h₁ h₂ hrel => by
        have hmem : h₁⁻¹ * h₂ ∈ M := QuotientGroup.leftRel_apply.mp hrel
        have hfixV : isoActBoundary (ρV (h₁⁻¹ * h₂)) ξ = ξ := hfix (h₁⁻¹ * h₂) hmem
        have hfixX : isoActBoundary (ρH (h₁⁻¹ * h₂)) (embBdry ξ) = embBdry ξ := by
          rw [← hemb_iso, hfixV]
        calc
          isoActBoundary (ρ h₁.1) (embBdry ξ)
            = isoActBoundary (ρH h₁) (isoActBoundary (ρH (h₁⁻¹ * h₂)) (embBdry ξ)) := by
                rw [hfixX]; rfl
          _ = isoActBoundary (ρH (h₁ * (h₁⁻¹ * h₂))) (embBdry ξ) := by
                rw [map_mul ρH h₁ (h₁⁻¹ * h₂), isoActBoundary_mul (ρH h₁) (ρH (h₁⁻¹ * h₂))]
          _ = isoActBoundary (ρ h₂.1) (embBdry ξ) := by
                rw [mul_inv_cancel_left]; rfl
    have horb_fin : (Set.range (fun h : H => isoActBoundary (ρ h.1) (embBdry ξ))).Finite := by
      refine (Set.finite_range orbQuot).subset ?_
      rintro _ ⟨h, rfl⟩
      exact ⟨Quotient.mk (QuotientGroup.leftRel M) h, rfl⟩
    exact hNoFin.no_finite_orbit hgeom hRank H hH_fg hH_nonamen hH_noF2 (embBdry ξ) horb_fin
  exact hH_noF2 (hWTA.freeSubgroup_of_rankOne_nofix V H ρV hrank1 hnofix)

/-! ### 2. Helpers and proof for `finite_inter_sphericalCircle` -/

private theorem euc3_inner_eq (x y : EuclideanSpace ℝ (Fin 3)) :
    @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply, Real.inner_apply, Real.inner_apply]

private theorem euc3_norm_sq_eq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private noncomputable def cross3 (x y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 =>
    match i.1 with
    | 0 => x 1 * y 2 - x 2 * y 1
    | 1 => x 2 * y 0 - x 0 * y 2
    | _ => x 0 * y 1 - x 1 * y 0

private theorem cross3_zero (x y : EuclideanSpace ℝ (Fin 3)) :
    cross3 x y 0 = x 1 * y 2 - x 2 * y 1 := rfl

private theorem cross3_one (x y : EuclideanSpace ℝ (Fin 3)) :
    cross3 x y 1 = x 2 * y 0 - x 0 * y 2 := rfl

private theorem cross3_two (x y : EuclideanSpace ℝ (Fin 3)) :
    cross3 x y 2 = x 0 * y 1 - x 1 * y 0 := rfl

private theorem cross3_norm_sq (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖cross3 x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - (@inner ℝ _ _ x y) ^ 2 := by
  rw [euc3_norm_sq_eq, euc3_norm_sq_eq, euc3_norm_sq_eq, euc3_inner_eq,
    cross3_zero, cross3_one, cross3_two]
  ring

private theorem smul_eq_of_cross3_norm_sq_zero {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ ^ 2 ≠ 0) (h0 : ‖cross3 x y‖ ^ 2 = 0) :
    y = ((‖x‖ ^ 2)⁻¹ * @inner ℝ _ _ x y) • x := by
  have hlag : ‖x‖ ^ 2 * ‖y‖ ^ 2 - (@inner ℝ _ _ x y) ^ 2 = 0 := by
    rwa [← cross3_norm_sq x y]
  let c : ℝ := @inner ℝ _ _ x y
  have hcomb_sq : ‖(‖x‖ ^ 2) • y - c • x‖ ^ 2 = 0 := by
    have hid : ‖(‖x‖ ^ 2) • y - c • x‖ ^ 2 =
        ‖x‖ ^ 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2 - c ^ 2) := by
      dsimp only [c]
      rw [euc3_norm_sq_eq, euc3_norm_sq_eq, euc3_norm_sq_eq, euc3_inner_eq]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hid, hlag, mul_zero]
  have hcomb : (‖x‖ ^ 2) • y - c • x = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hcomb_sq)
  have heq : (‖x‖ ^ 2) • y = c • x := sub_eq_zero.mp hcomb
  calc
    y = (1 : ℝ) • y := (one_smul ℝ y).symm
    _ = ((‖x‖ ^ 2)⁻¹ * ‖x‖ ^ 2) • y := by rw [inv_mul_cancel₀ hx]
    _ = (‖x‖ ^ 2)⁻¹ • ((‖x‖ ^ 2) • y) := by rw [mul_smul]
    _ = ((‖x‖ ^ 2)⁻¹ * c) • x := by rw [heq, smul_smul]

private theorem collinear_with_cross3_of_orth {u₁ u₂ z : EuclideanSpace ℝ (Fin 3)}
    (hw : ‖cross3 u₁ u₂‖ ^ 2 ≠ 0)
    (h1 : @inner ℝ _ _ z u₁ = 0) (h2 : @inner ℝ _ _ z u₂ = 0) :
    ∃ c : ℝ, z = c • cross3 u₁ u₂ := by
  have hcw_sq : ‖cross3 (cross3 u₁ u₂) z‖ ^ 2 = 0 := by
    have hid : ‖cross3 (cross3 u₁ u₂) z‖ ^ 2 =
        ((@inner ℝ _ _ z u₁) * u₂ 0 - (@inner ℝ _ _ z u₂) * u₁ 0) ^ 2 +
        ((@inner ℝ _ _ z u₁) * u₂ 1 - (@inner ℝ _ _ z u₂) * u₁ 1) ^ 2 +
        ((@inner ℝ _ _ z u₁) * u₂ 2 - (@inner ℝ _ _ z u₂) * u₁ 2) ^ 2 := by
      rw [euc3_norm_sq_eq (cross3 (cross3 u₁ u₂) z),
        cross3_zero (cross3 u₁ u₂) z, cross3_one (cross3 u₁ u₂) z, cross3_two (cross3 u₁ u₂) z,
        cross3_zero u₁ u₂, cross3_one u₁ u₂, cross3_two u₁ u₂,
        euc3_inner_eq z u₁, euc3_inner_eq z u₂]
      ring
    rw [hid, h1, h2]
    ring
  exact ⟨(‖cross3 u₁ u₂‖ ^ 2)⁻¹ * @inner ℝ _ _ (cross3 u₁ u₂) z,
    smul_eq_of_cross3_norm_sq_zero hw hcw_sq⟩

/-- Two distinct spherical circles `C_{a₁, r₁}` and `C_{a₂, r₂}` on `S² ⊂ ℝ³` (`0 < r₁, r₂ < π`)
have finite intersection (in fact at most 2 points). -/
theorem finite_inter_sphericalCircle (a₁ a₂ : Sphere2) (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁ ∧ r₁ < Real.pi) (hr₂ : 0 < r₂ ∧ r₂ < Real.pi)
    (hne : sphericalCircle a₁ r₁ ≠ sphericalCircle a₂ r₂) :
    (sphericalCircle a₁ r₁ ∩ sphericalCircle a₂ r₂).Finite := by
  let S : Set Sphere2 := sphericalCircle a₁ r₁ ∩ sphericalCircle a₂ r₂
  change S.Finite
  by_contra hnotfin
  have ⟨v₁, hv₁⟩ : ∃ v₁, v₁ ∈ S := by
    by_contra h
    exact hnotfin (Set.finite_empty.subset fun x hx => (h ⟨x, hx⟩).elim)
  have ⟨v₂, hv₂, hv₂₁⟩ : ∃ v₂ ∈ S, v₂ ≠ v₁ := by
    by_contra h
    push_neg at h
    exact hnotfin ((Set.finite_singleton v₁).subset fun x hx => Set.mem_singleton_iff.mpr (h x hx))
  have ⟨v₃, hv₃, hv₃₁, hv₃₂⟩ : ∃ v₃ ∈ S, v₃ ≠ v₁ ∧ v₃ ≠ v₂ := by
    by_contra h
    push_neg at h
    refine hnotfin (((Set.finite_singleton v₂).insert v₁).subset fun x hx => ?_)
    by_cases hx₁ : x = v₁
    · exact Set.mem_insert_iff.mpr (Or.inl hx₁)
    · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (h x hx hx₁)))
  let u₁ : EuclideanSpace ℝ (Fin 3) := v₂.1 - v₁.1
  let u₂ : EuclideanSpace ℝ (Fin 3) := v₃.1 - v₁.1
  have hu₁_ne : u₁ ≠ 0 := sub_ne_zero.mpr fun h => hv₂₁ (Subtype.ext h)
  have hu₂_ne : u₂ ≠ 0 := sub_ne_zero.mpr fun h => hv₃₁ (Subtype.ext h)
  have hu₁_sq_ne : ‖u₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu₁_ne)
  have hnv₁ : ‖v₁.1‖ = 1 := mem_sphere_zero_iff_norm.mp v₁.2
  have hnv₂ : ‖v₂.1‖ = 1 := mem_sphere_zero_iff_norm.mp v₂.2
  have hnv₃ : ‖v₃.1‖ = 1 := mem_sphere_zero_iff_norm.mp v₃.2
  have hw_ne : ‖cross3 u₁ u₂‖ ^ 2 ≠ 0 := by
    intro hw0
    have hu₂_eq := smul_eq_of_cross3_norm_sq_zero hu₁_sq_ne hw0
    set t : ℝ := (‖u₁‖ ^ 2)⁻¹ * @inner ℝ _ _ u₁ u₂
    have hv₂_eq : v₂.1 = v₁.1 + u₁ := (add_sub_cancel v₁.1 v₂.1).symm
    have hv₃_eq : v₃.1 = v₁.1 + t • u₁ := by
      dsimp only [u₂] at hu₂_eq
      rw [← hu₂_eq, add_sub_cancel]
    have hpoly : t * (t - 1) * ‖u₁‖ ^ 2 =
        (‖v₁.1 + t • u₁‖ ^ 2 - ‖v₁.1‖ ^ 2) - t * (‖v₁.1 + u₁‖ ^ 2 - ‖v₁.1‖ ^ 2) := by
      rw [euc3_norm_sq_eq, euc3_norm_sq_eq, euc3_norm_sq_eq, euc3_norm_sq_eq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [← hv₃_eq, ← hv₂_eq, hnv₁, hnv₂, hnv₃] at hpoly
    have hprod0 : t * (t - 1) * ‖u₁‖ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_right hu₁_sq_ne) with ht0 | ht1
    · rw [ht0, zero_smul] at hu₂_eq
      exact hu₂_ne hu₂_eq
    · have ht_one : t = 1 := sub_eq_zero.mp ht1
      rw [ht_one, one_smul, ← hv₂_eq] at hv₃_eq
      exact hv₃₂ (Subtype.ext hv₃_eq)
  have ha₁_u₁ : @inner ℝ _ _ a₁.1 u₁ = 0 := by
    have h1 : @inner ℝ _ _ a₁.1 v₁.1 = Real.cos r₁ := hv₁.1
    have h2 : @inner ℝ _ _ a₁.1 v₂.1 = Real.cos r₁ := hv₂.1
    dsimp only [u₁]
    rw [euc3_inner_eq] at h1 h2 ⊢
    simp only [PiLp.sub_apply]
    linarith
  have ha₁_u₂ : @inner ℝ _ _ a₁.1 u₂ = 0 := by
    have h1 : @inner ℝ _ _ a₁.1 v₁.1 = Real.cos r₁ := hv₁.1
    have h3 : @inner ℝ _ _ a₁.1 v₃.1 = Real.cos r₁ := hv₃.1
    dsimp only [u₂]
    rw [euc3_inner_eq] at h1 h3 ⊢
    simp only [PiLp.sub_apply]
    linarith
  have ha₂_u₁ : @inner ℝ _ _ a₂.1 u₁ = 0 := by
    have h1 : @inner ℝ _ _ a₂.1 v₁.1 = Real.cos r₂ := hv₁.2
    have h2 : @inner ℝ _ _ a₂.1 v₂.1 = Real.cos r₂ := hv₂.2
    dsimp only [u₁]
    rw [euc3_inner_eq] at h1 h2 ⊢
    simp only [PiLp.sub_apply]
    linarith
  have ha₂_u₂ : @inner ℝ _ _ a₂.1 u₂ = 0 := by
    have h1 : @inner ℝ _ _ a₂.1 v₁.1 = Real.cos r₂ := hv₁.2
    have h3 : @inner ℝ _ _ a₂.1 v₃.1 = Real.cos r₂ := hv₃.2
    dsimp only [u₂]
    rw [euc3_inner_eq] at h1 h3 ⊢
    simp only [PiLp.sub_apply]
    linarith
  obtain ⟨c₁, hc₁⟩ := collinear_with_cross3_of_orth hw_ne ha₁_u₁ ha₁_u₂
  obtain ⟨c₂, hc₂⟩ := collinear_with_cross3_of_orth hw_ne ha₂_u₁ ha₂_u₂
  have hna₁ : ‖a₁.1‖ = 1 := mem_sphere_zero_iff_norm.mp a₁.2
  have hna₂ : ‖a₂.1‖ = 1 := mem_sphere_zero_iff_norm.mp a₂.2
  have hc₁_ne : c₁ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc₁
    rw [hc₁, norm_zero] at hna₁
    norm_num at hna₁
  let c : ℝ := c₂ * c₁⁻¹
  have ha₂_smul : a₂.1 = c • a₁.1 := by
    dsimp only [c]
    rw [hc₂, hc₁, smul_smul]
    congr 1
    rw [mul_assoc, inv_mul_cancel₀ hc₁_ne, mul_one]
  have hc_abs : |c| = 1 := by
    have hnorm := congrArg (fun v => ‖v‖) ha₂_smul
    rw [hna₂, norm_smul, Real.norm_eq_abs, hna₁, mul_one] at hnorm
    exact hnorm.symm
  have hc_sq : (c - 1) * (c + 1) = 0 := by
    have : c ^ 2 = 1 := by rw [← sq_abs, hc_abs, one_pow]
    linarith
  rcases mul_eq_zero.mp hc_sq with hc_one | hc_neg_one
  · have hc1 : c = 1 := sub_eq_zero.mp hc_one
    rw [hc1, one_smul] at ha₂_smul
    have ha_eq : a₁ = a₂ := Subtype.ext ha₂_smul.symm
    have hcos_eq : Real.cos r₁ = Real.cos r₂ := by
      have h1 : @inner ℝ _ _ a₁.1 v₁.1 = Real.cos r₁ := hv₁.1
      have h2 : @inner ℝ _ _ a₂.1 v₁.1 = Real.cos r₂ := hv₁.2
      rw [ha₂_smul] at h2
      linarith
    apply hne
    rw [ha_eq]
    ext v
    simp only [sphericalCircle, Set.mem_ofPred_eq, hcos_eq]
  · have hcm1 : c = -1 := by linarith
    rw [hcm1, neg_one_smul] at ha₂_smul
    have hcos_neg : Real.cos r₂ = -Real.cos r₁ := by
      have h1 : @inner ℝ _ _ a₁.1 v₁.1 = Real.cos r₁ := hv₁.1
      have h2 : @inner ℝ _ _ a₂.1 v₁.1 = Real.cos r₂ := hv₁.2
      rw [ha₂_smul, euc3_inner_eq] at h2
      rw [euc3_inner_eq] at h1
      simp only [PiLp.neg_apply] at h2
      linarith
    apply hne
    ext v
    simp only [sphericalCircle, Set.mem_ofPred_eq, ha₂_smul, hcos_neg]
    rw [euc3_inner_eq, euc3_inner_eq]
    simp only [PiLp.neg_apply]
    constructor <;> intro h <;> linarith

/-! ### 3. Helpers and proof for Theorem 1.3(3)(d) & Proposition 4.5(1)–(3) -/

private theorem ofReal_angDist_le_titsDist {X : Type*} [MetricSpace X] (o : X)
    (ξ η : VisualBoundary X) :
    ENNReal.ofReal (angDist o ξ η) ≤ titsDist o ξ η := by
  unfold titsDist
  refine le_sInf ?_
  rintro L ⟨γ, h0, h1, _, hlen⟩
  refine le_trans ?_ hlen
  unfold angCurveLength
  let p : Fin 2 → Set.Icc (0 : ℝ) 1 := fun i =>
    if i.1 = 0 then ⟨0, left_mem_Icc.mpr zero_le_one⟩ else ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have hp_mono : Monotone p := by
    intro i j hij
    by_cases hi : i.1 = 0
    · change (p i).1 ≤ (p j).1
      simp only [p, if_pos hi]
      exact (p j).2.1
    · have hi1 : i.1 = 1 := by omega
      have hj : j.1 ≠ 0 := by
        have hij_val : i.1 ≤ j.1 := hij
        omega
      simp only [p, if_neg hi, if_neg hj, le_rfl]
  refine le_trans ?_ (le_iSup (fun n : ℕ =>
    ⨆ (q : Fin (n + 1) → Set.Icc (0 : ℝ) 1),
      if Monotone q then
        ∑ i : Fin n, ENNReal.ofReal (angDist o (γ (q i.castSucc)) (γ (q i.succ)))
      else 0) 1)
  refine le_trans ?_ (le_iSup (fun q : Fin 2 → Set.Icc (0 : ℝ) 1 =>
    if Monotone q then
      ∑ i : Fin 1, ENNReal.ofReal (angDist o (γ (q i.castSucc)) (γ (q i.succ)))
    else 0) p)
  rw [if_pos hp_mono, Fin.sum_univ_one]
  have hp0 : p (0 : Fin 1).castSucc = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := rfl
  have hp1 : p (0 : Fin 1).succ = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := rfl
  rw [hp0, hp1, h0, h1]

private theorem titsDist_triangle_of_add_lt_pi {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] {o : X} (hBH99 : BH99TitsCAT1Input o)
    {ξ η ζ : VisualBoundary X}
    (hsum : titsDist o ξ η + titsDist o η ζ < ENNReal.ofReal Real.pi) :
    titsDist o ξ ζ ≤ titsDist o ξ η + titsDist o η ζ := by
  have h1_lt : titsDist o ξ η < ENNReal.ofReal Real.pi := lt_of_le_of_lt le_self_add hsum
  have h2_lt : titsDist o η ζ < ENNReal.ofReal Real.pi := lt_of_le_of_lt le_add_self hsum
  have ha1_lt : angDist o ξ η < Real.pi :=
    (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).mp
      ((ofReal_angDist_le_titsDist o ξ η).trans_lt h1_lt)
  have ha2_lt : angDist o η ζ < Real.pi :=
    (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).mp
      ((ofReal_angDist_le_titsDist o η ζ).trans_lt h2_lt)
  have ht1 : titsDist o ξ η = ENNReal.ofReal (angDist o ξ η) :=
    hBH99.titsDist_eq_angDist_of_lt_pi ξ η ha1_lt
  have ht2 : titsDist o η ζ = ENNReal.ofReal (angDist o η ζ) :=
    hBH99.titsDist_eq_angDist_of_lt_pi η ζ ha2_lt
  have hadd_eq : titsDist o ξ η + titsDist o η ζ =
      ENNReal.ofReal (angDist o ξ η + angDist o η ζ) := by
    rw [ht1, ht2, ← ENNReal.ofReal_add (angDist_nonneg o ξ η) (angDist_nonneg o η ζ)]
  have ha_sum_lt : angDist o ξ η + angDist o η ζ < Real.pi :=
    (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).mp (hadd_eq ▸ hsum)
  have ha3_le : angDist o ξ ζ ≤ angDist o ξ η + angDist o η ζ :=
    hBH99.angDist_triangle ξ η ζ
  have ha3_lt : angDist o ξ ζ < Real.pi := lt_of_le_of_lt ha3_le ha_sum_lt
  rw [hBH99.titsDist_eq_angDist_of_lt_pi ξ ζ ha3_lt, hadd_eq]
  exact ENNReal.ofReal_le_ofReal ha3_le

private theorem titsDist_le_partial_sum {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] {o : X} (hBH99 : BH99TitsCAT1Input o) {m : ℕ}
    (p : Fin (m + 2) → VisualBoundary X) (r : ℕ) (hr : r ≤ m + 1)
    (hlt : (∑ j : Fin r, titsDist o (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩)) <
      ENNReal.ofReal Real.pi) :
    titsDist o (p ⟨0, by omega⟩) (p ⟨r, by omega⟩) ≤
      ∑ j : Fin r, titsDist o (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩) := by
  induction r with
  | zero =>
    have hself : titsDist o (p ⟨0, by omega⟩) (p ⟨0, by omega⟩) = 0 := by
      rw [hBH99.titsDist_eq_angDist_of_lt_pi _ _ (by rw [angDist_self]; exact Real.pi_pos),
        angDist_self, ENNReal.ofReal_zero]
    rw [hself]
    exact zero_le
  | succ r ih =>
    rw [Fin.sum_univ_castSucc] at hlt ⊢
    have hlt' : (∑ j : Fin r, titsDist o (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩)) <
        ENNReal.ofReal Real.pi := lt_of_le_of_lt le_self_add hlt
    have h_ih := ih (by omega) hlt'
    have h_add_lt : titsDist o (p ⟨0, by omega⟩) (p ⟨r, by omega⟩) +
        titsDist o (p ⟨r, by omega⟩) (p ⟨r + 1, by omega⟩) < ENNReal.ofReal Real.pi :=
      lt_of_le_of_lt (add_le_add_left h_ih _) hlt
    exact (titsDist_triangle_of_add_lt_pi hBH99 h_add_lt).trans (add_le_add_left h_ih _)

private theorem isFiniteSaturatedEnvelope_singleton_inl {X : Type*} [MetricSpace X] {o : X}
    {C : Set (VisualBoundary X)} (P : Polyhedral2Model o C) :
    P.IsFiniteSaturatedEnvelope ({Sum.inl ()} : Set P.SigmaMod) := by
  let isRightSigma : P.SigmaMod → Prop := fun z =>
    match z with
    | Sum.inl _ => False
    | Sum.inr _ => True
  refine ⟨Set.mem_singleton _, ?_, ?_⟩
  · intro e
    refine Or.inl (Set.finite_empty.subset fun t ht => ?_)
    have h : (Sum.inr (Sum.inl ⟨e, t⟩) : P.SigmaMod) = (Sum.inl () : P.SigmaMod) :=
      Set.mem_singleton_iff.mp ht
    have htf : True = False := congrArg isRightSigma h
    exact False.elim (Eq.mp htf trivial)
  · intro j
    refine ⟨∅, ∅, by simp, ?_⟩
    ext p
    constructor
    · intro hp
      have h : (Sum.inr (Sum.inr ⟨j, p⟩) : P.SigmaMod) = (Sum.inl () : P.SigmaMod) :=
        Set.mem_singleton_iff.mp hp
      have htf : True = False := congrArg isRightSigma h
      exact False.elim (Eq.mp htf trivial)
    · rintro (hp | hp)
      · obtain ⟨ar, hp'⟩ := Set.mem_iUnion.mp hp
        obtain ⟨har, _⟩ := Set.mem_iUnion.mp hp'
        exact False.elim (Finset.notMem_empty ar har)
      · exact False.elim (Finset.notMem_empty p (Finset.mem_coe.mp hp))

private theorem isFiniteSaturatedEnvelope_union {X : Type*} [MetricSpace X] {o : X}
    {C : Set (VisualBoundary X)} {P : Polyhedral2Model o C} {E₁ E₂ : Set P.SigmaMod}
    (h₁ : P.IsFiniteSaturatedEnvelope E₁) (h₂ : P.IsFiniteSaturatedEnvelope E₂) :
    P.IsFiniteSaturatedEnvelope (E₁ ∪ E₂) := by
  refine ⟨Or.inl h₁.1, ?_, ?_⟩
  · intro e
    rcases h₁.2.1 e with h1f | h1u
    · rcases h₂.2.1 e with h2f | h2u
      · exact Or.inl ((h1f.union h2f).subset fun _ ht => ht)
      · exact Or.inr fun t => Or.inr (h2u t)
    · exact Or.inr fun t => Or.inl (h1u t)
  · intro j
    obtain ⟨circs₁, pts₁, hc₁, heq₁⟩ := h₁.2.2 j
    obtain ⟨circs₂, pts₂, hc₂, heq₂⟩ := h₂.2.2 j
    refine ⟨circs₁ ∪ circs₂, pts₁ ∪ pts₂, ?_, ?_⟩
    · intro ar har
      rcases Finset.mem_union.mp har with h | h
      · exact hc₁ ar h
      · exact hc₂ ar h
    · have hpre : { p : P.PolyStratum j | Sum.inr (Sum.inr ⟨j, p⟩) ∈ E₁ ∪ E₂ } =
          { p : P.PolyStratum j | Sum.inr (Sum.inr ⟨j, p⟩) ∈ E₁ } ∪
          { p : P.PolyStratum j | Sum.inr (Sum.inr ⟨j, p⟩) ∈ E₂ } := by
        ext p; exact Iff.rfl
      rw [hpre, heq₁, heq₂]
      ext p
      simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_coe, Finset.mem_union]
      constructor
      · rintro ((⟨ar, har, hp⟩ | hp) | (⟨ar, har, hp⟩ | hp))
        · exact Or.inl ⟨ar, Or.inl har, hp⟩
        · exact Or.inr (Or.inl hp)
        · exact Or.inl ⟨ar, Or.inr har, hp⟩
        · exact Or.inr (Or.inr hp)
      · rintro (⟨ar, har | har, hp⟩ | (hp | hp))
        · exact Or.inl (Or.inl ⟨ar, har, hp⟩)
        · exact Or.inr (Or.inl ⟨ar, har, hp⟩)
        · exact Or.inl (Or.inr hp)
        · exact Or.inr (Or.inr hp)

private theorem isFiniteSaturatedEnvelope_biUnion {X : Type*} [MetricSpace X] {o : X}
    {C : Set (VisualBoundary X)} {P : Polyhedral2Model o C}
    {α : Type*} (I : Finset α) (f : α → Set P.SigmaMod)
    (hf : ∀ a ∈ I, P.IsFiniteSaturatedEnvelope (f a)) :
    P.IsFiniteSaturatedEnvelope ({Sum.inl ()} ∪ ⋃ a ∈ I, f a) := by
  induction I using Finset.induction_on with
  | empty =>
    have heq : ({Sum.inl ()} ∪ ⋃ a ∈ (∅ : Finset α), f a) = ({Sum.inl ()} : Set P.SigmaMod) := by
      ext z; simp
    rw [heq]
    exact isFiniteSaturatedEnvelope_singleton_inl P
  | @insert a s _ ih =>
    have heq : ({Sum.inl ()} ∪ ⋃ x ∈ insert a s, f x) =
        f a ∪ ({Sum.inl ()} ∪ ⋃ x ∈ s, f x) := by
      ext z
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_insert]
      constructor
      · rintro (h | ⟨x, rfl | hxs, hfx⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inl hfx
        · exact Or.inr (Or.inr ⟨x, hxs, hfx⟩)
      · rintro (hfa | (h | ⟨x, hxs, hfx⟩))
        · exact Or.inr ⟨a, Or.inl rfl, hfa⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, Or.inr hxs, hfx⟩
    rw [heq]
    exact isFiniteSaturatedEnvelope_union (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private lemma inner_sphere2_mem_Icc (a v : Sphere2) :
    @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ a.1 v.1 ∈ Set.Icc (-1 : ℝ) 1 := by
  have ha : ‖a.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using a.2
  have hv : ‖v.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using v.2
  have habs : |@inner ℝ (EuclideanSpace ℝ (Fin 3)) _ a.1 v.1| ≤ 1 := by
    calc |@inner ℝ (EuclideanSpace ℝ (Fin 3)) _ a.1 v.1|
        ≤ ‖a.1‖ * ‖v.1‖ := abs_real_inner_le_norm a.1 v.1
      _ = 1 := by rw [ha, hv, mul_one]
  exact abs_le.mp habs

private lemma sphereAngleDist_eq_iff_mem_sphericalCircle (a v : Sphere2) {r : ℝ}
    (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    sphereAngleDist a v = r ↔ v ∈ sphericalCircle a r := by
  have hIcc := inner_sphere2_mem_Icc a v
  unfold sphereAngleDist sphericalCircle
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    have hcos := congrArg Real.cos h
    rwa [Real.cos_arccos hIcc.1 hIcc.2] at hcos
  · intro h
    rw [h, Real.arccos_cos hr0 hrpi]

private lemma finite_quadratic_roots (a b c : ℝ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ({ x : ℝ | a * x ^ 2 + b * x + c = 0 }).Finite := by
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      have hc : c ≠ 0 := by tauto
      have hemp : { x : ℝ | 0 * x ^ 2 + 0 * x + c = 0 } = ∅ := by
        ext x; simp [hc]
      rw [hemp]; exact Set.finite_empty
    · refine (Set.finite_singleton (-c / b)).subset ?_
      intro x hx
      simp only [Set.mem_ofPred_eq, zero_mul, zero_add] at hx
      simp only [Set.mem_singleton_iff]
      field_simp [hb]
      linarith
  · by_cases hne_set : ({ x : ℝ | a * x ^ 2 + b * x + c = 0 }).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne_set
      simp only [Set.mem_ofPred_eq] at hx₀
      refine ((Set.finite_singleton (-x₀ - b / a)).insert x₀).subset ?_
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx
      have hfac : (x - x₀) * (a * (x + x₀) + b) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Set.mem_insert_iff.mpr (Or.inl (by linarith))
      · refine Set.mem_insert_iff.mpr (Or.inr ?_)
        simp only [Set.mem_singleton_iff]
        field_simp [ha]
        linarith
    · rw [Set.not_nonempty_iff_eq_empty.mp hne_set]
      exact Set.finite_empty

/-- A trigonometric equation `A * cos u + B * sin u = C` on `(0, ℓ)` (`0 < ℓ < π`) holds either
for finitely many `u` (at most 2, via the Weierstrass substitution `x = tan (u / 2)`) or for all `u`. -/
private lemma finite_or_all_trig_eq (A B C ℓ : ℝ) (hℓ_lt : ℓ < Real.pi) :
    ({ u : Set.Ioo (0 : ℝ) ℓ | A * Real.cos u.1 + B * Real.sin u.1 = C }).Finite ∨
    (∀ u : Set.Ioo (0 : ℝ) ℓ, A * Real.cos u.1 + B * Real.sin u.1 = C) := by
  by_cases hAB : A = 0 ∧ B = 0
  · rcases hAB with ⟨rfl, rfl⟩
    by_cases hC : C = 0
    · subst hC; exact Or.inr fun _ => by ring
    · refine Or.inl ?_
      have hemp : { u : Set.Ioo (0 : ℝ) ℓ | 0 * Real.cos u.1 + 0 * Real.sin u.1 = C } = ∅ := by
        ext u; simp [Ne.symm hC]
      rw [hemp]; exact Set.finite_empty
  · refine Or.inl ?_
    have hcoeff : (A + C) ≠ 0 ∨ (-2 * B) ≠ 0 ∨ (C - A) ≠ 0 := by
      by_contra h
      push_neg at h
      exact hAB ⟨by linarith, by linarith⟩
    let S := { u : Set.Ioo (0 : ℝ) ℓ | A * Real.cos u.1 + B * Real.sin u.1 = C }
    let f : Set.Ioo (0 : ℝ) ℓ → ℝ := fun u => Real.tan (u.1 / 2)
    have hf_inj : Function.Injective f := by
      intro u v huv
      have hu_mem : u.1 / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [u.2.1, Real.pi_pos], by linarith [u.2.2]⟩
      have hv_mem : v.1 / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [v.2.1, Real.pi_pos], by linarith [v.2.2]⟩
      have hhalf : u.1 / 2 = v.1 / 2 := Real.strictMonoOn_tan.injOn hu_mem hv_mem huv
      exact Subtype.ext (by linarith)
    have hf_maps : f '' S ⊆ { x : ℝ | (A + C) * x ^ 2 + (-2 * B) * x + (C - A) = 0 } := by
      rintro _ ⟨u, hu, rfl⟩
      change A * Real.cos u.1 + B * Real.sin u.1 = C at hu
      simp only [Set.mem_ofPred_eq]
      have hc_pos : 0 < Real.cos (u.1 / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [u.2.1, Real.pi_pos], by linarith [u.2.2]⟩
      have hc_ne : Real.cos (u.1 / 2) ≠ 0 := hc_pos.ne'
      have h2 : u.1 = 2 * (u.1 / 2) := by ring
      have hcos2 : Real.cos u.1 = Real.cos (u.1 / 2) ^ 2 - Real.sin (u.1 / 2) ^ 2 := by
        conv_lhs => rw [h2]
        rw [Real.cos_two_mul]
        nlinarith [Real.sin_sq_add_cos_sq (u.1 / 2)]
      have hsin2 : Real.sin u.1 = 2 * Real.sin (u.1 / 2) * Real.cos (u.1 / 2) := by
        conv_lhs => rw [h2]
        rw [Real.sin_two_mul]
      have htan : f u = Real.sin (u.1 / 2) / Real.cos (u.1 / 2) := Real.tan_eq_sin_div_cos _
      rw [htan]
      have hsq : Real.sin (u.1 / 2) ^ 2 + Real.cos (u.1 / 2) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq (u.1 / 2)
      rw [hcos2, hsin2] at hu
      have hC : C * (Real.sin (u.1 / 2) ^ 2 + Real.cos (u.1 / 2) ^ 2) = C := by
        rw [hsq, mul_one]
      have hmul : (A + C) * Real.sin (u.1 / 2) ^ 2 +
          (-2 * B) * Real.sin (u.1 / 2) * Real.cos (u.1 / 2) +
          (C - A) * Real.cos (u.1 / 2) ^ 2 = 0 := by
        linarith [hu, hC]
      have hdiv : ((A + C) * (Real.sin (u.1 / 2) / Real.cos (u.1 / 2)) ^ 2 +
          (-2 * B) * (Real.sin (u.1 / 2) / Real.cos (u.1 / 2)) + (C - A)) *
          Real.cos (u.1 / 2) ^ 2 = 0 := by
        have hring : ((A + C) * (Real.sin (u.1 / 2) / Real.cos (u.1 / 2)) ^ 2 +
            (-2 * B) * (Real.sin (u.1 / 2) / Real.cos (u.1 / 2)) + (C - A)) *
            Real.cos (u.1 / 2) ^ 2 =
            (A + C) * Real.sin (u.1 / 2) ^ 2 +
            (-2 * B) * Real.sin (u.1 / 2) * Real.cos (u.1 / 2) +
            (C - A) * Real.cos (u.1 / 2) ^ 2 := by
          field_simp [hc_ne]
        rw [hring]; exact hmul
      exact (mul_eq_zero.mp hdiv).resolve_right (pow_ne_zero 2 hc_ne)
    exact ((finite_quadratic_roots (A + C) (-2 * B) (C - A) hcoeff).subset hf_maps).of_finite_image
      hf_inj.injOn

private noncomputable def devEdgeSet {X : Type*} [MetricSpace X] {o : X} {C : Set (VisualBoundary X)}
    {P : Polyhedral2Model o C} {τ : C → P.SigmaMod}
    (hPoly : MCF26FiniteShapePolyhedralInput o P τ)
    (γ : hPoly.GalleryType) (s : P.SigmaMod) (r : ℝ) (e : Fin P.numEdges) :
    Set (P.EdgeStratum e) :=
  { t : P.EdgeStratum e |
    ∃ u : Set.Ioo (0 : ℝ) (P.edgeLen e), P.edgeProj e u = t ∧
      greatCirclePt (hPoly.devEdgeStart γ e) (hPoly.devEdgeDir γ e) (hPoly.devEdge_orth γ e) u.1 ∈
        sphericalCircle (hPoly.devStart γ s) r }

private theorem devEdgeSet_finite_or_all {X : Type*} [MetricSpace X] {o : X}
    {C : Set (VisualBoundary X)} {P : Polyhedral2Model o C} {τ : C → P.SigmaMod}
    (hPoly : MCF26FiniteShapePolyhedralInput o P τ)
    (γ : hPoly.GalleryType) (s : P.SigmaMod) (r : ℝ) (e : Fin P.numEdges) :
    (devEdgeSet hPoly γ s r e).Finite ∨ ∀ t : P.EdgeStratum e, t ∈ devEdgeSet hPoly γ s r e := by
  let A := @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ (hPoly.devStart γ s).1 (hPoly.devEdgeStart γ e).1
  let B := @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ (hPoly.devStart γ s).1 (hPoly.devEdgeDir γ e).1
  have hinner : ∀ u : Set.Ioo (0 : ℝ) (P.edgeLen e),
      greatCirclePt (hPoly.devEdgeStart γ e) (hPoly.devEdgeDir γ e) (hPoly.devEdge_orth γ e) u.1 ∈
        sphericalCircle (hPoly.devStart γ s) r ↔
      A * Real.cos u.1 + B * Real.sin u.1 = Real.cos r := by
    intro u
    unfold sphericalCircle greatCirclePt
    simp only [Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right]
    constructor <;> intro h <;> linarith
  rcases finite_or_all_trig_eq A B (Real.cos r) (P.edgeLen e) (P.edgeLen_lt_pi e) with hfin | hall
  · refine Or.inl ?_
    refine (hfin.image (P.edgeProj e)).subset ?_
    rintro t ⟨u, rfl, hu⟩
    exact ⟨u, (hinner u).mp hu, rfl⟩
  · refine Or.inr fun t => ?_
    obtain ⟨u, rfl⟩ := Quotient.exists_rep t
    exact ⟨u, rfl, (hinner u).mpr (hall u)⟩

private noncomputable def atomEnv {X : Type*} [MetricSpace X] {o : X} {C : Set (VisualBoundary X)}
    {P : Polyhedral2Model o C} {τ : C → P.SigmaMod}
    (hPoly : MCF26FiniteShapePolyhedralInput o P τ)
    (γ : hPoly.GalleryType) (s : P.SigmaMod) (r : ℝ) : Set P.SigmaMod :=
  { z : P.SigmaMod |
    match z with
    | Sum.inl () => True
    | Sum.inr (Sum.inl ⟨e, t⟩) => t ∈ devEdgeSet hPoly γ s r e
    | Sum.inr (Sum.inr ⟨j, p⟩) => p ∈ P.fullChartwiseCircle j (hPoly.devStart γ s) r }

private theorem isFiniteSaturatedEnvelope_atomEnv {X : Type*} [MetricSpace X] {o : X}
    {C : Set (VisualBoundary X)} {P : Polyhedral2Model o C} {τ : C → P.SigmaMod}
    (hPoly : MCF26FiniteShapePolyhedralInput o P τ)
    (γ : hPoly.GalleryType) (s : P.SigmaMod) {r : ℝ}
    (hr_pos : 0 < r) (hr_lt : r < Real.pi) :
    P.IsFiniteSaturatedEnvelope (atomEnv hPoly γ s r) := by
  refine ⟨trivial, ?_, ?_⟩
  · intro e
    exact devEdgeSet_finite_or_all hPoly γ s r e
  · intro j
    refine ⟨{(hPoly.devStart γ s, r)}, ∅, ?_, ?_⟩
    · intro ar har
      rw [Finset.mem_singleton] at har
      subst har
      exact ⟨hr_pos, hr_lt⟩
    · ext p
      simp only [atomEnv, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Finset.mem_singleton,
        Finset.coe_empty, Set.mem_empty_iff_false, or_false]
      constructor
      · intro hp; exact ⟨(hPoly.devStart γ s, r), rfl, hp⟩
      · rintro ⟨_, rfl, hp⟩; exact hp

private noncomputable def stageEnv {X : Type*} [MetricSpace X] {o : X} {C : Set (VisualBoundary X)}
    {P : Polyhedral2Model o C} {τ : C → P.SigmaMod}
    (hPoly : MCF26FiniteShapePolyhedralInput o P τ)
    (s : P.SigmaMod) (r : ℝ) : Set P.SigmaMod :=
  letI : Finite hPoly.GalleryType := hPoly.galleryType_finite
  letI : Fintype hPoly.GalleryType := Fintype.ofFinite hPoly.GalleryType
  {Sum.inl ()} ∪ ⋃ γ ∈ (Finset.univ : Finset hPoly.GalleryType), atomEnv hPoly γ s r

private theorem isFiniteSaturatedEnvelope_stageEnv {X : Type*} [MetricSpace X] {o : X}
    {C : Set (VisualBoundary X)} {P : Polyhedral2Model o C} {τ : C → P.SigmaMod}
    (hPoly : MCF26FiniteShapePolyhedralInput o P τ)
    (s : P.SigmaMod) {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < Real.pi) :
    P.IsFiniteSaturatedEnvelope (stageEnv hPoly s r) := by
  letI : Finite hPoly.GalleryType := hPoly.galleryType_finite
  letI : Fintype hPoly.GalleryType := Fintype.ofFinite hPoly.GalleryType
  exact isFiniteSaturatedEnvelope_biUnion Finset.univ (fun γ => atomEnv hPoly γ s r)
    fun γ _ => isFiniteSaturatedEnvelope_atomEnv hPoly γ s hr_pos hr_lt

private theorem mem_stageEnv_of_vertex_free {X : Type*} [MetricSpace X] {o : X}
    {C : Set (VisualBoundary X)} {P : Polyhedral2Model o C} {τ : C → P.SigmaMod}
    (hPoly : MCF26FiniteShapePolyhedralInput o P τ)
    {w q : C} {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < Real.pi)
    (hqv : q.1 ∉ P.vertices) (hdist : titsDist o w.1 q.1 = ENNReal.ofReal r)
    (hnovert : ¬ HasStrictInternalVertex o P w.1 q.1) :
    τ q ∈ stageEnv hPoly (τ w) r := by
  letI : Finite hPoly.GalleryType := hPoly.galleryType_finite
  letI : Fintype hPoly.GalleryType := Fintype.ofFinite hPoly.GalleryType
  have hpos : 0 < titsDist o w.1 q.1 := by rw [hdist]; exact ENNReal.ofReal_pos.mpr hr_pos
  have hlt : titsDist o w.1 q.1 < ENNReal.ofReal Real.pi := by
    rw [hdist]; exact (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).mpr hr_lt
  obtain ⟨γ, hmatch⟩ := hPoly.vertex_free_develop w q hpos hlt hnovert
  have hatom : τ q ∈ atomEnv hPoly γ (τ w) r := by
    unfold atomEnv
    simp only [Set.mem_ofPred_eq]
    cases hτq : τ q with
    | inl u =>
      exact absurd ((hPoly.tau_compat.1 q).mp hτq) hqv
    | inr z =>
      cases z with
      | inl et =>
        rcases et with ⟨e, t⟩
        rw [hτq] at hmatch
        obtain ⟨u, hu_proj, hu_dist⟩ := hmatch
        have hsd_nonneg : 0 ≤ sphereAngleDist (hPoly.devStart γ (τ w))
            (greatCirclePt (hPoly.devEdgeStart γ e) (hPoly.devEdgeDir γ e)
              (hPoly.devEdge_orth γ e) u.1) := Real.arccos_nonneg _
        have hsd_eq : sphereAngleDist (hPoly.devStart γ (τ w))
            (greatCirclePt (hPoly.devEdgeStart γ e) (hPoly.devEdgeDir γ e)
              (hPoly.devEdge_orth γ e) u.1) = r := by
          have h := congrArg ENNReal.toReal (hu_dist.symm.trans hdist)
          rwa [ENNReal.toReal_ofReal hsd_nonneg, ENNReal.toReal_ofReal hr_pos.le] at h
        exact ⟨u, hu_proj,
          (sphereAngleDist_eq_iff_mem_sphericalCircle _ _ hr_pos.le hr_lt.le).mp hsd_eq⟩
      | inr jp =>
        rcases jp with ⟨j, p⟩
        rw [hτq] at hmatch
        obtain ⟨u, hu_proj, hu_dist⟩ := hmatch
        have hsd_nonneg : 0 ≤ sphereAngleDist (hPoly.devStart γ (τ w)) u.1 := Real.arccos_nonneg _
        have hsd_eq : sphereAngleDist (hPoly.devStart γ (τ w)) u.1 = r := by
          have h := congrArg ENNReal.toReal (hu_dist.symm.trans hdist)
          rwa [ENNReal.toReal_ofReal hsd_nonneg, ENNReal.toReal_ofReal hr_pos.le] at h
        exact ⟨u, hu_proj,
          (sphereAngleDist_eq_iff_mem_sphericalCircle _ _ hr_pos.le hr_lt.le).mp hsd_eq⟩
  refine Or.inr (Set.mem_iUnion.mpr ⟨γ, Set.mem_iUnion.mpr ⟨Finset.mem_univ γ, hatom⟩⟩)

private theorem finite_inter_fullChartwiseCircle {X : Type*} [MetricSpace X] {o : X}
    {C : Set (VisualBoundary X)} (P : Polyhedral2Model o C) (j : Fin P.numPolys)
    (a₁ a₂ : Sphere2) (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁ ∧ r₁ < Real.pi) (hr₂ : 0 < r₂ ∧ r₂ < Real.pi)
    (hne : P.fullChartwiseCircle j a₁ r₁ ≠ P.fullChartwiseCircle j a₂ r₂) :
    (P.fullChartwiseCircle j a₁ r₁ ∩ P.fullChartwiseCircle j a₂ r₂).Finite := by
  haveI : Finite (P.polyAut j) := P.polyAut_finite j
  let rotSphere : P.polyAut j → Sphere2 := fun α =>
    ⟨α.1 a₂.1, by simp⟩
  have hrot_ne : ∀ α : P.polyAut j,
      sphericalCircle a₁ r₁ ≠ sphericalCircle (rotSphere α) r₂ := by
    intro α heq
    apply hne
    ext p
    simp only [Polyhedral2Model.fullChartwiseCircle, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, rfl, hu⟩
      rw [heq] at hu
      let u' : P.polyInterior j :=
        ⟨⟨α⁻¹.1 u.1.1, by simp⟩, P.polyAut_preserves j α⁻¹ u.1 u.2⟩
      have hproj : P.polyProj j u' = P.polyProj j u :=
        Quotient.sound ⟨α, by simp [u']⟩
      have hcirc : u'.1 ∈ sphericalCircle a₂ r₂ := by
        change @inner ℝ _ _ a₂.1 (α⁻¹.1 u.1.1) = Real.cos r₂
        have hinner : @inner ℝ _ _ (α.1 a₂.1) (α.1 (α⁻¹.1 u.1.1)) =
            @inner ℝ _ _ a₂.1 (α⁻¹.1 u.1.1) :=
          LinearIsometryEquiv.inner_map_map α.1 a₂.1 (α⁻¹.1 u.1.1)
        rw [← hinner]
        have happ : α.1 (α⁻¹.1 u.1.1) = u.1.1 := by simp
        rw [happ]
        exact hu
      exact ⟨u', hproj, hcirc⟩
    · rintro ⟨v, rfl, hv⟩
      let v' : P.polyInterior j :=
        ⟨⟨α.1 v.1.1, by simp⟩, P.polyAut_preserves j α v.1 v.2⟩
      have hproj : P.polyProj j v' = P.polyProj j v :=
        Quotient.sound ⟨α⁻¹, by simp [v']⟩
      have hcirc : v'.1 ∈ sphericalCircle a₁ r₁ := by
        rw [heq]
        change @inner ℝ _ _ (α.1 a₂.1) (α.1 v.1.1) = Real.cos r₂
        rw [LinearIsometryEquiv.inner_map_map]
        exact hv
      exact ⟨v', hproj, hcirc⟩
  let U : Set Sphere2 :=
    ⋃ α : P.polyAut j, (sphericalCircle a₁ r₁ ∩ sphericalCircle (rotSphere α) r₂)
  have hU_fin : U.Finite :=
    Set.finite_iUnion fun α => finite_inter_sphericalCircle a₁ (rotSphere α) r₁ r₂ hr₁ hr₂ (hrot_ne α)
  have hUI_fin : (U ∩ P.polyInterior j).Finite := hU_fin.subset Set.inter_subset_left
  refine (hUI_fin.dependent_image fun v hv => P.polyProj j ⟨v, hv.2⟩).subset ?_
  rintro p ⟨⟨u₁, rfl, hu₁⟩, ⟨u₂, hu₂_eq, hu₂⟩⟩
  obtain ⟨α, hα⟩ := Quotient.exact hu₂_eq
  have hu₁_rot : u₁.1 ∈ sphericalCircle (rotSphere α) r₂ := by
    change @inner ℝ _ _ (α.1 a₂.1) u₁.1.1 = Real.cos r₂
    rw [← hα, LinearIsometryEquiv.inner_map_map]
    exact hu₂
  have hu₁_mem : u₁.1 ∈ U ∩ P.polyInterior j :=
    ⟨Set.mem_iUnion.mpr ⟨α, ⟨hu₁, hu₁_rot⟩⟩, u₁.2⟩
  exact ⟨u₁.1, hu₁_mem, rfl⟩

/-- **Theorem 1.3(3)(d) & Proposition 4.5(1)–(3)** (Broken-development circle envelope,
finite-witness criterion, AND finite angular distance spectrum in finite-shape 2-dimensional
spherical polyhedral components, version 1). -/
theorem theorem_1_3_part3d_and_prop_4_5_proved
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    (ρ : H →* (X ≃ᵢ X)) (o : X) (μ : SymmetricFinSuppGenProb H)
    (rwData : STA26RandomWalkData ρ o μ)
    (P : Polyhedral2Model o rwData.C) (τ : rwData.C → P.SigmaMod)
    (hPoly : MCF26FiniteShapePolyhedralInput o P τ)
    (hBH99 : BH99TitsCAT1Input o)
    (M : Set (VisualBoundary X)) (hM_ne : M.Nonempty) (hM_sub : M ⊆ topSupport o rwData.nu)
    (θ_M : ℝ) (hθ_lo : Real.arccos (-1 / 3) ≤ θ_M) (hθ_hi : θ_M < Real.pi)
    (hθ_const : ∀ q ∈ M,
      letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
      letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
      rwData.nu { x ∈ topSupport o rwData.nu | angDist o q x ≠ θ_M } = 0) :
    (∀ x : rwData.C, ∃ E : Set P.SigmaMod,
      P.IsFiniteSaturatedEnvelope E ∧
      ∀ q : rwData.C, titsDist o x.1 q.1 = ENNReal.ofReal θ_M → τ q ∈ E) ∧
    (∀ q ∈ M, ∃ E : Set P.SigmaMod,
      P.IsFiniteSaturatedEnvelope E ∧
      let S_q : Set (VisualBoundary X) :=
        { x ∈ topSupport o rwData.nu | titsDist o q x = ENNReal.ofReal θ_M }
      rwData.nu (topSupport o rwData.nu \ S_q) = 0 ∧
      ∀ x (hx : x ∈ S_q), τ ⟨x, rwData.hS_sub_C hx.1⟩ ∈ E) ∧
    (∀ (env : M → Set P.SigmaMod),
      (∀ q : M, P.IsFiniteSaturatedEnvelope (env q) ∧
        ∀ x : rwData.C, titsDist o q.1 x.1 = ENNReal.ofReal θ_M → τ x ∈ env q) →
      (∀ e : Fin P.numEdges, ¬ ∀ q : M, ∀ t : P.EdgeStratum e,
        Sum.inr (Sum.inl ⟨e, t⟩) ∈ env q) →
      (∀ (j : Fin P.numPolys) (a : Sphere2) (r : ℝ), 0 < r → r < Real.pi →
        (P.fullChartwiseCircle j a r).Infinite →
        ¬ ∀ q : M, ∀ p ∈ P.fullChartwiseCircle j a r, Sum.inr (Sum.inr ⟨j, p⟩) ∈ env q) →
      ∃ (N : ℕ) (qs : Fin N → M),
        (⋂ i : Fin N, env (qs i)).Finite ∧
        ∃ S' : Set (VisualBoundary X), ∃ hS'_sub : S' ⊆ topSupport o rwData.nu,
          rwData.nu (topSupport o rwData.nu \ S') = 0 ∧
          (Set.range (fun x : S' => τ ⟨x.1, rwData.hS_sub_C (hS'_sub x.2)⟩)).Finite ∧
          ({ a : ℝ | ∃ x ∈ S', ∃ z ∈ S', angDist o x z = a }).Finite) := by
  have hθ_pos : 0 < θ_M := lt_of_lt_of_le (Real.arccos_pos.mpr (by norm_num)) hθ_lo
  have hpart1 : ∀ x : rwData.C, ∃ E : Set P.SigmaMod,
      P.IsFiniteSaturatedEnvelope E ∧
      ∀ q : rwData.C, titsDist o x.1 q.1 = ENNReal.ofReal θ_M → τ q ∈ E := by
    intro x
    let Ax : Set ℝ≥0∞ :=
      { a : ℝ≥0∞ | a < ENNReal.ofReal θ_M ∧ 0 < a ∧ ∃ v ∈ P.vertices, titsDist o x.1 v = a }
    have hAx_fin : Ax.Finite := by
      refine (hPoly.finite_vertex_dists x.1 x.2).subset ?_
      rintro a ⟨ha_lt, _, hv⟩
      exact ⟨lt_trans ha_lt ((ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).mpr hθ_hi), hv⟩
    let E : Set P.SigmaMod :=
      stageEnv hPoly (τ x) θ_M ∪
        ({Sum.inl ()} ∪ ⋃ a ∈ hAx_fin.toFinset, stageEnv hPoly (Sum.inl ()) (θ_M - a.toReal))
    have hE_env : P.IsFiniteSaturatedEnvelope E := by
      refine isFiniteSaturatedEnvelope_union
        (isFiniteSaturatedEnvelope_stageEnv hPoly (τ x) hθ_pos hθ_hi)
        (isFiniteSaturatedEnvelope_biUnion hAx_fin.toFinset
          (fun a => stageEnv hPoly (Sum.inl ()) (θ_M - a.toReal)) fun a ha => ?_)
      obtain ⟨ha_lt, ha_pos, _⟩ := hAx_fin.mem_toFinset.mp ha
      have ha_top : a ≠ ⊤ := ne_top_of_lt ha_lt
      have ha_real_pos : 0 < a.toReal := ENNReal.toReal_pos ha_pos.ne' ha_top
      have ha_real_lt : a.toReal < θ_M := by
        have h1 := (ENNReal.toReal_lt_toReal ha_top ENNReal.ofReal_ne_top).mpr ha_lt
        rwa [ENNReal.toReal_ofReal hθ_pos.le] at h1
      exact isFiniteSaturatedEnvelope_stageEnv hPoly (Sum.inl ())
        (by linarith) (by linarith)
    refine ⟨E, hE_env, ?_⟩
    intro q hq_dist
    by_cases hqv : q.1 ∈ P.vertices
    · rw [(hPoly.tau_compat.1 q).mpr hqv]
      exact hE_env.1
    · have hxq_pos : 0 < titsDist o x.1 q.1 := by
        rw [hq_dist]; exact ENNReal.ofReal_pos.mpr hθ_pos
      have hxq_lt : titsDist o x.1 q.1 < ENNReal.ofReal Real.pi := by
        rw [hq_dist]; exact (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).mpr hθ_hi
      obtain ⟨m, _, vs, hvs_vert, hdecomp⟩ := hPoly.vertex_decomposition x q hxq_pos hxq_lt
      let pt : Fin (m + 2) → rwData.C := fun k =>
        if h0 : k.1 = 0 then x
        else if hm : k.1 ≤ m then vs ⟨k.1 - 1, by omega⟩
        else q
      have hseg : ∀ i : Fin (m + 1),
          0 < titsDist o (pt i.castSucc).1 (pt i.succ).1 ∧
          ¬ HasStrictInternalVertex o P (pt i.castSucc).1 (pt i.succ).1 := hdecomp.1
      have hsum : titsDist o x.1 q.1 =
          ∑ i : Fin (m + 1), titsDist o (pt i.castSucc).1 (pt i.succ).1 := hdecomp.2
      cases m with
      | zero =>
        have hpt0 : pt (0 : Fin 1).castSucc = x := rfl
        have hpt1 : pt (0 : Fin 1).succ = q := rfl
        have hnovert : ¬ HasStrictInternalVertex o P x.1 q.1 := by
          have h := (hseg 0).2
          rwa [hpt0, hpt1] at h
        exact Or.inl (mem_stageEnv_of_vertex_free hPoly hθ_pos hθ_hi hqv hq_dist hnovert)
      | succ k =>
        let w : rwData.C := vs ⟨k, Nat.lt_succ_self k⟩
        have hw_vert : w.1 ∈ P.vertices := hvs_vert ⟨k, Nat.lt_succ_self k⟩
        have hpt_zero : pt ⟨0, by omega⟩ = x := rfl
        have hpt_last_cast : pt (Fin.last (k + 1)).castSucc = w := by
          have hne0 : ¬ ((Fin.last (k + 1)).castSucc).1 = 0 := by
            change ¬ (k + 1 = 0); omega
          have hlem : ((Fin.last (k + 1)).castSucc).1 ≤ k + 1 := le_rfl
          simp only [pt, dif_neg hne0, dif_pos hlem]
          rfl
        have hpt_last_succ : pt (Fin.last (k + 1)).succ = q := by
          have hne0 : ¬ ((Fin.last (k + 1)).succ).1 = 0 := by
            change ¬ (k + 2 = 0); omega
          have hlem : ¬ ((Fin.last (k + 1)).succ).1 ≤ k + 1 := by
            change ¬ (k + 2 ≤ k + 1); omega
          simp only [pt, dif_neg hne0, dif_neg hlem]
        have hwq_pos : 0 < titsDist o w.1 q.1 := by
          have h := (hseg (Fin.last (k + 1))).1
          rwa [hpt_last_cast, hpt_last_succ] at h
        have hwq_novert : ¬ HasStrictInternalVertex o P w.1 q.1 := by
          have h := (hseg (Fin.last (k + 1))).2
          rwa [hpt_last_cast, hpt_last_succ] at h
        let S_prev : ℝ≥0∞ :=
          ∑ j : Fin (k + 1), titsDist o (pt ⟨j.1, by omega⟩).1 (pt ⟨j.1 + 1, by omega⟩).1
        have hsum_split : titsDist o x.1 q.1 = S_prev + titsDist o w.1 q.1 := by
          rw [hsum, Fin.sum_univ_castSucc, hpt_last_cast, hpt_last_succ]
          rfl
        have hS_prev_lt : S_prev < ENNReal.ofReal Real.pi :=
          lt_of_le_of_lt le_self_add (hsum_split ▸ hxq_lt)
        have hxw_le : titsDist o x.1 w.1 ≤ S_prev := by
          have h := titsDist_le_partial_sum hBH99 (fun j => (pt j).1) (k + 1) (by omega) hS_prev_lt
          have hpt_m : pt ⟨k + 1, by omega⟩ = w := hpt_last_cast
          rwa [hpt_zero, hpt_m] at h
        have hadd_le : titsDist o x.1 w.1 + titsDist o w.1 q.1 ≤ titsDist o x.1 q.1 := by
          rw [hsum_split]
          exact add_le_add_left hxw_le _
        have hadd_lt_pi : titsDist o x.1 w.1 + titsDist o w.1 q.1 < ENNReal.ofReal Real.pi :=
          lt_of_le_of_lt hadd_le hxq_lt
        have hxq_le : titsDist o x.1 q.1 ≤ titsDist o x.1 w.1 + titsDist o w.1 q.1 :=
          titsDist_triangle_of_add_lt_pi hBH99 hadd_lt_pi
        have hadd_eq : titsDist o x.1 w.1 + titsDist o w.1 q.1 = ENNReal.ofReal θ_M := by
          rw [← hq_dist]
          exact le_antisymm hadd_le hxq_le
        let a : ℝ≥0∞ := titsDist o x.1 w.1
        have ha_top : a ≠ ⊤ := ne_top_of_lt (lt_of_le_of_lt le_self_add hadd_lt_pi)
        have hwq_top : titsDist o w.1 q.1 ≠ ⊤ :=
          ne_top_of_lt (lt_of_le_of_lt le_add_self hadd_lt_pi)
        have hS_prev_top : S_prev ≠ ⊤ := ne_top_of_lt hS_prev_lt
        have hS_prev_pos : 0 < S_prev := by
          have h0_pos : 0 < titsDist o (pt (0 : Fin (k + 2)).castSucc).1
              (pt (0 : Fin (k + 2)).succ).1 := (hseg 0).1
          refine lt_of_lt_of_le h0_pos ?_
          exact Finset.single_le_sum (f := fun j : Fin (k + 1) =>
            titsDist o (pt ⟨j.1, by omega⟩).1 (pt ⟨j.1 + 1, by omega⟩).1)
            (fun _ _ => zero_le) (Finset.mem_univ (0 : Fin (k + 1)))
        have ha_real_eq_S : a.toReal = S_prev.toReal := by
          have h1 : a + titsDist o w.1 q.1 = S_prev + titsDist o w.1 q.1 := by
            rw [hadd_eq, ← hq_dist, hsum_split]
          have h2 := congrArg ENNReal.toReal h1
          rw [ENNReal.toReal_add ha_top hwq_top, ENNReal.toReal_add hS_prev_top hwq_top] at h2
          linarith
        have ha_real_pos : 0 < a.toReal := by
          rw [ha_real_eq_S]
          exact ENNReal.toReal_pos hS_prev_pos.ne' hS_prev_top
        have ha_pos : 0 < a := (ENNReal.toReal_pos_iff.mp ha_real_pos).1
        have hwq_real_pos : 0 < (titsDist o w.1 q.1).toReal :=
          ENNReal.toReal_pos hwq_pos.ne' hwq_top
        have hreal_sum : a.toReal + (titsDist o w.1 q.1).toReal = θ_M := by
          have h := congrArg ENNReal.toReal hadd_eq
          rwa [ENNReal.toReal_add ha_top hwq_top, ENNReal.toReal_ofReal hθ_pos.le] at h
        have ha_lt_θ : a < ENNReal.ofReal θ_M := by
          rw [← ENNReal.ofReal_toReal ha_top]
          exact (ENNReal.ofReal_lt_ofReal_iff hθ_pos).mpr (by linarith)
        have ha_mem : a ∈ hAx_fin.toFinset :=
          hAx_fin.mem_toFinset.mpr ⟨ha_lt_θ, ha_pos, w.1, hw_vert, rfl⟩
        have hwq_dist : titsDist o w.1 q.1 = ENNReal.ofReal (θ_M - a.toReal) := by
          have hwq_real : (titsDist o w.1 q.1).toReal = θ_M - a.toReal := by linarith
          rw [← hwq_real, ENNReal.ofReal_toReal hwq_top]
        have hτw : τ w = Sum.inl () := (hPoly.tau_compat.1 w).mpr hw_vert
        have hmem_stage : τ q ∈ stageEnv hPoly (Sum.inl ()) (θ_M - a.toReal) := by
          rw [← hτw]
          exact mem_stageEnv_of_vertex_free hPoly (by linarith) (by linarith)
            hqv hwq_dist hwq_novert
        exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha_mem, hmem_stage⟩⟩))
  have hpart2 : ∀ q ∈ M, ∃ E : Set P.SigmaMod,
      P.IsFiniteSaturatedEnvelope E ∧
      let S_q : Set (VisualBoundary X) :=
        { x ∈ topSupport o rwData.nu | titsDist o q x = ENNReal.ofReal θ_M }
      rwData.nu (topSupport o rwData.nu \ S_q) = 0 ∧
      ∀ x (hx : x ∈ S_q), τ ⟨x, rwData.hS_sub_C hx.1⟩ ∈ E := by
    intro q hq
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
    letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
    obtain ⟨E, hE_env, hE_mem⟩ := hpart1 ⟨q, rwData.hS_sub_C (hM_sub hq)⟩
    refine ⟨E, hE_env, ?_, fun x hx => hE_mem ⟨x, rwData.hS_sub_C hx.1⟩ hx.2⟩
    refine measure_mono_null ?_ (hθ_const q hq)
    rintro x ⟨hxS, hxnot⟩
    refine ⟨hxS, fun hang => hxnot ⟨hxS, ?_⟩⟩
    rw [hBH99.titsDist_eq_angDist_of_lt_pi q x (hang ▸ hθ_hi), hang]
  refine ⟨hpart1, hpart2, ?_⟩
  intro env henv hedge_wit hcirc_wit
  let q₀ : M := ⟨hM_ne.some, hM_ne.some_mem⟩
  let circs₀ : Fin P.numPolys → Finset (Sphere2 × ℝ) :=
    fun j => ((henv q₀).1.2.2 j).choose
  let pts₀ : ∀ j : Fin P.numPolys, Finset (P.PolyStratum j) :=
    fun j => ((henv q₀).1.2.2 j).choose_spec.choose
  have hcircs₀_bounds : ∀ (j : Fin P.numPolys) (ar : Sphere2 × ℝ),
      ar ∈ circs₀ j → 0 < ar.2 ∧ ar.2 < Real.pi :=
    fun j => ((henv q₀).1.2.2 j).choose_spec.choose_spec.1
  have hpoly₀_eq : ∀ j : Fin P.numPolys,
      { p : P.PolyStratum j | Sum.inr (Sum.inr ⟨j, p⟩) ∈ env q₀ } =
        (⋃ ar ∈ circs₀ j, P.fullChartwiseCircle j ar.1 ar.2) ∪
          (pts₀ j : Set (P.PolyStratum j)) :=
    fun j => ((henv q₀).1.2.2 j).choose_spec.choose_spec.2
  have hedge_ex : ∀ e : Fin P.numEdges,
      ∃ qe : M, { t : P.EdgeStratum e | Sum.inr (Sum.inl ⟨e, t⟩) ∈ env qe }.Finite := by
    intro e
    obtain ⟨qe, hqe⟩ := not_forall.mp (hedge_wit e)
    rcases (henv qe).1.2.1 e with hfin | huniv
    · exact ⟨qe, hfin⟩
    · exact (hqe huniv).elim
  let qEdge : Fin P.numEdges → M := fun e => (hedge_ex e).choose
  have hqEdge_fin : ∀ e : Fin P.numEdges,
      { t : P.EdgeStratum e | Sum.inr (Sum.inl ⟨e, t⟩) ∈ env (qEdge e) }.Finite :=
    fun e => (hedge_ex e).choose_spec
  have hcirc_ex : ∀ (j : Fin P.numPolys) (ar : { ar : Sphere2 × ℝ // ar ∈ circs₀ j }),
      ∃ qj : M,
        (P.fullChartwiseCircle j ar.1.1 ar.1.2 ∩
          { p : P.PolyStratum j | Sum.inr (Sum.inr ⟨j, p⟩) ∈ env qj }).Finite := by
    intro j ar
    by_cases hinf : (P.fullChartwiseCircle j ar.1.1 ar.1.2).Infinite
    · have hb := hcircs₀_bounds j ar.1 ar.2
      have hw := hcirc_wit j ar.1.1 ar.1.2 hb.1 hb.2 hinf
      obtain ⟨qj, hqj⟩ := not_forall.mp hw
      obtain ⟨p₀, hp₀⟩ := not_forall.mp hqj
      rw [not_imp] at hp₀
      obtain ⟨hp₀_mem, hp₀_not_env⟩ := hp₀
      obtain ⟨circs', pts', hc'_bounds, hpoly'_eq⟩ := (henv qj).1.2.2 j
      refine ⟨qj, ?_⟩
      rw [hpoly'_eq]
      have hsub : P.fullChartwiseCircle j ar.1.1 ar.1.2 ∩
          ((⋃ ar' ∈ circs', P.fullChartwiseCircle j ar'.1 ar'.2) ∪
            (pts' : Set (P.PolyStratum j))) ⊆
          (pts' : Set (P.PolyStratum j)) ∪
            ⋃ ar' : { ar' : Sphere2 × ℝ // ar' ∈ circs' },
              (P.fullChartwiseCircle j ar.1.1 ar.1.2 ∩
                P.fullChartwiseCircle j ar'.1.1 ar'.1.2) := by
        rintro p ⟨hpL, hpR⟩
        rcases hpR with hp_circ | hp_pt
        · simp only [Set.mem_iUnion] at hp_circ
          obtain ⟨ar', har', hp_ar'⟩ := hp_circ
          exact Or.inr (Set.mem_iUnion.mpr ⟨⟨ar', har'⟩, ⟨hpL, hp_ar'⟩⟩)
        · exact Or.inl hp_pt
      haveI : Finite { ar' : Sphere2 × ℝ // ar' ∈ circs' } := circs'.finite_toSet.to_subtype
      refine ((pts'.finite_toSet).union (Set.finite_iUnion fun ar' => ?_)).subset hsub
      have hne_circ : P.fullChartwiseCircle j ar.1.1 ar.1.2 ≠
          P.fullChartwiseCircle j ar'.1.1 ar'.1.2 := by
        intro heq
        apply hp₀_not_env
        have hp₀_in : p₀ ∈ { p : P.PolyStratum j | Sum.inr (Sum.inr ⟨j, p⟩) ∈ env qj } := by
          rw [hpoly'_eq]
          refine Or.inl (Set.mem_iUnion.mpr ⟨ar'.1, Set.mem_iUnion.mpr ⟨ar'.2, ?_⟩⟩)
          rwa [← heq]
        exact hp₀_in
      exact finite_inter_fullChartwiseCircle P j ar.1.1 ar'.1.1 ar.1.2 ar'.1.2
        hb (hc'_bounds ar'.1 ar'.2) hne_circ
    · exact ⟨q₀, (Set.not_infinite.mp hinf).subset Set.inter_subset_left⟩
  let qCirc : ∀ j : Fin P.numPolys, { ar : Sphere2 × ℝ // ar ∈ circs₀ j } → M :=
    fun j ar => (hcirc_ex j ar).choose
  have hqCirc_fin : ∀ (j : Fin P.numPolys) (ar : { ar : Sphere2 × ℝ // ar ∈ circs₀ j }),
      (P.fullChartwiseCircle j ar.1.1 ar.1.2 ∩
        { p : P.PolyStratum j | Sum.inr (Sum.inr ⟨j, p⟩) ∈ env (qCirc j ar) }).Finite :=
    fun j ar => (hcirc_ex j ar).choose_spec
  let Idx : Type :=
    Unit ⊕ Fin P.numEdges ⊕ (Σ j : Fin P.numPolys, { ar : Sphere2 × ℝ // ar ∈ circs₀ j })
  haveI : ∀ j : Fin P.numPolys, Finite { ar : Sphere2 × ℝ // ar ∈ circs₀ j } :=
    fun j => (circs₀ j).finite_toSet.to_subtype
  letI : Fintype Idx := Fintype.ofFinite Idx
  let N : ℕ := Fintype.card Idx
  let eIdx : Fin N ≃ Idx := (Fintype.equivFin Idx).symm
  let qOfIdx : Idx → M := fun idx =>
    match idx with
    | Sum.inl () => q₀
    | Sum.inr (Sum.inl e) => qEdge e
    | Sum.inr (Sum.inr ⟨j, ar⟩) => qCirc j ar
  let qs : Fin N → M := fun i => qOfIdx (eIdx i)
  let F : Set P.SigmaMod := ⋂ i : Fin N, env (qs i)
  have hF_sub : ∀ idx : Idx, F ⊆ env (qOfIdx idx) := by
    intro idx z hz
    have hi := (Set.mem_iInter.mp hz) (eIdx.symm idx)
    simpa only [qs, Equiv.apply_symm_apply] using hi
  have hF_fin : F.Finite := by
    let Fe : ∀ e : Fin P.numEdges, Set (P.EdgeStratum e) :=
      fun e => { t | Sum.inr (Sum.inl ⟨e, t⟩) ∈ F }
    let Fp : ∀ j : Fin P.numPolys, Set (P.PolyStratum j) :=
      fun j => { p | Sum.inr (Sum.inr ⟨j, p⟩) ∈ F }
    have hFe_fin : ∀ e : Fin P.numEdges, (Fe e).Finite := fun e =>
      (hqEdge_fin e).subset fun t ht => hF_sub (Sum.inr (Sum.inl e)) ht
    have hFp_fin : ∀ j : Fin P.numPolys, (Fp j).Finite := by
      intro j
      have hsub : Fp j ⊆ (pts₀ j : Set (P.PolyStratum j)) ∪
          ⋃ ar : { ar : Sphere2 × ℝ // ar ∈ circs₀ j },
            (P.fullChartwiseCircle j ar.1.1 ar.1.2 ∩
              { p : P.PolyStratum j | Sum.inr (Sum.inr ⟨j, p⟩) ∈ env (qCirc j ar) }) := by
        intro p hp
        have hp₀ : p ∈ { p' : P.PolyStratum j | Sum.inr (Sum.inr ⟨j, p'⟩) ∈ env q₀ } :=
          hF_sub (Sum.inl ()) hp
        rw [hpoly₀_eq j] at hp₀
        rcases hp₀ with hp_circ | hp_pt
        · simp only [Set.mem_iUnion] at hp_circ
          obtain ⟨ar, har, hp_ar⟩ := hp_circ
          refine Or.inr (Set.mem_iUnion.mpr ⟨⟨ar, har⟩, ⟨hp_ar, ?_⟩⟩)
          exact hF_sub (Sum.inr (Sum.inr ⟨j, ⟨ar, har⟩⟩)) hp
        · exact Or.inl hp_pt
      exact ((pts₀ j).finite_toSet.union
        (Set.finite_iUnion fun ar => hqCirc_fin j ar)).subset hsub
    have hF_cover : F ⊆ ({Sum.inl ()} : Set P.SigmaMod) ∪
        (⋃ e : Fin P.numEdges, (fun t => Sum.inr (Sum.inl ⟨e, t⟩)) '' Fe e) ∪
        (⋃ j : Fin P.numPolys, (fun p => Sum.inr (Sum.inr ⟨j, p⟩)) '' Fp j) := by
      intro z hz
      cases z with
      | inl u =>
        cases u
        exact Or.inl (Or.inl (Set.mem_singleton _))
      | inr s =>
        cases s with
        | inl et =>
          exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨et.1, ⟨et.2, hz, rfl⟩⟩))
        | inr jp =>
          exact Or.inr (Set.mem_iUnion.mpr ⟨jp.1, ⟨jp.2, hz, rfl⟩⟩)
    exact (((Set.finite_singleton (Sum.inl () : P.SigmaMod)).union
      (Set.finite_iUnion fun e => (hFe_fin e).image _)).union
      (Set.finite_iUnion fun j => (hFp_fin j).image _)).subset hF_cover
  refine ⟨N, qs, hF_fin, ?_⟩
  let S' : Set (VisualBoundary X) :=
    { x ∈ topSupport o rwData.nu | ∀ i : Fin N, titsDist o (qs i).1 x = ENNReal.ofReal θ_M }
  have hS'_sub : S' ⊆ topSupport o rwData.nu := fun _ hx => hx.1
  refine ⟨S', hS'_sub, ?_, ?_, ?_⟩
  · letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
    letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
    have hcover : topSupport o rwData.nu \ S' ⊆
        ⋃ i : Fin N, { x ∈ topSupport o rwData.nu | angDist o (qs i).1 x ≠ θ_M } := by
      rintro x ⟨hxS, hxnot⟩
      have hnotall : ¬ ∀ i : Fin N, titsDist o (qs i).1 x = ENNReal.ofReal θ_M :=
        fun hall => hxnot ⟨hxS, hall⟩
      obtain ⟨i, hi⟩ := not_forall.mp hnotall
      refine Set.mem_iUnion.mpr ⟨i, ⟨hxS, fun hang => hi ?_⟩⟩
      rw [hBH99.titsDist_eq_angDist_of_lt_pi (qs i).1 x (hang ▸ hθ_hi), hang]
    exact measure_mono_null hcover
      (measure_iUnion_null fun i => hθ_const (qs i).1 (qs i).2)
  · have hτ_in_F : ∀ (x : VisualBoundary X) (hx : x ∈ S'),
        τ ⟨x, rwData.hS_sub_C (hS'_sub hx)⟩ ∈ F := by
      intro x hx
      exact Set.mem_iInter.mpr fun i =>
        (henv (qs i)).2 ⟨x, rwData.hS_sub_C hx.1⟩ (hx.2 i)
    refine hF_fin.subset ?_
    rintro _ ⟨x, rfl⟩
    exact hτ_in_F x.1 x.2
  · have hτ_in_F : ∀ (x : VisualBoundary X) (hx : x ∈ S'),
        τ ⟨x, rwData.hS_sub_C (hS'_sub hx)⟩ ∈ F := by
      intro x hx
      exact Set.mem_iInter.mpr fun i =>
        (henv (qs i)).2 ⟨x, rwData.hS_sub_C hx.1⟩ (hx.2 i)
    let F₀ : Set P.SigmaMod := insert (Sum.inl ()) F
    have hF₀_fin : F₀.Finite := hF_fin.insert (Sum.inl ())
    haveI : Finite F₀ := hF₀_fin.to_subtype
    haveI : Finite hPoly.GalleryType := hPoly.galleryType_finite
    -- For each triple `(γ, s₁, s₂)` with `s₁, s₂ ∈ F₀`, the set of possible vertex-free
    -- developed spherical distances is proved finite directly from `edgeReflectionSetoid` (≤ 2
    -- lifts) and `P.polyAut_finite` (finite polygon automorphism group).
    let segDistsRaw : hPoly.GalleryType → P.SigmaMod → P.SigmaMod → Set ℝ := fun γ s₁ s₂ =>
      match s₂ with
      | Sum.inl () => { sphereAngleDist (hPoly.devStart γ s₁) (hPoly.devVertEnd γ) }
      | Sum.inr (Sum.inl ⟨e, t⟩) =>
          { d : ℝ | ∃ u : Set.Ioo (0 : ℝ) (P.edgeLen e), P.edgeProj e u = t ∧
              d = sphereAngleDist (hPoly.devStart γ s₁)
                (greatCirclePt (hPoly.devEdgeStart γ e) (hPoly.devEdgeDir γ e)
                  (hPoly.devEdge_orth γ e) u.1) }
      | Sum.inr (Sum.inr ⟨j, p⟩) =>
          { d : ℝ | ∃ u : P.polyInterior j, P.polyProj j u = p ∧
              d = sphereAngleDist (hPoly.devStart γ s₁) u.1 }
    let segDists : hPoly.GalleryType × F₀ × F₀ → Set ℝ := fun ⟨γ, s₁, s₂⟩ =>
      segDistsRaw γ s₁.1 s₂.1
    have hsegDists_fin : ∀ idx : hPoly.GalleryType × F₀ × F₀, (segDists idx).Finite := by
      rintro ⟨γ, s₁, ⟨s₂, hs₂⟩⟩
      dsimp only [segDists, segDistsRaw]
      cases s₂ with
      | inl u => exact Set.finite_singleton _
      | inr z =>
        cases z with
        | inl et =>
          rcases et with ⟨e, t⟩
          obtain ⟨u₀, hu₀⟩ := Quotient.exists_rep t
          let u₁ : Set.Ioo (0 : ℝ) (P.edgeLen e) :=
            ⟨P.edgeLen e - u₀.1, by linarith [u₀.2.2], by linarith [u₀.2.1]⟩
          refine ((Set.finite_singleton
            (sphereAngleDist (hPoly.devStart γ s₁.1)
              (greatCirclePt (hPoly.devEdgeStart γ e) (hPoly.devEdgeDir γ e)
                (hPoly.devEdge_orth γ e) u₁.1))).insert
            (sphereAngleDist (hPoly.devStart γ s₁.1)
              (greatCirclePt (hPoly.devEdgeStart γ e) (hPoly.devEdgeDir γ e)
                (hPoly.devEdge_orth γ e) u₀.1))).subset ?_
          rintro d ⟨u, hu_proj, rfl⟩
          have hrel : (edgeReflectionSetoid (P.edgeLen e)).r u u₀ :=
            Quotient.exact (hu_proj.trans hu₀.symm)
          rcases hrel with heq | hsum
          · have hu_eq : u = u₀ := Subtype.ext heq
            rw [hu_eq]; exact Set.mem_insert _ _
          · have hu_eq : u = u₁ := Subtype.ext (by dsimp [u₁]; linarith)
            rw [hu_eq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
        | inr jp =>
          rcases jp with ⟨j, p⟩
          haveI : Finite (P.polyAut j) := P.polyAut_finite j
          obtain ⟨u₀, hu₀⟩ := Quotient.exists_rep p
          let f : P.polyAut j → ℝ := fun α =>
            sphereAngleDist (hPoly.devStart γ s₁.1) ⟨α.1 u₀.1.1, by simp⟩
          refine (Set.finite_range f).subset ?_
          rintro d ⟨u, hu_proj, rfl⟩
          have hrel : (P.polySetoid j).r u₀ u :=
            Quotient.exact (hu₀.trans hu_proj.symm)
          obtain ⟨α, hα⟩ := hrel
          refine ⟨α, ?_⟩
          dsimp only [f]
          congr 1
          exact Subtype.ext hα
    let D_vf : Set ℝ := ⋃ idx : hPoly.GalleryType × F₀ × F₀, segDists idx
    have hD_vf_fin : D_vf.Finite := Set.finite_iUnion hsegDists_fin
    haveI : Finite D_vf := hD_vf_fin.to_subtype
    let SpecIdx : Type :=
      Σ mFin : Fin (hPoly.maxInternalVertices + 1), (Fin (mFin.1 + 1) → D_vf)
    let specVal : SpecIdx → ℝ := fun ⟨mFin, ds⟩ =>
      (∑ i : Fin (mFin.1 + 1), ENNReal.ofReal (ds i).1).toReal
    have hspec_fin : (({0, Real.pi} : Set ℝ) ∪ Set.range specVal).Finite :=
      (((Set.finite_singleton Real.pi).insert 0).union (Set.finite_range specVal))
    refine hspec_fin.subset ?_
    rintro a ⟨x, hxS', z, hzS', rfl⟩
    by_cases ha0 : angDist o x z = 0
    · rw [ha0]; exact Or.inl (Set.mem_insert 0 _)
    · by_cases hapi : angDist o x z = Real.pi
      · rw [hapi]; exact Or.inl (Set.mem_insert_of_mem 0 (Set.mem_singleton _))
      · have ha_pos : 0 < angDist o x z :=
          lt_of_le_of_ne (angDist_nonneg o x z) (Ne.symm ha0)
        have ha_lt : angDist o x z < Real.pi :=
          lt_of_le_of_ne (angDist_le_pi o x z) hapi
        let xC : rwData.C := ⟨x, rwData.hS_sub_C (hS'_sub hxS')⟩
        let zC : rwData.C := ⟨z, rwData.hS_sub_C (hS'_sub hzS')⟩
        have htxz : titsDist o xC.1 zC.1 = ENNReal.ofReal (angDist o x z) :=
          hBH99.titsDist_eq_angDist_of_lt_pi x z ha_lt
        have htxz_pos : 0 < titsDist o xC.1 zC.1 := by
          rw [htxz]; exact ENNReal.ofReal_pos.mpr ha_pos
        have htxz_lt : titsDist o xC.1 zC.1 < ENNReal.ofReal Real.pi := by
          rw [htxz]; exact (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).mpr ha_lt
        obtain ⟨m, hm_le, vs, hvs_vert, hdecomp⟩ :=
          hPoly.vertex_decomposition xC zC htxz_pos htxz_lt
        let pt : Fin (m + 2) → rwData.C := fun k =>
          if h0 : k.1 = 0 then xC
          else if hm : k.1 ≤ m then vs ⟨k.1 - 1, by omega⟩
          else zC
        have hseg : ∀ i : Fin (m + 1),
            0 < titsDist o (pt i.castSucc).1 (pt i.succ).1 ∧
            ¬ HasStrictInternalVertex o P (pt i.castSucc).1 (pt i.succ).1 := hdecomp.1
        have hsum : titsDist o xC.1 zC.1 =
            ∑ i : Fin (m + 1), titsDist o (pt i.castSucc).1 (pt i.succ).1 := hdecomp.2
        have hpt_F₀ : ∀ k : Fin (m + 2), τ (pt k) ∈ F₀ := by
          intro k
          by_cases hk0 : k.1 = 0
          · simp only [pt, dif_pos hk0]
            exact Set.mem_insert_of_mem _ (hτ_in_F x hxS')
          · by_cases hkm : k.1 ≤ m
            · simp only [pt, dif_neg hk0, dif_pos hkm]
              rw [(hPoly.tau_compat.1 _).mpr (hvs_vert ⟨k.1 - 1, by omega⟩)]
              exact Set.mem_insert _ _
            · simp only [pt, dif_neg hk0, dif_neg hkm]
              exact Set.mem_insert_of_mem _ (hτ_in_F z hzS')
        have hex_d : ∀ i : Fin (m + 1), ∃ d : D_vf,
            titsDist o (pt i.castSucc).1 (pt i.succ).1 = ENNReal.ofReal d.1 := by
          intro i
          have hi_le : titsDist o (pt i.castSucc).1 (pt i.succ).1 ≤ titsDist o xC.1 zC.1 := by
            rw [hsum]
            exact Finset.single_le_sum
              (f := fun j : Fin (m + 1) => titsDist o (pt j.castSucc).1 (pt j.succ).1)
              (fun _ _ => zero_le) (Finset.mem_univ i)
          obtain ⟨γ, hmatch⟩ := hPoly.vertex_free_develop (pt i.castSucc) (pt i.succ)
            (hseg i).1 (lt_of_le_of_lt hi_le htxz_lt) (hseg i).2
          let s₁ : F₀ := ⟨τ (pt i.castSucc), hpt_F₀ i.castSucc⟩
          let s₂ : F₀ := ⟨τ (pt i.succ), hpt_F₀ i.succ⟩
          have hex_raw : ∃ d ∈ segDistsRaw γ (τ (pt i.castSucc)) (τ (pt i.succ)),
              titsDist o (pt i.castSucc).1 (pt i.succ).1 = ENNReal.ofReal d := by
            cases hτs : τ (pt i.succ) with
            | inl u =>
              rw [hτs] at hmatch
              exact ⟨sphereAngleDist (hPoly.devStart γ (τ (pt i.castSucc))) (hPoly.devVertEnd γ),
                Set.mem_singleton _, hmatch⟩
            | inr zz =>
              cases zz with
              | inl et =>
                rcases et with ⟨e, t⟩
                rw [hτs] at hmatch
                obtain ⟨u, hu_proj, hu_dist⟩ := hmatch
                exact ⟨sphereAngleDist (hPoly.devStart γ (τ (pt i.castSucc)))
                    (greatCirclePt (hPoly.devEdgeStart γ e) (hPoly.devEdgeDir γ e)
                      (hPoly.devEdge_orth γ e) u.1),
                  ⟨u, hu_proj, rfl⟩, hu_dist⟩
              | inr jp =>
                rcases jp with ⟨j, p⟩
                rw [hτs] at hmatch
                obtain ⟨u, hu_proj, hu_dist⟩ := hmatch
                exact ⟨sphereAngleDist (hPoly.devStart γ (τ (pt i.castSucc))) u.1,
                  ⟨u, hu_proj, rfl⟩, hu_dist⟩
          obtain ⟨d, hd_seg, hd_eq⟩ := hex_raw
          exact ⟨⟨d, Set.mem_iUnion.mpr ⟨(γ, s₁, s₂), hd_seg⟩⟩, hd_eq⟩
        choose df hdf using hex_d
        let mFin : Fin (hPoly.maxInternalVertices + 1) := ⟨m, Nat.lt_succ_of_le hm_le⟩
        refine Or.inr ⟨⟨mFin, df⟩, ?_⟩
        dsimp only [specVal, mFin]
        have hsum_eq : ENNReal.ofReal (angDist o x z) =
            ∑ i : Fin (m + 1), ENNReal.ofReal (df i).1 := by
          rw [← htxz, hsum]
          exact Finset.sum_congr rfl fun i _ => hdf i
        have htoReal := congrArg ENNReal.toReal hsum_eq
        rwa [ENNReal.toReal_ofReal ha_pos.le, eq_comm] at htoReal

end CatZeroRigidity
