-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CatZeroRigidity.Proofs.Busemann
public import CatZeroRigidity.Proofs.Dynamics
public import CatZeroRigidity.Proofs.HalfLineSplit
public import CatZeroRigidity.Proofs.MinimalCarrier

/-!
# Proof of Proposition 3.4 and Theorem 1.2 (Stationary Busemann rigidity & half-line splitting)

Combines `Busemann.lean`, `Dynamics.lean`, `HalfLineSplit.lean`, and `MinimalCarrier.lean`
to prove from Lean's three standard axioms only:
- `prop_3_4_orthog_or_free`: orthogonality `Λ(H) ⊆ K^⊥` and uniform orbit-relative Busemann
  sublinearity on compact antipodal `K`, or `ContainsF2 H`.
- basepoint invariance of `avgBusemannDrift`.
- `theorem_1_2_part1_proved`, `theorem_1_2_part2_proved`, and their cocompact flat-rank
  specializations.
-/

@[expose] public section

namespace CatZeroRigidity

open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators Classical

/-! ### 1. Private helpers: boundary group action, permutations, and homeomorphisms -/

private theorem isoActBoundary_one {X : Type*} [PseudoMetricSpace X] (ξ : VisualBoundary X) :
    isoActBoundary (1 : X ≃ᵢ X) ξ = ξ := by
  refine Quotient.inductionOn ξ fun r => ?_
  cases r
  rfl

private theorem isoActBoundary_mul {X : Type*} [PseudoMetricSpace X] (g₁ g₂ : X ≃ᵢ X)
    (ξ : VisualBoundary X) :
    isoActBoundary (g₁ * g₂) ξ = isoActBoundary g₁ (isoActBoundary g₂ ξ) := by
  refine Quotient.inductionOn ξ fun r => ?_
  rfl

private def isoActBoundaryPerm {X : Type*} [PseudoMetricSpace X] :
    (X ≃ᵢ X) →* Equiv.Perm (VisualBoundary X) where
  toFun g :=
    { toFun := isoActBoundary g
      invFun := isoActBoundary g⁻¹
      left_inv := fun ξ => by rw [← isoActBoundary_mul, inv_mul_cancel, isoActBoundary_one]
      right_inv := fun ξ => by rw [← isoActBoundary_mul, mul_inv_cancel, isoActBoundary_one] }
  map_one' := Equiv.ext isoActBoundary_one
  map_mul' g₁ g₂ := Equiv.ext (isoActBoundary_mul g₁ g₂)

private theorem isoActBoundary_inv_apply {X : Type*} [PseudoMetricSpace X]
    (g : X ≃ᵢ X) (ξ : VisualBoundary X) :
    isoActBoundary g⁻¹ (isoActBoundary g ξ) = ξ :=
  (isoActBoundaryPerm g).left_inv ξ

private theorem isoActBoundary_apply_inv {X : Type*} [PseudoMetricSpace X]
    (g : X ≃ᵢ X) (ξ : VisualBoundary X) :
    isoActBoundary g (isoActBoundary g⁻¹ ξ) = ξ :=
  (isoActBoundaryPerm g).right_inv ξ

private def isoActSubtypePerm {X H : Type*} [PseudoMetricSpace X] [Group H]
    (ρ : H →* (X ≃ᵢ X)) {K : Set (VisualBoundary X)}
    (hK_inv : ∀ h : H, ∀ w ∈ K, isoActBoundary (ρ h) w ∈ K) :
    H →* Equiv.Perm K where
  toFun h :=
    { toFun := fun w => ⟨isoActBoundary (ρ h) w.1, hK_inv h w.1 w.2⟩
      invFun := fun w => ⟨isoActBoundary (ρ h⁻¹) w.1, hK_inv h⁻¹ w.1 w.2⟩
      left_inv := fun w => Subtype.ext <| by
        dsimp only
        rw [← isoActBoundary_mul, ← map_mul, inv_mul_cancel, map_one, isoActBoundary_one]
      right_inv := fun w => Subtype.ext <| by
        dsimp only
        rw [← isoActBoundary_mul, ← map_mul, mul_inv_cancel, map_one, isoActBoundary_one] }
  map_one' := Equiv.ext fun w => Subtype.ext <| by
    change isoActBoundary (ρ 1) w.1 = w.1
    rw [map_one, isoActBoundary_one]
  map_mul' h₁ h₂ := Equiv.ext fun w => Subtype.ext <| by
    change isoActBoundary (ρ (h₁ * h₂)) w.1 = isoActBoundary (ρ h₁) (isoActBoundary (ρ h₂) w.1)
    rw [map_mul, isoActBoundary_mul]

private noncomputable def isoActHomeomorph {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) (g : X ≃ᵢ X) :
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
    VisualBoundary X ≃ₜ VisualBoundary X :=
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  { toFun := isoActBoundary g
    invFun := isoActBoundary g⁻¹
    left_inv := isoActBoundary_inv_apply g
    right_inv := isoActBoundary_apply_inv g
    continuous_toFun := continuous_isoActBoundary o g
    continuous_invFun := continuous_isoActBoundary o g⁻¹ }

private theorem dist_inv_apply_self {X : Type*} [PseudoMetricSpace X] (g : X ≃ᵢ X) (o : X) :
    dist o (g⁻¹ o) = dist o (g o) := by
  calc dist o (g⁻¹ o) = dist (g o) (g (g⁻¹ o)) := (g.isometry.dist_eq o (g⁻¹ o)).symm
    _ = dist (g o) o := by rw [g.apply_inv_self]
    _ = dist o (g o) := dist_comm _ _

private theorem mem_idealBoundary_isoAct_of_mapsTo
    {X : Type*} [PseudoMetricSpace X] {C : Set X} (g : X ≃ᵢ X)
    (hg : ∀ x ∈ C, g x ∈ C) {ξ : VisualBoundary X} (hξ : ξ ∈ idealBoundary C) :
    isoActBoundary g ξ ∈ idealBoundary C := by
  rcases hξ with ⟨r, hrC, rfl⟩
  exact ⟨GeodesicRay.mapIso g r, fun t ht => hg _ (hrC t ht), rfl⟩

private theorem mem_idealBoundary_isoAct_iff
    {X H : Type*} [PseudoMetricSpace X] [Group H] (ρ : H →* (X ≃ᵢ X))
    {C : Set X} (hC_inv : ∀ h : H, ∀ x ∈ C, ρ h x ∈ C)
    (h : H) (ξ : VisualBoundary X) :
    ξ ∈ idealBoundary C ↔ isoActBoundary (ρ h) ξ ∈ idealBoundary C := by
  refine ⟨mem_idealBoundary_isoAct_of_mapsTo (ρ h) (hC_inv h), fun hmem => ?_⟩
  have h1 := mem_idealBoundary_isoAct_of_mapsTo (ρ h⁻¹) (hC_inv h⁻¹) hmem
  rwa [map_inv, isoActBoundary_inv_apply] at h1

/-! ### 2. Private helpers: visual convergence, antipodal angles, and T2 separation -/

private theorem continuous_radialPoint_nat
    {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (m : ℕ) :
    letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
    Continuous (fun z : VisualCompactification X => radialPoint o z (m : ℝ)) := by
  letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
  exact continuous_subtype_val.comp
    ((continuous_apply m).comp (isClosedEmbedding_visualBallEmbed o).continuous)

private theorem tendsto_dist_atTop_of_tendsto_visual_inr
    {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) {y : ℕ → X} {ξ : VisualBoundary X}
    (hy : Tendsto (fun k => (Sum.inl (y k) : VisualCompactification X)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr ξ))) :
    Tendsto (fun k => dist o (y k)) atTop atTop := by
  letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
  rw [Filter.tendsto_atTop]
  intro R
  obtain ⟨m, hm⟩ := exists_nat_gt R
  have hcont : Continuous (fun z : VisualCompactification X =>
      dist o (radialPoint o z (m : ℝ))) :=
    continuous_const.dist (continuous_radialPoint_nat o m)
  have hlim : Tendsto (fun k => min (m : ℝ) (dist o (y k))) atTop (𝓝 (m : ℝ)) := by
    have h1 := (hcont.tendsto (Sum.inr ξ)).comp hy
    simpa only [Function.comp_def, radialPoint, dist_segPoint_left o _ (Nat.cast_nonneg m),
      dist_base_rayFrom o ξ (Nat.cast_nonneg m)] using h1
  filter_upwards [hlim.eventually (lt_mem_nhds hm)] with k hk
  exact le_of_lt (hk.trans_le (min_le_right _ _))

private theorem exists_inr_subseq_of_tendsto_dist_atTop
    {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) {y : ℕ → X}
    (hdist : Tendsto (fun k => dist o (y k)) atTop atTop) :
    ∃ (ξ : VisualBoundary X) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => (Sum.inl (y (φ k)) : VisualCompactification X)) atTop
        (@nhds _ (visualCompactTopology o) (Sum.inr ξ)) := by
  letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
  haveI : CompactSpace (VisualCompactification X) := compactSpace_visualCompactTopology o
  haveI : SecondCountableTopology (VisualCompactification X) :=
    secondCountable_visualCompactTopology o
  obtain ⟨z, φ, hφ, hz⟩ := CompactSpace.tendsto_subseq
    (fun k => (Sum.inl (y k) : VisualCompactification X))
  cases z with
  | inr ξ => exact ⟨ξ, φ, hφ, hz⟩
  | inl x =>
    exfalso
    obtain ⟨m, hm⟩ := exists_nat_gt (dist o x)
    have hcont : Continuous (fun z : VisualCompactification X =>
        dist o (radialPoint o z (m : ℝ))) :=
      continuous_const.dist (continuous_radialPoint_nat o m)
    have h1 : Tendsto (fun k => min (m : ℝ) (dist o (y (φ k)))) atTop
        (𝓝 (min (m : ℝ) (dist o x))) := by
      have h0 := (hcont.tendsto (Sum.inl x)).comp hz
      simpa only [Function.comp_def, radialPoint,
        dist_segPoint_left o _ (Nat.cast_nonneg m)] using h0
    have h2 : (fun _ : ℕ => (m : ℝ)) =ᶠ[atTop]
        (fun k => min (m : ℝ) (dist o (y (φ k)))) := by
      filter_upwards [(hdist.comp hφ.tendsto_atTop).eventually_ge_atTop (m : ℝ)] with k hk
      exact (min_eq_left hk).symm
    have h3 : Tendsto (fun k => min (m : ℝ) (dist o (y (φ k)))) atTop (𝓝 (m : ℝ)) :=
      tendsto_const_nhds.congr' h2
    have heq : min (m : ℝ) (dist o x) = (m : ℝ) := tendsto_nhds_unique h1 h3
    rw [min_eq_right hm.le] at heq
    exact hm.ne heq

private theorem exists_mem_diff_of_finite
    {X H : Type*} [PseudoMetricSpace X] [Group H]
    (ρ : H →* (X ≃ᵢ X)) {K : Set (VisualBoundary X)}
    (hK_ne : K.Nonempty)
    (hK_inv : ∀ h : H, ∀ w ∈ K, isoActBoundary (ρ h) w ∈ K)
    (hK_nofin : ∀ w ∈ K, ¬ (Set.range (fun h : H => isoActBoundary (ρ h) w)).Finite)
    {S : Set (VisualBoundary X)} (hS : S.Finite) :
    ∃ u ∈ K, u ∉ S := by
  by_contra! hsub
  obtain ⟨w₀, hw₀⟩ := hK_ne
  refine hK_nofin w₀ hw₀ (hS.subset ?_)
  rintro _ ⟨h, rfl⟩
  exact hsub _ (hK_inv h w₀ hw₀)

private theorem antipodal_angDist_gt
    {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    {o : X} (hBH99 : BH99TitsCAT1Input o)
    {K : Set (VisualBoundary X)} (hK_anti : PairwiseAntipodal o K)
    {ξ u v : VisualBoundary X} (hu : u ∈ K) (hv : v ∈ K) (huv : u ≠ v)
    (hξu : angDist o ξ u < Real.pi / 2) :
    Real.pi / 2 < angDist o ξ v := by
  have hpi : angDist o u v = Real.pi := hK_anti u hu v hv huv
  have htri : angDist o u v ≤ angDist o u ξ + angDist o ξ v := hBH99.angDist_triangle u ξ v
  rw [hpi, angDist_symm o u ξ] at htri
  linarith

private theorem antipodal_eq_of_lt_le
    {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    {o : X} (hBH99 : BH99TitsCAT1Input o)
    {K : Set (VisualBoundary X)} (hK_anti : PairwiseAntipodal o K)
    {ξ u v : VisualBoundary X} (hu : u ∈ K) (hv : v ∈ K)
    (hξu : angDist o ξ u < Real.pi / 2) (hξv : angDist o ξ v ≤ Real.pi / 2) :
    u = v := by
  by_contra huv
  linarith [antipodal_angDist_gt hBH99 hK_anti hu hv huv hξu]

private theorem moving_seq_boundary_contraction
    {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (hBH99 : BH99TitsCAT1Input o)
    {K : Set (VisualBoundary X)}
    (hK_comp : @IsCompact _ (visualBoundaryTopology o) K)
    (hK_anti : PairwiseAntipodal o K)
    (g : ℕ → (X ≃ᵢ X))
    (hgK : ∀ k, ∀ w ∈ K, isoActBoundary (g k) w ∈ K)
    (x x' wm wp : VisualBoundary X)
    (hg : Tendsto (fun k => (Sum.inl (g k o) : VisualCompactification X)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr x)))
    (hginv : Tendsto (fun k => (Sum.inl ((g k)⁻¹ o) : VisualCompactification X)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr x')))
    (hdist : Tendsto (fun k => dist o (g k o)) atTop atTop)
    (hwmK : wm ∈ K) (hwm_lt : angDist o x' wm < Real.pi / 2)
    (hwpK : wp ∈ K) (hwp_lt : angDist o x wp < Real.pi / 2)
    {C U : Set (VisualBoundary X)}
    (hC_comp : @IsCompact _ (visualBoundaryTopology o) C)
    (hCK : C ⊆ K) (hwmC : wm ∉ C)
    (hU_open : @IsOpen _ (visualBoundaryTopology o) U) (hwpU : wp ∈ U) :
    ∀ᶠ k in atTop, isoActBoundary (g k) '' C ⊆ U := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  haveI : SecondCountableTopology (VisualBoundary X) := secondCountable_visualBoundaryTopology o
  by_contra hnot
  have hfreq : ∃ᶠ k in atTop, ¬ (isoActBoundary (g k) '' C ⊆ U) :=
    Filter.not_eventually.1 hnot
  obtain ⟨φ₁, hφ₁, hbad⟩ := extraction_of_frequently_atTop hfreq
  have hex : ∀ j : ℕ, ∃ u ∈ C, isoActBoundary (g (φ₁ j)) u ∉ U := by
    intro j
    by_contra! hall
    exact hbad j (by rintro _ ⟨u, hu, rfl⟩; exact hall u hu)
  choose u₁ hu₁C hu₁U using hex
  obtain ⟨u, huC, φ₂, hφ₂, hu_lim⟩ := hC_comp.tendsto_subseq hu₁C
  have hKU_comp : IsCompact (K \ U) := hK_comp.diff hU_open
  have hv_mem : ∀ j : ℕ, isoActBoundary (g (φ₁ (φ₂ j))) (u₁ (φ₂ j)) ∈ K \ U :=
    fun j => ⟨hgK _ _ (hCK (hu₁C (φ₂ j))), hu₁U (φ₂ j)⟩
  obtain ⟨v, hvKU, φ₃, hφ₃, hv_lim⟩ := hKU_comp.tendsto_subseq hv_mem
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂ ∘ φ₃
  have hψ : StrictMono ψ := (hφ₁.comp hφ₂).comp hφ₃
  have hpi := pi_convergence_of_moving_seq o (fun j => g (ψ j)) x x' u v
    (fun j => u₁ (φ₂ (φ₃ j)))
    (hg.comp hψ.tendsto_atTop)
    (hginv.comp hψ.tendsto_atTop)
    (hdist.comp hψ.tendsto_atTop)
    (hu_lim.comp hφ₃.tendsto_atTop)
    hv_lim
  have hu_ne : wm ≠ u := fun h => hwmC (h ▸ huC)
  have hx'u : Real.pi / 2 < angDist o x' u :=
    antipodal_angDist_gt hBH99 hK_anti hwmK (hCK huC) hu_ne hwm_lt
  have hxv : angDist o x v < Real.pi / 2 := by linarith
  have hveq : wp = v := antipodal_eq_of_lt_le hBH99 hK_anti hwpK hvKU.1 hwp_lt hxv.le
  exact hvKU.2 (hveq ▸ hwpU)

private theorem t2_separate_finite {Y ι : Type*} [TopologicalSpace Y] [T2Space Y] [Finite ι]
    {p : ι → Y} (hp : Function.Injective p) :
    ∃ G : ι → Set Y, (∀ i, IsOpen (G i)) ∧ (∀ i, p i ∈ G i) ∧
      (∀ i j, i ≠ j → Disjoint (G i) (G j)) := by
  let sepL : ι → ι → Set Y := fun i j =>
    if h : i ≠ j then (t2_separation (hp.ne h)).choose else Set.univ
  let sepR : ι → ι → Set Y := fun i j =>
    if h : i ≠ j then (t2_separation (hp.ne h)).choose_spec.choose else Set.univ
  have hL_open : ∀ i j, IsOpen (sepL i j) := fun i j => by
    dsimp only [sepL]
    by_cases h : i ≠ j
    · rw [dif_pos h]; exact (t2_separation (hp.ne h)).choose_spec.choose_spec.1
    · rw [dif_neg h]; exact isOpen_univ
  have hR_open : ∀ i j, IsOpen (sepR i j) := fun i j => by
    dsimp only [sepR]
    by_cases h : i ≠ j
    · rw [dif_pos h]; exact (t2_separation (hp.ne h)).choose_spec.choose_spec.2.1
    · rw [dif_neg h]; exact isOpen_univ
  have hL_mem : ∀ i j, p i ∈ sepL i j := fun i j => by
    dsimp only [sepL]
    by_cases h : i ≠ j
    · rw [dif_pos h]; exact (t2_separation (hp.ne h)).choose_spec.choose_spec.2.2.1
    · rw [dif_neg h]; trivial
  have hR_mem : ∀ i j, p j ∈ sepR i j := fun i j => by
    dsimp only [sepR]
    by_cases h : i ≠ j
    · rw [dif_pos h]; exact (t2_separation (hp.ne h)).choose_spec.choose_spec.2.2.2.1
    · rw [dif_neg h]; trivial
  have hLR_disj : ∀ i j, i ≠ j → Disjoint (sepL i j) (sepR i j) := fun i j h => by
    dsimp [sepL, sepR]; rw [dif_pos h, dif_pos h]
    exact (t2_separation (hp.ne h)).choose_spec.choose_spec.2.2.2.2
  refine ⟨fun i => (⋂ j : ι, sepL i j) ∩ (⋂ j : ι, sepR j i), ?_, ?_, ?_⟩
  · exact fun i => (isOpen_iInter_of_finite (hL_open i)).inter
      (isOpen_iInter_of_finite fun j => hR_open j i)
  · exact fun i => ⟨Set.mem_iInter.2 (hL_mem i), Set.mem_iInter.2 fun j => hR_mem j i⟩
  · intro i j hij
    exact (hLR_disj i j hij).mono
      (Set.inter_subset_left.trans (Set.iInter_subset _ j))
      (Set.inter_subset_right.trans (Set.iInter_subset _ i))

private theorem t2_separate_five {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (p0 p1 p2 p3 p4 : Y)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3) (h04 : p0 ≠ p4)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4) :
    ∃ G0 G1 G2 G3 G4 : Set Y,
      IsOpen G0 ∧ IsOpen G1 ∧ IsOpen G2 ∧ IsOpen G3 ∧ IsOpen G4 ∧
      p0 ∈ G0 ∧ p1 ∈ G1 ∧ p2 ∈ G2 ∧ p3 ∈ G3 ∧ p4 ∈ G4 ∧
      Disjoint G0 G1 ∧ Disjoint G0 G2 ∧ Disjoint G0 G3 ∧ Disjoint G0 G4 ∧
      Disjoint G1 G2 ∧ Disjoint G1 G3 ∧ Disjoint G1 G4 ∧
      Disjoint G2 G3 ∧ Disjoint G2 G4 ∧ Disjoint G3 G4 := by
  let p : Fin 5 → Y
    | ⟨0, _⟩ => p0
    | ⟨1, _⟩ => p1
    | ⟨2, _⟩ => p2
    | ⟨3, _⟩ => p3
    | ⟨_ + 4, _⟩ => p4
  have hp : Function.Injective p := by
    rintro ⟨_ | _ | _ | _ | _ | n, hi⟩ ⟨_ | _ | _ | _ | _ | m, hj⟩ h
    · rfl
    · exact False.elim (h01 h)
    · exact False.elim (h02 h)
    · exact False.elim (h03 h)
    · exact False.elim (h04 h)
    · omega
    · exact False.elim (h01 h.symm)
    · rfl
    · exact False.elim (h12 h)
    · exact False.elim (h13 h)
    · exact False.elim (h14 h)
    · omega
    · exact False.elim (h02 h.symm)
    · exact False.elim (h12 h.symm)
    · rfl
    · exact False.elim (h23 h)
    · exact False.elim (h24 h)
    · omega
    · exact False.elim (h03 h.symm)
    · exact False.elim (h13 h.symm)
    · exact False.elim (h23 h.symm)
    · rfl
    · exact False.elim (h34 h)
    · omega
    · exact False.elim (h04 h.symm)
    · exact False.elim (h14 h.symm)
    · exact False.elim (h24 h.symm)
    · exact False.elim (h34 h.symm)
    · rfl
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  obtain ⟨G, hGo, hGm, hGd⟩ := t2_separate_finite hp
  let i0 : Fin 5 := ⟨0, by omega⟩
  let i1 : Fin 5 := ⟨1, by omega⟩
  let i2 : Fin 5 := ⟨2, by omega⟩
  let i3 : Fin 5 := ⟨3, by omega⟩
  let i4 : Fin 5 := ⟨4, by omega⟩
  refine ⟨G i0, G i1, G i2, G i3, G i4,
    hGo i0, hGo i1, hGo i2, hGo i3, hGo i4,
    hGm i0, hGm i1, hGm i2, hGm i3, hGm i4,
    hGd i0 i1 (by decide), hGd i0 i2 (by decide), hGd i0 i3 (by decide), hGd i0 i4 (by decide),
    hGd i1 i2 (by decide), hGd i1 i3 (by decide), hGd i1 i4 (by decide),
    hGd i2 i3 (by decide), hGd i2 i4 (by decide), hGd i3 i4 (by decide)⟩

/-! ### 3. Proof of Proposition 3.4 -/

private theorem prop_3_4_part1
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    (ρ : H →* (X ≃ᵢ X)) (o : X)
    (K : Set (VisualBoundary X))
    (hK_ne : K.Nonempty)
    (hK_comp : @IsCompact _ (visualBoundaryTopology o) K)
    (hK_inv : ∀ h : H, ∀ w ∈ K, isoActBoundary (ρ h) w ∈ K)
    (hK_anti : PairwiseAntipodal o K)
    (hK_nofin : ∀ w ∈ K, ¬ (Set.range (fun h : H => isoActBoundary (ρ h) w)).Finite)
    (hBH99 : BH99TitsCAT1Input o)
    (hnoF2 : ¬ ContainsF2 H) :
    ∀ ξ ∈ visualLimitSet ρ o, ∀ w ∈ K, angDist o ξ w = Real.pi / 2 := by
  intro ξ₀ hξ₀ w₀ hw₀
  by_contra hne
  obtain ⟨w, hwK, hw_gt⟩ : ∃ w ∈ K, Real.pi / 2 < angDist o ξ₀ w := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨w', hw'K, hw'ne⟩ := exists_mem_diff_of_finite ρ hK_ne hK_inv hK_nofin
        (Set.finite_singleton w₀)
      rw [Set.mem_singleton_iff] at hw'ne
      exact ⟨w', hw'K, antipodal_angDist_gt hBH99 hK_anti hw₀ hw'K (Ne.symm hw'ne) hlt⟩
    · exact ⟨w₀, hw₀, hgt⟩
  obtain ⟨h₀, hh₀_lim⟩ : ∃ h₀ : ℕ → H,
      Tendsto (fun k => (Sum.inl (ρ (h₀ k) o) : VisualCompactification X)) atTop
        (@nhds _ (visualCompactTopology o) (Sum.inr ξ₀)) := by
    letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
    haveI : SecondCountableTopology (VisualCompactification X) :=
      secondCountable_visualCompactTopology o
    obtain ⟨zSeq, hz_mem, hz_lim⟩ := mem_closure_iff_seq_limit.1 hξ₀
    choose h₀ hh₀ using hz_mem
    refine ⟨h₀, ?_⟩
    simpa only [hh₀] using hz_lim
  have hdist₀ : Tendsto (fun k => dist o (ρ (h₀ k) o)) atTop atTop :=
    tendsto_dist_atTop_of_tendsto_visual_inr o hh₀_lim
  have hdist₀_inv : Tendsto (fun k => dist o ((ρ (h₀ k))⁻¹ o)) atTop atTop := by
    simpa only [dist_inv_apply_self] using hdist₀
  obtain ⟨ξ', φ₁, hφ₁, hξ'_lim⟩ := exists_inr_subseq_of_tendsto_dist_atTop o hdist₀_inv
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  haveI : CompactSpace (VisualBoundary X) := compactSpace_visualBoundaryTopology o
  haveI : T2Space (VisualBoundary X) := t2Space_visualBoundaryTopology o
  haveI : SecondCountableTopology (VisualBoundary X) := secondCountable_visualBoundaryTopology o
  obtain ⟨wm, hwmK, φ₂, hφ₂, hwm_lim⟩ := hK_comp.tendsto_subseq
    (x := fun k => isoActBoundary ((ρ (h₀ (φ₁ k)))⁻¹) w)
    (fun k => by rw [← map_inv]; exact hK_inv (h₀ (φ₁ k))⁻¹ w hwK)
  let h₂ : ℕ → H := fun k => h₀ (φ₁ (φ₂ k))
  have hh₂_lim : Tendsto (fun k => (Sum.inl (ρ (h₂ k) o) : VisualCompactification X)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr ξ₀)) :=
    hh₀_lim.comp (hφ₁.comp hφ₂).tendsto_atTop
  have hh₂_inv_lim : Tendsto (fun k => (Sum.inl ((ρ (h₂ k))⁻¹ o) : VisualCompactification X)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr ξ')) :=
    hξ'_lim.comp hφ₂.tendsto_atTop
  have hdist₂ : Tendsto (fun k => dist o (ρ (h₂ k) o)) atTop atTop :=
    hdist₀.comp (hφ₁.comp hφ₂).tendsto_atTop
  have hwm_lt : angDist o ξ' wm < Real.pi / 2 := by
    have hpi := pi_convergence_of_moving_seq o (fun k => (ρ (h₂ k))⁻¹) ξ' ξ₀ w wm (fun _ => w)
      hh₂_inv_lim
      (by simpa only [inv_inv] using hh₂_lim)
      (by simpa only [dist_inv_apply_self] using hdist₂)
      tendsto_const_nhds
      hwm_lim
    linarith
  obtain ⟨u₁, hu₁K, hu₁_ne⟩ := exists_mem_diff_of_finite ρ hK_ne hK_inv hK_nofin
    (Set.finite_singleton wm)
  rw [Set.mem_singleton_iff] at hu₁_ne
  have hu₁_gt : Real.pi / 2 < angDist o ξ' u₁ :=
    antipodal_angDist_gt hBH99 hK_anti hwmK hu₁K (Ne.symm hu₁_ne) hwm_lt
  obtain ⟨wp₀, hwp₀K, φ₃, hφ₃, hwp₀_lim⟩ := hK_comp.tendsto_subseq
    (fun k => hK_inv (h₂ k) u₁ hu₁K)
  let h₃ : ℕ → H := fun k => h₂ (φ₃ k)
  have hh₃_lim : Tendsto (fun k => (Sum.inl (ρ (h₃ k) o) : VisualCompactification X)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr ξ₀)) :=
    hh₂_lim.comp hφ₃.tendsto_atTop
  have hh₃_inv_lim : Tendsto (fun k => (Sum.inl ((ρ (h₃ k))⁻¹ o) : VisualCompactification X)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr ξ')) :=
    hh₂_inv_lim.comp hφ₃.tendsto_atTop
  have hdist₃ : Tendsto (fun k => dist o (ρ (h₃ k) o)) atTop atTop :=
    hdist₂.comp hφ₃.tendsto_atTop
  have hwp₀_lt : angDist o ξ₀ wp₀ < Real.pi / 2 := by
    have hpi := pi_convergence_of_moving_seq o (fun k => ρ (h₃ k)) ξ₀ ξ' u₁ wp₀ (fun _ => u₁)
      hh₃_lim hh₃_inv_lim hdist₃ tendsto_const_nhds hwp₀_lim
    linarith
  have hfwd₀ : ∀ {C U : Set (VisualBoundary X)}, IsCompact C → C ⊆ K → wm ∉ C →
      IsOpen U → wp₀ ∈ U → ∀ᶠ k in atTop, isoActBoundary (ρ (h₃ k)) '' C ⊆ U :=
    fun hC hCK hwmC hU hwpU =>
      moving_seq_boundary_contraction o hBH99 hK_comp hK_anti (fun k => ρ (h₃ k))
        (fun k w' hw' => hK_inv (h₃ k) w' hw') ξ₀ ξ' wm wp₀
        hh₃_lim hh₃_inv_lim hdist₃ hwmK hwm_lt hwp₀K hwp₀_lt hC hCK hwmC hU hwpU
  have hbwd₀ : ∀ {C' U' : Set (VisualBoundary X)}, IsCompact C' → C' ⊆ K → wp₀ ∉ C' →
      IsOpen U' → wm ∈ U' → ∀ᶠ k in atTop, isoActBoundary ((ρ (h₃ k))⁻¹) '' C' ⊆ U' :=
    fun hC' hC'K hwpC' hU' hwmU' =>
      moving_seq_boundary_contraction o hBH99 hK_comp hK_anti (fun k => (ρ (h₃ k))⁻¹)
        (fun k w' hw' => by rw [← map_inv]; exact hK_inv (h₃ k)⁻¹ w' hw') ξ' ξ₀ wp₀ wm
        hh₃_inv_lim (by simpa only [inv_inv] using hh₃_lim)
        (by simpa only [dist_inv_apply_self] using hdist₃)
        hwp₀K hwp₀_lt hwmK hwm_lt hC' hC'K hwpC' hU' hwmU'
  obtain ⟨aSeq, wp, hwpK, hwp_ne_wm, hfwd, hbwd⟩ :
      ∃ (aSeq : ℕ → H) (wp : VisualBoundary X), wp ∈ K ∧ wp ≠ wm ∧
        (∀ C U, IsCompact C → C ⊆ K → wm ∉ C → IsOpen U → wp ∈ U →
          ∀ᶠ k in atTop, isoActBoundary (ρ (aSeq k)) '' C ⊆ U) ∧
        (∀ C' U', IsCompact C' → C' ⊆ K → wp ∉ C' → IsOpen U' → wm ∈ U' →
          ∀ᶠ k in atTop, isoActBoundary (ρ (aSeq k)⁻¹) '' C' ⊆ U') := by
    by_cases hne_pm : wp₀ ≠ wm
    · refine ⟨h₃, wp₀, hwp₀K, hne_pm, fun C U hC hCK hwmC hU hwpU => hfwd₀ hC hCK hwmC hU hwpU,
        fun C' U' hC' hC'K hwpC' hU' hwmU' => ?_⟩
      simpa only [map_inv] using hbwd₀ hC' hC'K hwpC' hU' hwmU'
    · push_neg at hne_pm
      obtain ⟨b, hb_ne⟩ : ∃ b : H, isoActBoundary (ρ b) wp₀ ≠ wm := by
        by_contra! hall
        exact hK_nofin wp₀ hwp₀K ((Set.finite_singleton wm).subset
          (by rintro _ ⟨b, rfl⟩; exact hall b))
      refine ⟨fun k => b * h₃ k, isoActBoundary (ρ b) wp₀, hK_inv b wp₀ hwp₀K, hb_ne,
        fun C U hC hCK hwmC hU hwpU => ?_,
        fun C' U' hC' hC'K hwpC' hU' hwmU' => ?_⟩
      · have hU' : IsOpen (isoActBoundary (ρ b) ⁻¹' U) :=
          hU.preimage (continuous_isoActBoundary o (ρ b))
        filter_upwards [hfwd₀ hC hCK hwmC hU' hwpU] with k hk
        rintro _ ⟨u, huC, rfl⟩
        rw [map_mul, isoActBoundary_mul]
        exact hk ⟨u, huC, rfl⟩
      · have hC'' : IsCompact (isoActBoundary (ρ b⁻¹) '' C') :=
          hC'.image (continuous_isoActBoundary o (ρ b⁻¹))
        have hC''K : isoActBoundary (ρ b⁻¹) '' C' ⊆ K := by
          rintro _ ⟨u, hu, rfl⟩
          exact hK_inv b⁻¹ u (hC'K hu)
        have hwp₀C'' : wp₀ ∉ isoActBoundary (ρ b⁻¹) '' C' := by
          rintro ⟨u, hu, heq⟩
          apply hwpC'
          have heq' : isoActBoundary (ρ b) wp₀ = u := by
            rw [← heq, ← isoActBoundary_mul, ← map_mul, mul_inv_cancel, map_one,
              isoActBoundary_one]
          exact heq' ▸ hu
        filter_upwards [hbwd₀ hC'' hC''K hwp₀C'' hU' hwmU'] with k hk
        rintro _ ⟨u, huC', rfl⟩
        rw [mul_inv_rev, map_mul, map_inv, isoActBoundary_mul]
        exact hk ⟨isoActBoundary (ρ b⁻¹) u, ⟨u, huC', rfl⟩, rfl⟩
  let actB : H →* Equiv.Perm (VisualBoundary X) := isoActBoundaryPerm.comp ρ
  obtain ⟨c, hc1, hc2, hc3, hc4⟩ :=
    exists_disjoint_pair_of_infinite_orbits actB (hK_nofin wp hwpK) (hK_nofin wm hwmK)
  change isoActBoundary (ρ c) wp ≠ wp at hc1
  change isoActBoundary (ρ c) wp ≠ wm at hc2
  change isoActBoundary (ρ c) wm ≠ wp at hc3
  change isoActBoundary (ρ c) wm ≠ wm at hc4
  have hc5 : isoActBoundary (ρ c) wp ≠ isoActBoundary (ρ c) wm :=
    fun heq => hwp_ne_wm ((actB c).injective heq)
  let S4 : Set (VisualBoundary X) :=
    {wp, wm, isoActBoundary (ρ c) wp, isoActBoundary (ρ c) wm}
  have hS4_fin : S4.Finite :=
    Set.Finite.insert wp (Set.Finite.insert wm
      (Set.Finite.insert (isoActBoundary (ρ c) wp)
        (Set.finite_singleton (isoActBoundary (ρ c) wm))))
  obtain ⟨u₀, hu₀K, hu₀S⟩ := exists_mem_diff_of_finite ρ hK_ne hK_inv hK_nofin hS4_fin
  have hu₀1 : wp ≠ u₀ := fun h => hu₀S (Or.inl h.symm)
  have hu₀2 : wm ≠ u₀ := fun h => hu₀S (Or.inr (Or.inl h.symm))
  have hu₀3 : isoActBoundary (ρ c) wp ≠ u₀ := fun h => hu₀S (Or.inr (Or.inr (Or.inl h.symm)))
  have hu₀4 : isoActBoundary (ρ c) wm ≠ u₀ :=
    fun h => hu₀S (Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.2 h.symm))))
  obtain ⟨G0, G1, G2, G3, G4, hG0, hG1, hG2, hG3, _,
      hm0, hm1, hm2, hm3, hm4,
      hd01, hd02, hd03, hd04, hd12, hd13, hd14, hd23, hd24, hd34⟩ :=
    t2_separate_five wp wm (isoActBoundary (ρ c) wp) (isoActBoundary (ρ c) wm) u₀
      hwp_ne_wm hc1.symm hc3.symm hu₀1 hc2.symm hc4.symm hu₀2 hc5 hu₀3 hu₀4
  let Ωp : Set (VisualBoundary X) := G0 ∩ (isoActBoundary (ρ c) ⁻¹' G2)
  let Ωm : Set (VisualBoundary X) := G1 ∩ (isoActBoundary (ρ c) ⁻¹' G3)
  have hΩp_open : IsOpen Ωp := hG0.inter (hG2.preimage (continuous_isoActBoundary o (ρ c)))
  have hΩm_open : IsOpen Ωm := hG1.inter (hG3.preimage (continuous_isoActBoundary o (ρ c)))
  obtain ⟨Fp, hFp_nhds, _, hFp_sub⟩ :=
    exists_mem_nhds_isClosed_subset (hΩp_open.mem_nhds ⟨hm0, hm2⟩)
  obtain ⟨Up, hUp_Fp, hUp_open, hwpUp⟩ := mem_nhds_iff.1 hFp_nhds
  obtain ⟨Fm, hFm_nhds, _, hFm_sub⟩ :=
    exists_mem_nhds_isClosed_subset (hΩm_open.mem_nhds ⟨hm1, hm3⟩)
  obtain ⟨Um, hUm_Fm, hUm_open, hwmUm⟩ := mem_nhds_iff.1 hFm_nhds
  have hev_a := hfwd (K \ Um) Up (hK_comp.diff hUm_open) Set.diff_subset
    (fun h => h.2 hwmUm) hUp_open hwpUp
  have hev_ai := hbwd (K \ Up) Um (hK_comp.diff hUp_open) Set.diff_subset
    (fun h => h.2 hwpUp) hUm_open hwmUm
  obtain ⟨k₀, ha_map, hai_map⟩ := (hev_a.and hev_ai).exists
  let a : H := aSeq k₀
  let d : H := c * a * c⁻¹
  let Wp_raw : Set (VisualBoundary X) := isoActBoundary (ρ c) '' Fp
  let Wm_raw : Set (VisualBoundary X) := isoActBoundary (ρ c) '' Fm
  have hFp_G0 : Fp ⊆ G0 := fun z hz => (hFp_sub hz).1
  have hFm_G1 : Fm ⊆ G1 := fun z hz => (hFm_sub hz).1
  have hWp_G2 : Wp_raw ⊆ G2 := by rintro _ ⟨z, hz, rfl⟩; exact (hFp_sub hz).2
  have hWm_G3 : Wm_raw ⊆ G3 := by rintro _ ⟨z, hz, rfl⟩; exact (hFm_sub hz).2
  let actK := isoActSubtypePerm ρ hK_inv
  let Vp : Set K := Subtype.val ⁻¹' Fp
  let Vm : Set K := Subtype.val ⁻¹' Fm
  let Wp : Set K := Subtype.val ⁻¹' Wp_raw
  let Wm : Set K := Subtype.val ⁻¹' Wm_raw
  have hha : ∀ x : K, x ∉ Vm → actK a x ∈ Vp := fun x hx =>
    hUp_Fp (ha_map ⟨x.1, ⟨x.2, fun hU => hx (hUm_Fm hU)⟩, rfl⟩)
  have hhai : ∀ x : K, x ∉ Vp → actK a⁻¹ x ∈ Vm := fun x hx =>
    hUm_Fm (hai_map ⟨x.1, ⟨x.2, fun hU => hx (hUp_Fp hU)⟩, rfl⟩)
  refine hnoF2 (containsF2_of_four_set_pingPong actK a d Vp Vm Wp Wm ⟨u₀, hu₀K⟩ ?_ ?_ hha hhai ?_ ?_)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Set.disjoint_left.2 fun x hx1 hx2 => Set.disjoint_left.1 hd01 (hFp_G0 hx1) (hFm_G1 hx2)
    · exact Set.disjoint_left.2 fun x hx1 hx2 => Set.disjoint_left.1 hd02 (hFp_G0 hx1) (hWp_G2 hx2)
    · exact Set.disjoint_left.2 fun x hx1 hx2 => Set.disjoint_left.1 hd03 (hFp_G0 hx1) (hWm_G3 hx2)
    · exact Set.disjoint_left.2 fun x hx1 hx2 => Set.disjoint_left.1 hd12 (hFm_G1 hx1) (hWp_G2 hx2)
    · exact Set.disjoint_left.2 fun x hx1 hx2 => Set.disjoint_left.1 hd13 (hFm_G1 hx1) (hWm_G3 hx2)
    · exact Set.disjoint_left.2 fun x hx1 hx2 => Set.disjoint_left.1 hd23 (hWp_G2 hx1) (hWm_G3 hx2)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun h => Set.disjoint_left.1 hd04 (hFp_G0 h) hm4
    · exact fun h => Set.disjoint_left.1 hd14 (hFm_G1 h) hm4
    · exact fun h => Set.disjoint_left.1 hd24 (hWp_G2 h) hm4
    · exact fun h => Set.disjoint_left.1 hd34 (hWm_G3 h) hm4
  · intro x hx
    let y : K := actK c⁻¹ x
    have hy : y ∉ Vm := by
      intro hyVm
      apply hx
      refine ⟨y.1, hyVm, ?_⟩
      change isoActBoundary (ρ c) (isoActBoundary (ρ c⁻¹) x.1) = x.1
      rw [← isoActBoundary_mul, ← map_mul, mul_inv_cancel, map_one, isoActBoundary_one]
    have hay : (actK a y).1 ∈ Fp := hha y hy
    change isoActBoundary (ρ (c * a * c⁻¹)) x.1 ∈ Wp_raw
    rw [map_mul, map_mul, isoActBoundary_mul, isoActBoundary_mul]
    exact ⟨(actK a y).1, hay, rfl⟩
  · intro x hx
    let y : K := actK c⁻¹ x
    have hy : y ∉ Vp := by
      intro hyVp
      apply hx
      refine ⟨y.1, hyVp, ?_⟩
      change isoActBoundary (ρ c) (isoActBoundary (ρ c⁻¹) x.1) = x.1
      rw [← isoActBoundary_mul, ← map_mul, mul_inv_cancel, map_one, isoActBoundary_one]
    have hay : (actK a⁻¹ y).1 ∈ Fm := hhai y hy
    have hd_inv : d⁻¹ = c * a⁻¹ * c⁻¹ := by simp [d, mul_inv_rev, mul_assoc]
    change isoActBoundary (ρ d⁻¹) x.1 ∈ Wm_raw
    rw [hd_inv, map_mul, map_mul, isoActBoundary_mul, isoActBoundary_mul]
    exact ⟨(actK a⁻¹ y).1, hay, rfl⟩

private theorem prop_3_4_part2
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    (ρ : H →* (X ≃ᵢ X)) (o : X)
    (K : Set (VisualBoundary X))
    (hK_comp : @IsCompact _ (visualBoundaryTopology o) K)
    (hK_inv : ∀ h : H, ∀ w ∈ K, isoActBoundary (ρ h) w ∈ K)
    (horth : ∀ ξ ∈ visualLimitSet ρ o, ∀ w ∈ K, angDist o ξ w = Real.pi / 2) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ h : H, ∀ w ∈ K,
      |busemann o w (ρ h o)| ≤ ε * dist o (ρ h o) + R := by
  intro ε hε
  by_contra! hbad
  have hex : ∀ n : ℕ, ∃ h : H, ∃ w ∈ K,
      ε * dist o (ρ h o) + (n : ℝ) < |busemann o w (ρ h o)| := fun n => hbad (n : ℝ)
  choose hSeq wSeq hwK hgt using hex
  have hdist : Tendsto (fun n => dist o (ρ (hSeq n) o)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    obtain ⟨N, hN⟩ := exists_nat_gt R
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
    have hle : |busemann o (wSeq n) (ρ (hSeq n) o)| ≤ dist o (ρ (hSeq n) o) :=
      abs_busemann_le o (wSeq n) (ρ (hSeq n) o)
    have hnn : 0 ≤ ε * dist o (ρ (hSeq n) o) := mul_nonneg hε.le dist_nonneg
    linarith [hgt n]
  obtain ⟨ξ, φ₁, hφ₁, hξ_lim⟩ := exists_inr_subseq_of_tendsto_dist_atTop o hdist
  have hξ_mem : ξ ∈ visualLimitSet ρ o := by
    letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
    exact mem_closure_of_tendsto hξ_lim
      (Filter.Eventually.of_forall fun k => ⟨hSeq (φ₁ k), rfl⟩)
  have hdist₁_inv : Tendsto (fun k => dist o ((ρ (hSeq (φ₁ k)))⁻¹ o)) atTop atTop := by
    simpa only [Function.comp_def, dist_inv_apply_self] using hdist.comp hφ₁.tendsto_atTop
  obtain ⟨ξ', φ₂, hφ₂, hξ'_lim⟩ := exists_inr_subseq_of_tendsto_dist_atTop o hdist₁_inv
  have hξ'_mem : ξ' ∈ visualLimitSet ρ o := by
    letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
    refine mem_closure_of_tendsto hξ'_lim (Filter.Eventually.of_forall fun k => ?_)
    exact ⟨(hSeq (φ₁ (φ₂ k)))⁻¹, by dsimp only; rw [map_inv]⟩
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  haveI : SecondCountableTopology (VisualBoundary X) := secondCountable_visualBoundaryTopology o
  obtain ⟨w, hw, φ₃, hφ₃, hw_lim⟩ := hK_comp.tendsto_subseq
    (fun k => hwK (φ₁ (φ₂ k)))
  obtain ⟨w', hw', φ₄, hφ₄, hw'_lim⟩ := hK_comp.tendsto_subseq
    (x := fun k => isoActBoundary ((ρ (hSeq (φ₁ (φ₂ (φ₃ k)))))⁻¹) (wSeq (φ₁ (φ₂ (φ₃ k)))))
    (fun k => by
      rw [← map_inv]
      exact hK_inv (hSeq (φ₁ (φ₂ (φ₃ k))))⁻¹ (wSeq (φ₁ (φ₂ (φ₃ k)))) (hwK _))
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂ ∘ φ₃ ∘ φ₄
  have hψ : StrictMono ψ := ((hφ₁.comp hφ₂).comp hφ₃).comp hφ₄
  have hev1 := eventually_busemann_div_ge o
    (fun k => ρ (hSeq (ψ k)) o) (fun k => wSeq (ψ k)) ξ w
    (hξ_lim.comp ((hφ₂.comp hφ₃).comp hφ₄).tendsto_atTop)
    (hdist.comp hψ.tendsto_atTop)
    (hw_lim.comp hφ₄.tendsto_atTop)
    (half_pos hε)
  have hev2 := eventually_busemann_div_ge o
    (fun k => (ρ (hSeq (ψ k)))⁻¹ o)
    (fun k => isoActBoundary ((ρ (hSeq (ψ k)))⁻¹) (wSeq (ψ k))) ξ' w'
    (hξ'_lim.comp (hφ₃.comp hφ₄).tendsto_atTop)
    (by simpa only [Function.comp_def, dist_inv_apply_self] using hdist.comp hψ.tendsto_atTop)
    hw'_lim
    (half_pos hε)
  have hev3 : ∀ᶠ k in atTop, 0 < dist o (ρ (hSeq (ψ k)) o) :=
    (hdist.comp hψ.tendsto_atTop).eventually_gt_atTop 0
  obtain ⟨k, ⟨hk1, hk2⟩, hk3⟩ := ((hev1.and hev2).and hev3).exists
  have hang1 : angDist o w ξ = Real.pi / 2 := by
    rw [angDist_symm]; exact horth ξ hξ_mem w hw
  have hang2 : angDist o w' ξ' = Real.pi / 2 := by
    rw [angDist_symm]; exact horth ξ' hξ'_mem w' hw'
  rw [hang1, Real.cos_pi_div_two, neg_zero, zero_sub] at hk1
  rw [hang2, Real.cos_pi_div_two, neg_zero, zero_sub, dist_inv_apply_self] at hk2
  have hcoc : busemann o (isoActBoundary ((ρ (hSeq (ψ k)))⁻¹) (wSeq (ψ k)))
      ((ρ (hSeq (ψ k)))⁻¹ o) = -busemann o (wSeq (ψ k)) (ρ (hSeq (ψ k)) o) := by
    have hc := busemann_cocycle o (wSeq (ψ k)) (ρ (hSeq (ψ k))) ((ρ (hSeq (ψ k)))⁻¹ o)
    rw [IsometryEquiv.apply_inv_self, busemann_self] at hc
    linarith
  rw [hcoc] at hk2
  have hlo : -(ε / 2) * dist o (ρ (hSeq (ψ k)) o) ≤
      busemann o (wSeq (ψ k)) (ρ (hSeq (ψ k)) o) := (le_div_iff₀ hk3).1 hk1
  have hhi : busemann o (wSeq (ψ k)) (ρ (hSeq (ψ k)) o) ≤
      (ε / 2) * dist o (ρ (hSeq (ψ k)) o) := by
    have hk2' : -(ε / 2) ≤
        (-busemann o (wSeq (ψ k)) (ρ (hSeq (ψ k)) o)) / dist o (ρ (hSeq (ψ k)) o) := hk2
    have hmul : -(ε / 2) * dist o (ρ (hSeq (ψ k)) o) ≤
        -busemann o (wSeq (ψ k)) (ρ (hSeq (ψ k)) o) := (le_div_iff₀ hk3).1 hk2'
    linarith
  have habs : |busemann o (wSeq (ψ k)) (ρ (hSeq (ψ k)) o)| ≤
      (ε / 2) * dist o (ρ (hSeq (ψ k)) o) :=
    abs_le.2 ⟨by linarith, hhi⟩
  have hnn : (0 : ℝ) ≤ (ψ k : ℝ) := Nat.cast_nonneg _
  nlinarith [hgt (ψ k)]

/-- **Proposition 3.4** (Orthogonality-or-free-subgroup and uniform sublinearity on compact
antipodal sets, version 1). Uses the direct proof `pi_convergence_of_moving_seq`,
`exists_disjoint_pair_of_infinite_orbits`, and `containsF2_of_four_set_pingPong`. -/
theorem prop_3_4_orthog_or_free
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    (ρ : H →* (X ≃ᵢ X)) (o : X)
    (K : Set (VisualBoundary X))
    (hK_ne : K.Nonempty)
    (hK_comp : @IsCompact _ (visualBoundaryTopology o) K)
    (hK_inv : ∀ h : H, ∀ w ∈ K, isoActBoundary (ρ h) w ∈ K)
    (hK_anti : PairwiseAntipodal o K)
    (hK_nofin : ∀ w ∈ K, ¬ (Set.range (fun h : H => isoActBoundary (ρ h) w)).Finite)
    (hBH99 : BH99TitsCAT1Input o) :
    ContainsF2 H ∨
    ((∀ ξ ∈ visualLimitSet ρ o, ∀ w ∈ K, angDist o ξ w = Real.pi / 2) ∧
     (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ h : H, ∀ w ∈ K,
       |busemann o w (ρ h o)| ≤ ε * dist o (ρ h o) + R)) := by
  by_cases hF2 : ContainsF2 H
  · exact Or.inl hF2
  · have horth := prop_3_4_part1 ρ o K hK_ne hK_comp hK_inv hK_anti hK_nofin hBH99 hF2
    exact Or.inr ⟨horth, prop_3_4_part2 ρ o K hK_comp hK_inv horth⟩

/-! ### 4. Private helpers: inverse-stationarity, Markov operator, and averaged Busemann function -/

private theorem stationary_inv_measure_eq
    {X H : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    (ρ : H →* (X ≃ᵢ X)) (o : X) (μ : SymmetricFinSuppGenProb H)
    {K : Set (VisualBoundary X)}
    {lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o))}
    (hstat : IsStationaryProbOn ρ o μ K lam) :
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
    letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
    ∑ h ∈ μ.support, ENNReal.ofReal (μ.prob h) • Measure.map (isoActBoundary (ρ h⁻¹)) lam =
      lam := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : BorelSpace (VisualBoundary X) := ⟨rfl⟩
  refine Measure.ext fun B hB => ?_
  rw [Measure.finsetSum_apply]
  trans ∑ h ∈ μ.support, ENNReal.ofReal (μ.prob h) * lam ((isoActBoundary (ρ h)) ⁻¹' B)
  · refine Finset.sum_nbij' (fun h : H => h⁻¹) (fun h : H => h⁻¹)
      (fun h hh => (μ.mem_support_iff h⁻¹).2 ((μ.symm h).symm ▸ (μ.mem_support_iff h).1 hh))
      (fun h hh => (μ.mem_support_iff h⁻¹).2 ((μ.symm h).symm ▸ (μ.mem_support_iff h).1 hh))
      (fun h _ => inv_inv h)
      (fun h _ => inv_inv h)
      (fun h _ => ?_)
    have hm : Measurable (isoActBoundary (ρ h⁻¹)) := (continuous_isoActBoundary o (ρ h⁻¹)).measurable
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hm hB, μ.symm]
  · exact hstat.2.2 B hB

private theorem stationary_inv_sum_integral
    {X H : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    (ρ : H →* (X ≃ᵢ X)) (o : X) (μ : SymmetricFinSuppGenProb H)
    {K : Set (VisualBoundary X)}
    {lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o))}
    (hstat : IsStationaryProbOn ρ o μ K lam)
    {f : VisualBoundary X → ℝ}
    (hf : @Integrable _ _ _ _ (@borel _ (visualBoundaryTopology o)) f lam) :
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
    letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
    ∑ h ∈ μ.support, μ.prob h * ∫ w : VisualBoundary X, f (isoActBoundary (ρ h⁻¹) w) ∂lam =
      ∫ w : VisualBoundary X, f w ∂lam := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : BorelSpace (VisualBoundary X) := ⟨rfl⟩
  have hmeq := stationary_inv_measure_eq ρ o μ hstat
  have hf' : Integrable f
      (∑ h ∈ μ.support, ENNReal.ofReal (μ.prob h) • Measure.map (isoActBoundary (ρ h⁻¹)) lam) := by
    rwa [hmeq]
  calc ∑ h ∈ μ.support, μ.prob h * ∫ w, f (isoActBoundary (ρ h⁻¹) w) ∂lam
    _ = ∑ h ∈ μ.support,
          ∫ w, f w ∂(ENNReal.ofReal (μ.prob h) • Measure.map (isoActBoundary (ρ h⁻¹)) lam) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [integral_smul_measure, ENNReal.toReal_ofReal (μ.prob_nonneg h), smul_eq_mul]
        congr 1
        exact ((isoActHomeomorph o (ρ h⁻¹)).isClosedEmbedding.integral_map f).symm
    _ = ∫ w, f w ∂(∑ h ∈ μ.support,
          ENNReal.ofReal (μ.prob h) • Measure.map (isoActBoundary (ρ h⁻¹)) lam) :=
        (integral_finsetSum_measure (integrable_finsetSum_measure.1 hf')).symm
    _ = ∫ w, f w ∂lam := by rw [hmeq]

private theorem integrable_busemann
    {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o x : X) (lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)))
    [hfin : @IsFiniteMeasure _ (@borel _ (visualBoundaryTopology o)) lam] :
    @Integrable _ _ _ _ (@borel _ (visualBoundaryTopology o))
      (fun w : VisualBoundary X => busemann o w x) lam := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : BorelSpace (VisualBoundary X) := ⟨rfl⟩
  exact Integrable.of_bound (continuous_busemann_boundary o x).aestronglyMeasurable (dist o x)
    (Filter.Eventually.of_forall fun w => (Real.norm_eq_abs _).trans_le (abs_busemann_le o w x))

private theorem integrable_busemann_comp_iso
    {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o x : X) (g : X ≃ᵢ X)
    (lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)))
    [hfin : @IsFiniteMeasure _ (@borel _ (visualBoundaryTopology o)) lam] :
    @Integrable _ _ _ _ (@borel _ (visualBoundaryTopology o))
      (fun w : VisualBoundary X => busemann o (isoActBoundary g w) x) lam := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : BorelSpace (VisualBoundary X) := ⟨rfl⟩
  have hcont : Continuous (fun w : VisualBoundary X => busemann o (isoActBoundary g w) x) :=
    (continuous_busemann_boundary o x).comp (continuous_isoActBoundary o g)
  exact Integrable.of_bound hcont.aestronglyMeasurable (dist o x)
    (Filter.Eventually.of_forall fun w =>
      (Real.norm_eq_abs _).trans_le (abs_busemann_le o (isoActBoundary g w) x))

/-- **Basepoint invariance of `avgBusemannDrift`** (Section 3.3 of the paper):
for any symmetric finite-support probability `μ`, `μ`-stationary `λ`, and `p, q : X`,
`∑ h ∈ μ.support, μ.prob h * ∫ w, busemann q w (ρ h q) ∂lam = avgBusemannDrift ρ p μ lam`. -/
theorem avgBusemannDrift_basepoint_indep
    {X H : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    (ρ : H →* (X ≃ᵢ X)) (p q : X) (μ : SymmetricFinSuppGenProb H)
    (K : Set (VisualBoundary X))
    (lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology p)))
    (hstat : IsStationaryProbOn ρ p μ K lam) :
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology p
    letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
    ∑ h ∈ μ.support, μ.prob h * ∫ w : VisualBoundary X, busemann q w (ρ h q) ∂lam =
      avgBusemannDrift ρ p μ lam := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology p
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : IsProbabilityMeasure lam := hstat.1
  have hterm : ∀ h : H,
      ∫ w : VisualBoundary X, busemann q w (ρ h q) ∂lam =
        (∫ w, busemann p (isoActBoundary (ρ h⁻¹) w) q ∂lam +
          ∫ w, busemann p w (ρ h p) ∂lam) -
          ∫ w, busemann p w q ∂lam := by
    intro h
    have hpt : (fun w : VisualBoundary X => busemann q w (ρ h q)) =
        fun w => (busemann p (isoActBoundary (ρ h⁻¹) w) q + busemann p w (ρ h p)) -
          busemann p w q := by
      ext w
      rw [busemann_change_basepoint p q w (ρ h q), busemann_cocycle p w (ρ h) q, ← map_inv]
    rw [hpt, integral_sub
      ((integrable_busemann_comp_iso p q (ρ h⁻¹) lam).fun_add (integrable_busemann p (ρ h p) lam))
      (integrable_busemann p q lam),
      integral_add (integrable_busemann_comp_iso p q (ρ h⁻¹) lam)
        (integrable_busemann p (ρ h p) lam)]
  calc ∑ h ∈ μ.support, μ.prob h * ∫ w : VisualBoundary X, busemann q w (ρ h q) ∂lam
    _ = ∑ h ∈ μ.support,
          (μ.prob h * ∫ w, busemann p (isoActBoundary (ρ h⁻¹) w) q ∂lam +
           μ.prob h * ∫ w, busemann p w (ρ h p) ∂lam -
           μ.prob h * ∫ w, busemann p w q ∂lam) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [hterm h]
        ring
    _ = (∑ h ∈ μ.support, μ.prob h * ∫ w, busemann p (isoActBoundary (ρ h⁻¹) w) q ∂lam) +
        (∑ h ∈ μ.support, μ.prob h * ∫ w, busemann p w (ρ h p) ∂lam) -
        (∑ h ∈ μ.support, μ.prob h) * ∫ w, busemann p w q ∂lam := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = ∫ w, busemann p w q ∂lam + avgBusemannDrift ρ p μ lam -
        1 * ∫ w, busemann p w q ∂lam := by
        rw [stationary_inv_sum_integral ρ p μ hstat (integrable_busemann p q lam),
          μ.sum_eq_one, avgBusemannDrift]
    _ = avgBusemannDrift ρ p μ lam := by ring

/-! ### 5. Private helpers for Theorem 1.2 -/

private def iterMarkov {X H : Type*} [MetricSpace X] [Group H] (ρ : H →* (X ≃ᵢ X))
    (μ : SymmetricFinSuppGenProb H) : ℕ → (X → ℝ) → X → ℝ
  | 0, f, x => f x
  | n + 1, f, x => ∑ h ∈ μ.support, μ.prob h * iterMarkov ρ μ n f (ρ h x)

private theorem iterMarkov_drift {X H : Type*} [MetricSpace X] [Group H] (ρ : H →* (X ≃ᵢ X))
    (μ : SymmetricFinSuppGenProb H) {f : X → ℝ} {κ : ℝ}
    (hdrift : ∀ x : X, ∑ h ∈ μ.support, μ.prob h * f (ρ h x) = f x + κ) :
    ∀ (n : ℕ) (x : X), iterMarkov ρ μ n f x = f x + (n : ℝ) * κ
  | 0, x => by simp [iterMarkov]
  | n + 1, x => by
    calc iterMarkov ρ μ (n + 1) f x
      _ = ∑ h ∈ μ.support, μ.prob h * (f (ρ h x) + (n : ℝ) * κ) := by
          simp only [iterMarkov, iterMarkov_drift ρ μ hdrift n]
      _ = (∑ h ∈ μ.support, μ.prob h * f (ρ h x)) +
            (∑ h ∈ μ.support, μ.prob h) * ((n : ℝ) * κ) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = (f x + κ) + 1 * ((n : ℝ) * κ) := by rw [hdrift x, μ.sum_eq_one]
      _ = f x + ((n + 1 : ℕ) : ℝ) * κ := by push_cast; ring

private theorem iterMarkov_ge_of_bddBelow {X H : Type*} [MetricSpace X] [Group H] (ρ : H →* (X ≃ᵢ X))
    (μ : SymmetricFinSuppGenProb H) {V : Set X}
    (hV_inv : ∀ h : H, ∀ x ∈ V, ρ h x ∈ V) {f : X → ℝ} {m₀ : ℝ}
    (hbdd : ∀ x ∈ V, m₀ ≤ f x) :
    ∀ (n : ℕ), ∀ x ∈ V, m₀ ≤ iterMarkov ρ μ n f x
  | 0, x, hx => hbdd x hx
  | n + 1, x, hx => by
    calc m₀ = 1 * m₀ := (one_mul m₀).symm
      _ = (∑ h ∈ μ.support, μ.prob h) * m₀ := by rw [μ.sum_eq_one]
      _ = ∑ h ∈ μ.support, μ.prob h * m₀ := Finset.sum_mul _ _ _
      _ ≤ ∑ h ∈ μ.support, μ.prob h * iterMarkov ρ μ n f (ρ h x) :=
          Finset.sum_le_sum fun h _ =>
            mul_le_mul_of_nonneg_left
              (iterMarkov_ge_of_bddBelow ρ μ hV_inv hbdd n (ρ h x) (hV_inv h x hx))
              (μ.prob_nonneg h)

private theorem iterMarkov_abs_le_of_sublinear
    {X H : Type*} [MetricSpace X] [Group H] (ρ : H →* (X ≃ᵢ X))
    (μ : SymmetricFinSuppGenProb H) (o : X) {f : X → ℝ} {ε R : ℝ}
    (hε : 0 < ε)
    (hf_sub : ∀ h : H, |f (ρ h o)| ≤ ε * dist o (ρ h o) + R) :
    ∀ (n : ℕ) (h : H),
      |iterMarkov ρ μ n f (ρ h o)| ≤
        ε * (dist o (ρ h o) + (n : ℝ) * (∑ s ∈ μ.support, μ.prob s * dist o (ρ s o))) + R
  | 0, h => by simpa [iterMarkov] using hf_sub h
  | n + 1, h => by
    let M : ℝ := ∑ s ∈ μ.support, μ.prob s * dist o (ρ s o)
    calc |iterMarkov ρ μ (n + 1) f (ρ h o)|
      _ ≤ ∑ s ∈ μ.support, |μ.prob s * iterMarkov ρ μ n f (ρ s (ρ h o))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s ∈ μ.support, μ.prob s * |iterMarkov ρ μ n f (ρ (s * h) o)| := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [abs_mul, abs_of_nonneg (μ.prob_nonneg s), map_mul, IsometryEquiv.mul_apply]
      _ ≤ ∑ s ∈ μ.support, μ.prob s *
            (ε * (dist o (ρ s o) + dist o (ρ h o) + (n : ℝ) * M) + R) := by
          refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (μ.prob_nonneg s)
          have htri : dist o (ρ (s * h) o) ≤ dist o (ρ s o) + dist o (ρ h o) := by
            rw [map_mul, IsometryEquiv.mul_apply]
            calc dist o (ρ s (ρ h o))
              _ ≤ dist o (ρ s o) + dist (ρ s o) (ρ s (ρ h o)) := dist_triangle _ _ _
              _ = dist o (ρ s o) + dist o (ρ h o) := by rw [(ρ s).isometry.dist_eq]
          have ih := iterMarkov_abs_le_of_sublinear ρ μ o hε hf_sub n (s * h)
          nlinarith [mul_le_mul_of_nonneg_left htri hε.le]
      _ = ε * M + (∑ s ∈ μ.support, μ.prob s) *
            (ε * (dist o (ρ h o) + (n : ℝ) * M) + R) := by
          trans ∑ s ∈ μ.support, (ε * (μ.prob s * dist o (ρ s o)) +
              μ.prob s * (ε * (dist o (ρ h o) + (n : ℝ) * M) + R))
          · refine Finset.sum_congr rfl fun s _ => by ring
          · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = ε * M + 1 * (ε * (dist o (ρ h o) + (n : ℝ) * M) + R) := by rw [μ.sum_eq_one]
      _ = ε * (dist o (ρ h o) + ((n + 1 : ℕ) : ℝ) * M) + R := by push_cast; ring

private theorem tendsto_nat_add_one_atTop :
    Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt b
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
  linarith

private theorem tendsto_const_div_nat_add_one (c : ℝ) :
    Tendsto (fun n : ℕ => c / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (|c| / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hNn : (N : ℝ) < (n : ℝ) + 1 := by
    have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
    linarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn1, div_lt_iff₀ hn1]
  have hcε : |c| < (N : ℝ) * ε := (div_lt_iff₀ hε).1 hN
  nlinarith

private theorem tendsto_integral_seq_of_dominated
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {fs : ℕ → α → ℝ} {f : α → ℝ} (bound : α → ℝ)
    (hfs : ∀ n, AEStronglyMeasurable (fs n) μ) (hbound_int : Integrable bound μ)
    (h_bound : ∀ n, ∀ᵐ a ∂μ, ‖fs n a‖ ≤ bound a)
    (h_lim : ∀ᵐ a ∂μ, Tendsto (fun n => fs n a) atTop (𝓝 (f a))) :
    Tendsto (fun n => ∫ a, fs n a ∂μ) atTop (𝓝 (∫ a, f a ∂μ)) := by
  simp only [integral_eq_setToFun]
  exact tendsto_setToFun_of_dominated_convergence (dominatedFinMeasAdditive_weightedSMul μ)
    bound hfs hbound_int h_bound h_lim

private theorem isPointAt_rayFrom
    {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (p : X) (η : VisualBoundary X) {s t u : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    IsPointAt (rayFrom p η s) (rayFrom p η t) u (rayFrom p η ((1 - u) * s + u * t)) := by
  haveI : Cslib.CompleteCAT0Space X := toCslibCAT0
  have hmid0 : 0 ≤ (1 - u) * s + u * t := by nlinarith
  have hsmid : s - ((1 - u) * s + u * t) ≤ 0 := by nlinarith
  have hmidt : ((1 - u) * s + u * t) - t ≤ 0 := by nlinarith
  have hst0 : s - t ≤ 0 := by linarith
  refine isPointAt_iff_cslib.2 (Cslib.CAT0.isPointAt_of_dist hu0 hu1 ?_ ?_)
  · rw [rayFrom_isometric p η hs hmid0, rayFrom_isometric p η hs (hs.trans hst),
      abs_of_nonpos hsmid, abs_of_nonpos hst0]
    ring
  · rw [rayFrom_isometric p η hmid0 (hs.trans hst), rayFrom_isometric p η hs (hs.trans hst),
      abs_of_nonpos hmidt, abs_of_nonpos hst0]
    ring

private theorem apply_decreasing_sublevel_center
    {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    {V : Set X} {o : X} (ho : o ∈ V)
    (hV_closed : IsClosed V) (hV_conv : IsGeodConvex V)
    (hV_dim : HasFiniteGeomTitsDim o V)
    (hBH99 : BH99TitsCAT1Input o) (hJung : MCF26JungCenterInput o V)
    (C : ℕ → Set X) (hC_sub : ∀ n, C n ⊆ V)
    (hC_ne : ∀ n, (C n).Nonempty) (hC_closed : ∀ n, IsClosed (C n))
    (hC_conv : ∀ n, IsGeodConvex (C n)) (hC_anti : Antitone C)
    (hC_empty : (⋂ n, C n) = ∅) :
    ∃ c ∈ idealBoundary V,
      ∀ g : X ≃ᵢ X,
        (∀ ξ, ξ ∈ (⋂ n, idealBoundary (C n)) ↔
          isoActBoundary g ξ ∈ (⋂ n, idealBoundary (C n))) →
        isoActBoundary g c = c := by
  obtain ⟨_, _, c, _, hcV, hc_fix⟩ := decreasing_sublevel_center ho hV_closed hV_conv hV_dim
    hBH99 hJung C hC_sub hC_ne hC_closed hC_conv hC_anti hC_empty
    tendsto_busemann
    (fun p q ξ x => busemann_change_basepoint q p ξ x)
    busemann_self
    (fun p ξ {_ _ _ _} hu hb => busemann_convex p ξ hu hb)
    abs_busemann_sub_le
    (fun p ξ η => tendsto_busemann_ray_slope p p ξ η)
  exact ⟨c, hcV, hc_fix⟩

private theorem apply_const_of_convex_harmonic
    {X H : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    (ρ : H →* (X ≃ᵢ X)) (μ : SymmetricFinSuppGenProb H)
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
    (hF_harm : ∀ x ∈ V, ∑ h ∈ μ.support, μ.prob h * F (ρ h x) = F x) :
    ∀ x ∈ V, F x = F o :=
  const_of_convex_harmonic ρ μ ho hV_min hV_dim hV_nofix hBH99 hJung F
    hF_cont hF_conv hF_bdd hF_harm
    tendsto_busemann
    (fun p q ξ x => busemann_change_basepoint q p ξ x)
    busemann_self
    (fun p ξ {_ _ _ _} hu hb => busemann_convex p ξ hu hb)
    abs_busemann_sub_le
    (fun p ξ η => tendsto_busemann_ray_slope p p ξ η)

private theorem eq_zero_on_topSupport_of_integral_eq_zero
    {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)))
    {f : VisualBoundary X → ℝ} :
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
    letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
    Continuous f →
    Integrable f lam →
    (∀ᵐ w ∂lam, 0 ≤ f w) →
    (∫ w, f w ∂lam) = 0 →
    ∀ w ∈ topSupport o lam, f w = 0 := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  intro hf_cont hf_int hf_nn hzero
  have hae : f =ᵐ[lam] 0 := (integral_eq_zero_iff_of_nonneg_ae hf_nn hf_int).1 hzero
  have hnull : lam (f ⁻¹' ({(0 : ℝ)}ᶜ)) = 0 := ae_iff.1 hae
  have hopen : IsOpen (f ⁻¹' ({(0 : ℝ)}ᶜ)) := isClosed_singleton.isOpen_compl.preimage hf_cont
  intro w hw
  by_contra hne
  exact (hw _ hopen hne).ne' hnull

private noncomputable def avgBusemannFun {X : Type*} [MetricSpace X]
    (o : X) (lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)))
    (x : X) : ℝ :=
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  ∫ w : VisualBoundary X, busemann o w x ∂lam

private theorem avgBusemannFun_base {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X)
    (lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o))) :
    avgBusemannFun o lam o = 0 := by
  simp [avgBusemannFun, busemann_self]

private theorem abs_avgBusemannFun_sub_le {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X)
    (lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)))
    (hprob : @IsProbabilityMeasure _ (@borel _ (visualBoundaryTopology o)) lam)
    (x y : X) :
    |avgBusemannFun o lam x - avgBusemannFun o lam y| ≤ dist x y := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : IsProbabilityMeasure lam := hprob
  have hsub : avgBusemannFun o lam x - avgBusemannFun o lam y =
      ∫ w, (busemann o w x - busemann o w y) ∂lam :=
    (integral_sub (integrable_busemann o x lam) (integrable_busemann o y lam)).symm
  rw [hsub]
  have h1 := norm_integral_le_of_norm_le_const (μ := lam) (C := dist x y)
    (Filter.Eventually.of_forall fun w =>
      (Real.norm_eq_abs _).trans_le (abs_busemann_sub_le o w x y))
  simpa [Real.norm_eq_abs, measureReal_def] using h1

private theorem continuous_avgBusemannFun {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X)
    (lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)))
    (hprob : @IsProbabilityMeasure _ (@borel _ (visualBoundaryTopology o)) lam) :
    Continuous (avgBusemannFun o lam) :=
  Metric.continuous_iff.2 fun y ε hε =>
    ⟨ε, hε, fun x hx =>
      (Real.dist_eq _ _).trans_lt ((abs_avgBusemannFun_sub_le o lam hprob x y).trans_lt hx)⟩

private theorem avgBusemannFun_convex {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X)
    (lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)))
    (hprob : @IsProbabilityMeasure _ (@borel _ (visualBoundaryTopology o)) lam)
    {x y b : X} {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hb : IsPointAt x y u b) :
    avgBusemannFun o lam b ≤
      (1 - u) * avgBusemannFun o lam x + u * avgBusemannFun o lam y := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : IsProbabilityMeasure lam := hprob
  have hx_int := integrable_busemann o x lam
  have hy_int := integrable_busemann o y lam
  have hb_int := integrable_busemann o b lam
  calc avgBusemannFun o lam b
    _ ≤ ∫ w, ((1 - u) * busemann o w x + u * busemann o w y) ∂lam :=
        integral_mono hb_int ((hx_int.const_mul (1 - u)).fun_add (hy_int.const_mul u))
          (fun w => busemann_convex o w hu hb)
    _ = (1 - u) * avgBusemannFun o lam x + u * avgBusemannFun o lam y := by
        rw [integral_add (hx_int.const_mul (1 - u)) (hy_int.const_mul u),
          integral_const_mul, integral_const_mul, avgBusemannFun, avgBusemannFun]

private theorem avgBusemannFun_markov
    {X H : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    (ρ : H →* (X ≃ᵢ X)) (o : X) (μ : SymmetricFinSuppGenProb H)
    {K : Set (VisualBoundary X)}
    {lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o))}
    (hstat : IsStationaryProbOn ρ o μ K lam) (x : X) :
    ∑ h ∈ μ.support, μ.prob h * avgBusemannFun o lam (ρ h x) =
      avgBusemannFun o lam x + avgBusemannDrift ρ o μ lam := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : IsProbabilityMeasure lam := hstat.1
  have hterm : ∀ h : H, avgBusemannFun o lam (ρ h x) =
      (∫ w, busemann o (isoActBoundary (ρ h⁻¹) w) x ∂lam) +
      (∫ w, busemann o w (ρ h o) ∂lam) := by
    intro h
    have hpt : (fun w : VisualBoundary X => busemann o w (ρ h x)) =
        fun w => busemann o (isoActBoundary (ρ h⁻¹) w) x + busemann o w (ρ h o) := by
      ext w
      rw [busemann_cocycle o w (ρ h) x, ← map_inv]
    change ∫ w, busemann o w (ρ h x) ∂lam = _
    rw [hpt, integral_add (integrable_busemann_comp_iso o x (ρ h⁻¹) lam)
      (integrable_busemann o (ρ h o) lam)]
  calc ∑ h ∈ μ.support, μ.prob h * avgBusemannFun o lam (ρ h x)
    _ = (∑ h ∈ μ.support, μ.prob h * ∫ w, busemann o (isoActBoundary (ρ h⁻¹) w) x ∂lam) +
        (∑ h ∈ μ.support, μ.prob h * ∫ w, busemann o w (ρ h o) ∂lam) := by
        simp_rw [hterm, mul_add, Finset.sum_add_distrib]
    _ = avgBusemannFun o lam x + avgBusemannDrift ρ o μ lam := by
        rw [stationary_inv_sum_integral ρ o μ hstat (integrable_busemann o x lam),
          avgBusemannFun, avgBusemannDrift]

private theorem ae_angDist_ge_halfPi
    {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) {K : Set (VisualBoundary X)}
    (hK_comp : @IsCompact _ (visualBoundaryTopology o) K)
    (hK_anti : PairwiseAntipodal o K)
    {lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o))}
    (hprob_supp : lam Kᶜ = 0)
    (hlam_nonatom : IsNonatomicMeasure o lam)
    (hBH99 : BH99TitsCAT1Input o)
    (η : VisualBoundary X) :
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
    letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
    ∀ᵐ w ∂lam, Real.pi / 2 ≤ angDist o w η := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : T2Space (VisualBoundary X) := t2Space_visualBoundaryTopology o
  let A := topSupport o lam
  have hAK : A ⊆ K := topSupport_subset_of_closed o hK_comp.isClosed hprob_supp
  rw [ae_iff]
  have hsub : {w : VisualBoundary X | ¬ (Real.pi / 2 ≤ angDist o w η)} ⊆
      {w ∈ A | angDist o w η < Real.pi / 2} ∪ Aᶜ := by
    intro w hw
    by_cases hwA : w ∈ A
    · exact Or.inl ⟨hwA, lt_of_not_ge hw⟩
    · exact Or.inr hwA
  refine measure_mono_null hsub (measure_union_null ?_ (measure_compl_topSupport o lam))
  rcases Set.eq_empty_or_nonempty {w ∈ A | angDist o w η < Real.pi / 2} with hemp | ⟨w₀, hw₀A, hw₀lt⟩
  · simp [hemp]
  · refine measure_mono_null (t := {w₀}) (fun w ⟨hwA, hwlt⟩ => ?_) (hlam_nonatom w₀)
    rw [Set.mem_singleton_iff]
    rw [angDist_symm o w₀ η] at hw₀lt
    rw [angDist_symm o w η] at hwlt
    exact (antipodal_eq_of_lt_le hBH99 hK_anti (hAK hw₀A) (hAK hwA) hw₀lt hwlt.le).symm

private theorem ae_neg_cos_angDist_nonneg
    {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) {K : Set (VisualBoundary X)}
    (hK_comp : @IsCompact _ (visualBoundaryTopology o) K)
    (hK_anti : PairwiseAntipodal o K)
    {lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o))}
    (hprob_supp : lam Kᶜ = 0)
    (hlam_nonatom : IsNonatomicMeasure o lam)
    (hBH99 : BH99TitsCAT1Input o)
    (η : VisualBoundary X) :
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
    letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
    ∀ᵐ w ∂lam, 0 ≤ -Real.cos (angDist o w η) := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  filter_upwards [ae_angDist_ge_halfPi o hK_comp hK_anti hprob_supp hlam_nonatom hBH99 η] with w hw
  have hcos : Real.cos (angDist o w η) ≤ Real.cos (Real.pi / 2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi Real.pi_div_two_pos.le (angDist_le_pi o w η) hw
  rw [Real.cos_pi_div_two] at hcos
  linarith

private theorem integrable_neg_cos_angDist
    {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (η : VisualBoundary X)
    (lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)))
    [hfin : @IsFiniteMeasure _ (@borel _ (visualBoundaryTopology o)) lam] :
    @Integrable _ _ _ _ (@borel _ (visualBoundaryTopology o))
      (fun w : VisualBoundary X => -Real.cos (angDist o w η)) lam := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : BorelSpace (VisualBoundary X) := ⟨rfl⟩
  have hm : Measurable (fun w : VisualBoundary X => -Real.cos (angDist o w η)) :=
    (continuous_neg.comp Real.continuous_cos).measurable.comp
      (lowerSemicontinuous_angDist_left o η).measurable
  exact Integrable.of_bound hm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_neg]
      exact Real.abs_cos_le_one _)

private theorem tendsto_avgBusemannFun_ray_slope_nat
    {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o p : X) (η : VisualBoundary X)
    (lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)))
    (hprob : @IsProbabilityMeasure _ (@borel _ (visualBoundaryTopology o)) lam) :
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
    letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
    Tendsto (fun n : ℕ => avgBusemannFun o lam (rayFrom p η ((n : ℝ) + 1)) / ((n : ℝ) + 1))
      atTop (𝓝 (∫ w, -Real.cos (angDist o w η) ∂lam)) := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : BorelSpace (VisualBoundary X) := ⟨rfl⟩
  haveI : IsProbabilityMeasure lam := hprob
  let fs : ℕ → VisualBoundary X → ℝ :=
    fun n w => busemann o w (rayFrom p η ((n : ℝ) + 1)) / ((n : ℝ) + 1)
  have hfs_meas : ∀ n, AEStronglyMeasurable (fs n) lam := fun n =>
    ((continuous_busemann_boundary o (rayFrom p η ((n : ℝ) + 1))).div_const
      ((n : ℝ) + 1)).aestronglyMeasurable
  have hfs_bnd : ∀ n, ∀ᵐ w ∂lam, ‖fs n w‖ ≤ dist o p + 1 := by
    intro n
    refine Filter.Eventually.of_forall fun w => ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
    have hb : |busemann o w (rayFrom p η ((n : ℝ) + 1))| ≤
        dist o (rayFrom p η ((n : ℝ) + 1)) := abs_busemann_le o w _
    have hd : dist o (rayFrom p η ((n : ℝ) + 1)) ≤ dist o p + ((n : ℝ) + 1) := by
      calc dist o (rayFrom p η ((n : ℝ) + 1))
        _ ≤ dist o p + dist p (rayFrom p η ((n : ℝ) + 1)) := dist_triangle _ _ _
        _ = dist o p + ((n : ℝ) + 1) := by rw [dist_base_rayFrom p η hn0.le]
    have hdp : 0 ≤ dist o p := dist_nonneg
    nlinarith
  have hfs_lim : ∀ᵐ w ∂lam, Tendsto (fun n => fs n w) atTop
      (𝓝 (-Real.cos (angDist o w η))) :=
    Filter.Eventually.of_forall fun w =>
      (tendsto_busemann_ray_slope o p w η).comp tendsto_nat_add_one_atTop
  have hdom := tendsto_integral_seq_of_dominated (fun _ => dist o p + 1)
    hfs_meas (integrable_const (dist o p + 1)) hfs_bnd hfs_lim
  refine hdom.congr fun n => ?_
  change ∫ w, busemann o w (rayFrom p η ((n : ℝ) + 1)) / ((n : ℝ) + 1) ∂lam =
    (∫ w, busemann o w (rayFrom p η ((n : ℝ) + 1)) ∂lam) / ((n : ℝ) + 1)
  exact integral_div ((n : ℝ) + 1) _

private theorem avgBusemannFun_bddBelow_on_carrier
    {X H : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    (ρ : H →* (X ≃ᵢ X)) (μ : SymmetricFinSuppGenProb H)
    {V : Set X} {o : X} (ho : o ∈ V)
    (hV_min : IsMinimalCarrier ρ V)
    (hV_dim : HasFiniteGeomTitsDim o V)
    (hV_nofix : ∀ ξ ∈ idealBoundary V, ∃ h : H, isoActBoundary (ρ h) ξ ≠ ξ)
    {K : Set (VisualBoundary X)}
    (hK_comp : @IsCompact _ (visualBoundaryTopology o) K)
    (hK_anti : PairwiseAntipodal o K)
    {lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o))}
    (hlam_stat : IsStationaryProbOn ρ o μ K lam)
    (hlam_nonatom : IsNonatomicMeasure o lam)
    (hBH99 : BH99TitsCAT1Input o)
    (hJung : MCF26JungCenterInput o V) :
    ∃ m₀ : ℝ, ∀ x ∈ V, m₀ ≤ avgBusemannFun o lam x := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : BorelSpace (VisualBoundary X) := ⟨rfl⟩
  haveI : IsProbabilityMeasure lam := hlam_stat.1
  let F := avgBusemannFun o lam
  let A := topSupport o lam
  let Q : ℕ → Set X := fun m => {x ∈ V | F x ≤ -(m : ℝ)}
  by_cases hemp : ∃ m : ℕ, Q m = ∅
  · obtain ⟨m, hm⟩ := hemp
    refine ⟨-(m : ℝ), fun x hx => ?_⟩
    by_contra! hlt
    exact Set.eq_empty_iff_forall_notMem.1 hm x ⟨hx, hlt.le⟩
  · exfalso
    push_neg at hemp
    have hQ_sub : ∀ m, Q m ⊆ V := fun _ _ hx => hx.1
    have hQ_closed : ∀ m, IsClosed (Q m) := fun m =>
      hV_min.2.1.inter (isClosed_Iic.preimage (continuous_avgBusemannFun o lam hlam_stat.1))
    have hQ_conv : ∀ m, IsGeodConvex (Q m) := by
      intro m x hx y hy u hu b hb
      refine ⟨hV_min.2.2.1 x hx.1 y hy.1 u hu b hb, ?_⟩
      have hconv := avgBusemannFun_convex o lam hlam_stat.1 hu hb
      nlinarith [hu.1, hu.2, hx.2, hy.2]
    have hQ_anti : Antitone Q := fun m₁ m₂ hm x hx =>
      ⟨hx.1, hx.2.trans (neg_le_neg (Nat.cast_le.2 hm))⟩
    have hQ_empty : (⋂ m, Q m) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
      obtain ⟨m, hm⟩ := exists_nat_gt (-F x)
      have hxm : F x ≤ -(m : ℝ) := (Set.mem_iInter.1 hx m).2
      linarith
    let Z₀ : Set (VisualBoundary X) :=
      {η ∈ idealBoundary V | ∀ w ∈ A, angDist o w η ≤ Real.pi / 2}
    have hQ_bdry : ∀ m, idealBoundary (Q m) = Z₀ := by
      intro m
      ext η
      constructor
      · intro hη
        have hηV : η ∈ idealBoundary V := by
          rcases hη with ⟨r, hrQ, rfl⟩
          exact ⟨r, fun t ht => (hrQ t ht).1, rfl⟩
        refine ⟨hηV, ?_⟩
        by_contra! hbad
        obtain ⟨w₁, hw₁A, hw₁_gt⟩ := hbad
        obtain ⟨p, hp⟩ := hemp m
        have hrayQ : ∀ n : ℕ, F (rayFrom p η ((n : ℝ) + 1)) ≤ -(m : ℝ) := fun n =>
          (rayFrom_mem_of_mem_idealBoundary (hQ_closed m) (hQ_conv m) hp hη
            (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)).2
        have hle_seq : ∀ n : ℕ,
            F (rayFrom p η ((n : ℝ) + 1)) / ((n : ℝ) + 1) ≤ (-(m : ℝ)) / ((n : ℝ) + 1) :=
          fun n => div_le_div_of_nonneg_right (hrayQ n) (by positivity)
        have hslope_le : ∫ w, -Real.cos (angDist o w η) ∂lam ≤ 0 :=
          le_of_tendsto_of_tendsto'
            (tendsto_avgBusemannFun_ray_slope_nat o p η lam hlam_stat.1)
            (tendsto_const_div_nat_add_one (-(m : ℝ)))
            hle_seq
        let U : Set (VisualBoundary X) := (fun w => angDist o w η) ⁻¹' Set.Ioi (Real.pi / 2)
        have hU_open : IsOpen U :=
          (lowerSemicontinuous_angDist_left o η).isOpen_preimage (Real.pi / 2)
        have hU_pos : 0 < lam U := hw₁A U hU_open hw₁_gt
        have hU_supp : U ⊆ Function.support (fun w => -Real.cos (angDist o w η)) := by
          intro w hwU
          change Real.pi / 2 < angDist o w η at hwU
          have hlt_cos : Real.cos (angDist o w η) < Real.cos (Real.pi / 2) :=
            Real.strictAntiOn_cos
              ⟨by positivity, le_of_lt (by linarith [Real.pi_pos])⟩
              ⟨angDist_nonneg o w η, angDist_le_pi o w η⟩ hwU
          rw [Real.cos_pi_div_two] at hlt_cos
          rw [Function.mem_support]
          linarith
        have hslope_pos : 0 < ∫ w, -Real.cos (angDist o w η) ∂lam :=
          (integral_pos_iff_support_of_nonneg_ae
            (ae_neg_cos_angDist_nonneg o hK_comp hK_anti hlam_stat.2.1 hlam_nonatom hBH99 η)
            (integrable_neg_cos_angDist o η lam)).2
            (hU_pos.trans_le (measure_mono hU_supp))
        linarith
      · rintro ⟨hηV, hη_le⟩
        obtain ⟨p, hp⟩ := hemp m
        have hs_zero : ∫ w, -Real.cos (angDist o w η) ∂lam = 0 := by
          refine integral_eq_zero_of_ae ?_
          have haeA : ∀ᵐ w ∂lam, w ∈ A := mem_ae_iff.2 (measure_compl_topSupport o lam)
          filter_upwards [haeA,
            ae_angDist_ge_halfPi o hK_comp hK_anti hlam_stat.2.1 hlam_nonatom hBH99 η] with w hwA hwge
          have heq : angDist o w η = Real.pi / 2 := le_antisymm (hη_le w hwA) hwge
          simp [heq, Real.cos_pi_div_two]
        have hsec_lim : Tendsto
            (fun n : ℕ => (F (rayFrom p η ((n : ℝ) + 1)) - F p) / ((n : ℝ) + 1))
            atTop (𝓝 0) := by
          have h1 := (tendsto_avgBusemannFun_ray_slope_nat o p η lam hlam_stat.1).sub
            (tendsto_const_div_nat_add_one (F p))
          rw [hs_zero, sub_zero] at h1
          exact h1.congr fun n => by dsimp only [F]; ring
        have hray_in : ∀ t : ℝ, 0 ≤ t → rayFrom p η t ∈ Q m := by
          intro t ht
          have hmemV : rayFrom p η t ∈ V :=
            rayFrom_mem_of_mem_idealBoundary hV_min.2.1 hV_min.2.2.1 hp.1 hηV ht
          refine ⟨hmemV, ?_⟩
          rcases eq_or_lt_of_le ht with rfl | ht_pos
          · simpa only [rayFrom_zero] using hp.2
          · have hsec_le : ∀ᶠ n : ℕ in atTop,
                (F (rayFrom p η t) - F p) / t ≤
                  (F (rayFrom p η ((n : ℝ) + 1)) - F p) / ((n : ℝ) + 1) := by
              obtain ⟨N, hN⟩ := exists_nat_gt t
              filter_upwards [Filter.eventually_ge_atTop N] with n hn
              have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
              let T : ℝ := (n : ℝ) + 1
              have htT : t ≤ T := by linarith
              have hT_pos : 0 < T := lt_of_lt_of_le ht_pos htT
              have hu0 : 0 ≤ t / T := div_nonneg ht_pos.le hT_pos.le
              have hu1 : t / T ≤ 1 := (div_le_one hT_pos).2 htT
              have hpt : IsPointAt p (rayFrom p η T) (t / T) (rayFrom p η t) := by
                have h0 := isPointAt_rayFrom p η le_rfl hT_pos.le hu0 hu1
                have hlin : (1 - t / T) * 0 + (t / T) * T = t := by
                  rw [mul_zero, zero_add, div_mul_cancel₀ t hT_pos.ne']
                rwa [rayFrom_zero, hlin] at h0
              have hconv := avgBusemannFun_convex o lam hlam_stat.1 ⟨hu0, hu1⟩ hpt
              rw [div_le_div_iff₀ ht_pos hT_pos]
              have hmul := mul_le_mul_of_nonneg_left hconv hT_pos.le
              have halg : T * ((1 - t / T) * F p + (t / T) * F (rayFrom p η T)) =
                  (T - t) * F p + t * F (rayFrom p η T) := by
                have h1 : T * (t / T) = t := mul_div_cancel₀ t hT_pos.ne'
                calc T * ((1 - t / T) * F p + (t / T) * F (rayFrom p η T))
                  _ = (T - T * (t / T)) * F p + (T * (t / T)) * F (rayFrom p η T) := by ring
                  _ = (T - t) * F p + t * F (rayFrom p η T) := by rw [h1]
              nlinarith
            have hle0 : (F (rayFrom p η t) - F p) / t ≤ 0 :=
              le_of_tendsto_of_tendsto tendsto_const_nhds hsec_lim hsec_le
            have hsub0 : F (rayFrom p η t) - F p ≤ 0 := by
              have hmul0 := (div_le_iff₀ ht_pos).1 hle0
              nlinarith
            linarith [hp.2]
        exact ⟨rayFromRay p η, fun t ht => by rw [← rayFrom_eq_rayFromRay]; exact hray_in t ht,
          rayFromRay_mk p η⟩
    have hZ_eq : (⋂ m, idealBoundary (Q m)) = Z₀ := by
      simp_rw [hQ_bdry]
      exact Set.iInter_const Z₀
    have hZ₀_inv : ∀ (h : H) (ξ : VisualBoundary X),
        ξ ∈ Z₀ ↔ isoActBoundary (ρ h) ξ ∈ Z₀ := by
      intro h ξ
      have hA_inv := topSupport_invariant_of_stationary ρ o μ hlam_stat
      constructor
      · rintro ⟨hξV, hξA⟩
        refine ⟨(mem_idealBoundary_isoAct_iff ρ hV_min.2.2.2.1 h ξ).1 hξV, fun w hwA => ?_⟩
        have hw' : isoActBoundary (ρ h⁻¹) w ∈ A := hA_inv h⁻¹ w hwA
        have heq : angDist o w (isoActBoundary (ρ h) ξ) =
            angDist o (isoActBoundary (ρ h⁻¹) w) ξ := by
          rw [← angDist_isoAct o (ρ h⁻¹) w (isoActBoundary (ρ h) ξ), map_inv,
            isoActBoundary_inv_apply, ← map_inv]
        rw [heq]
        exact hξA _ hw'
      · rintro ⟨hξV, hξA⟩
        refine ⟨(mem_idealBoundary_isoAct_iff ρ hV_min.2.2.2.1 h ξ).2 hξV, fun w hwA => ?_⟩
        have hw' : isoActBoundary (ρ h) w ∈ A := hA_inv h w hwA
        rw [← angDist_isoAct o (ρ h) w ξ]
        exact hξA _ hw'
    obtain ⟨c, hcV, hc_fix⟩ := apply_decreasing_sublevel_center ho hV_min.2.1 hV_min.2.2.1
      hV_dim hBH99 hJung Q hQ_sub hemp hQ_closed hQ_conv hQ_anti hQ_empty
    obtain ⟨h, hh⟩ := hV_nofix c hcV
    refine hh (hc_fix (ρ h) fun ξ => ?_)
    rw [hZ_eq]
    exact hZ₀_inv h ξ

private theorem avgBusemannDrift_nonneg_proved
    {X H : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    (ρ : H →* (X ≃ᵢ X)) (μ : SymmetricFinSuppGenProb H)
    {V : Set X} {o : X} (ho : o ∈ V)
    (hV_min : IsMinimalCarrier ρ V)
    (hV_dim : HasFiniteGeomTitsDim o V)
    (hV_nofix : ∀ ξ ∈ idealBoundary V, ∃ h : H, isoActBoundary (ρ h) ξ ≠ ξ)
    {K : Set (VisualBoundary X)}
    (hK_comp : @IsCompact _ (visualBoundaryTopology o) K)
    (hK_anti : PairwiseAntipodal o K)
    {lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o))}
    (hlam_stat : IsStationaryProbOn ρ o μ K lam)
    (hlam_nonatom : IsNonatomicMeasure o lam)
    (hBH99 : BH99TitsCAT1Input o)
    (hJung : MCF26JungCenterInput o V) :
    0 ≤ avgBusemannDrift ρ o μ lam := by
  obtain ⟨m₀, hm₀⟩ := avgBusemannFun_bddBelow_on_carrier ρ μ ho hV_min hV_dim hV_nofix
    hK_comp hK_anti hlam_stat hlam_nonatom hBH99 hJung
  by_contra! hneg
  let κ := avgBusemannDrift ρ o μ lam
  have hκ_pos : 0 < -κ := neg_pos.2 hneg
  obtain ⟨N, hN⟩ := exists_nat_gt ((-m₀) / (-κ))
  have h1 := iterMarkov_ge_of_bddBelow ρ μ hV_min.2.2.2.1 hm₀ N o ho
  have h2 := iterMarkov_drift ρ μ (avgBusemannFun_markov ρ o μ hlam_stat) N o
  rw [h2, avgBusemannFun_base, zero_add] at h1
  have h3 : -m₀ < (N : ℝ) * (-κ) := (div_lt_iff₀ hκ_pos).1 hN
  nlinarith

private theorem sInf_image_add_const {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddBelow S) (δ : ℝ) :
    sInf ((fun u => u + δ) '' S) = sInf S + δ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨m, hm⟩ := hbdd
    have hbdd' : BddBelow ((fun u => u + δ) '' S) := by
      refine ⟨m + δ, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      linarith [hm hu]
    have hle : sInf ((fun u => u + δ) '' S) - δ ≤ sInf S :=
      le_csInf hne fun u hu => by linarith [csInf_le hbdd' ⟨u, hu, rfl⟩]
    linarith
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    linarith [csInf_le hbdd hu]

private theorem sSup_image_add_const {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S) (δ : ℝ) :
    sSup ((fun u => u + δ) '' S) = sSup S + δ := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    linarith [le_csSup hbdd hu]
  · obtain ⟨M, hM⟩ := hbdd
    have hbdd' : BddAbove ((fun u => u + δ) '' S) := by
      refine ⟨M + δ, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      linarith [hM hu]
    have hge : sSup S ≤ sSup ((fun u => u + δ) '' S) - δ :=
      csSup_le hne fun u hu => by linarith [le_csSup hbdd' ⟨u, hu, rfl⟩]
    linarith

private theorem zero_drift_implies_busemann_zero
    {X H : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    (ρ : H →* (X ≃ᵢ X)) (μ : SymmetricFinSuppGenProb H)
    {V : Set X} {o : X} (ho : o ∈ V)
    (hV_min : IsMinimalCarrier ρ V)
    (hV_dim : HasFiniteGeomTitsDim o V)
    (hV_nofix : ∀ ξ ∈ idealBoundary V, ∃ h : H, isoActBoundary (ρ h) ξ ≠ ξ)
    {K : Set (VisualBoundary X)}
    (hK_comp : @IsCompact _ (visualBoundaryTopology o) K)
    (hK_anti : PairwiseAntipodal o K)
    {lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o))}
    (hlam_stat : IsStationaryProbOn ρ o μ K lam)
    (hlam_nonatom : IsNonatomicMeasure o lam)
    (hBH99 : BH99TitsCAT1Input o)
    (hJung : MCF26JungCenterInput o V)
    (hdrift : avgBusemannDrift ρ o μ lam = 0) :
    ∀ w ∈ topSupport o lam, ∀ x ∈ V, busemann o w x = 0 := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : BorelSpace (VisualBoundary X) := ⟨rfl⟩
  haveI : IsProbabilityMeasure lam := hlam_stat.1
  let F := avgBusemannFun o lam
  let A := topSupport o lam
  have hF_bdd := avgBusemannFun_bddBelow_on_carrier ρ μ ho hV_min hV_dim hV_nofix
    hK_comp hK_anti hlam_stat hlam_nonatom hBH99 hJung
  have hF_harm : ∀ x ∈ V, ∑ h ∈ μ.support, μ.prob h * F (ρ h x) = F x := by
    intro x _
    rw [avgBusemannFun_markov ρ o μ hlam_stat x, hdrift, add_zero]
  have hF_zero : ∀ x ∈ V, F x = 0 := by
    have hconst := apply_const_of_convex_harmonic ρ μ ho hV_min hV_dim hV_nofix hBH99 hJung F
      (continuous_avgBusemannFun o lam hlam_stat.1).continuousOn
      (fun _ _ _ _ _ hu _ hb => avgBusemannFun_convex o lam hlam_stat.1 hu hb)
      hF_bdd hF_harm
    intro x hx
    exact (hconst x hx).trans (avgBusemannFun_base o lam)
  -- Step 2(a): b_{w, o} is affine on V for every w ∈ A.
  have haff : ∀ w ∈ A, ∀ x ∈ V, ∀ y ∈ V, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ b : X,
      IsPointAt x y u b →
      busemann o w b = (1 - u) * busemann o w x + u * busemann o w y := by
    intro w hw x hx y hy u hu b hb
    have hbV : b ∈ V := hV_min.2.2.1 x hx y hy u hu b hb
    let D : VisualBoundary X → ℝ :=
      fun w' => ((1 - u) * busemann o w' x + u * busemann o w' y) - busemann o w' b
    have hD_cont : Continuous D :=
      (((continuous_const.mul (continuous_busemann_boundary o x)).add
        (continuous_const.mul (continuous_busemann_boundary o y))).sub
        (continuous_busemann_boundary o b))
    have hD_int : Integrable D lam :=
      ((((integrable_busemann o x lam).const_mul (1 - u)).fun_add
        ((integrable_busemann o y lam).const_mul u)).sub'
        (integrable_busemann o b lam))
    have hD_nn : ∀ᵐ w' ∂lam, 0 ≤ D w' :=
      Filter.Eventually.of_forall fun w' => sub_nonneg.2 (busemann_convex o w' hu hb)
    have hD_int0 : ∫ w', D w' ∂lam = 0 := by
      change ∫ w', (((1 - u) * busemann o w' x + u * busemann o w' y) - busemann o w' b) ∂lam = 0
      rw [integral_sub
        (((integrable_busemann o x lam).const_mul (1 - u)).fun_add
          ((integrable_busemann o y lam).const_mul u))
        (integrable_busemann o b lam),
        integral_add ((integrable_busemann o x lam).const_mul (1 - u))
          ((integrable_busemann o y lam).const_mul u),
        integral_const_mul, integral_const_mul]
      change ((1 - u) * F x + u * F y) - F b = 0
      rw [hF_zero x hx, hF_zero y hy, hF_zero b hbV]
      ring
    have hDw0 : D w = 0 := eq_zero_on_topSupport_of_integral_eq_zero o lam hD_cont hD_int hD_nn hD_int0 w hw
    dsimp [D] at hDw0
    linarith
  -- Step 2(b): b_{w, o} is constant along every canonical ray in V for every w ∈ A.
  have hray_lin : ∀ w ∈ A, ∀ p ∈ V, ∀ η ∈ idealBoundary V, ∀ t : ℝ, 0 ≤ t →
      busemann o w (rayFrom p η t) =
        busemann o w p + t * (busemann o w (rayFrom p η 1) - busemann o w p) := by
    intro w hw p hp η hη t ht
    have hp1 : rayFrom p η 1 ∈ V :=
      rayFrom_mem_of_mem_idealBoundary hV_min.2.1 hV_min.2.2.1 hp hη zero_le_one
    have hpt : rayFrom p η t ∈ V :=
      rayFrom_mem_of_mem_idealBoundary hV_min.2.1 hV_min.2.2.1 hp hη ht
    by_cases ht1 : t ≤ 1
    · have hptAt : IsPointAt p (rayFrom p η 1) t (rayFrom p η t) := by
        have h0 := isPointAt_rayFrom p η le_rfl zero_le_one ht ht1
        simpa [rayFrom_zero] using h0
      have heq := haff w hw p hp (rayFrom p η 1) hp1 t ⟨ht, ht1⟩ (rayFrom p η t) hptAt
      rw [heq]
      ring
    · push_neg at ht1
      have ht_pos : 0 < t := zero_lt_one.trans ht1
      have hu0 : 0 ≤ 1 / t := by positivity
      have hu1 : 1 / t ≤ 1 := (div_le_one ht_pos).2 ht1.le
      have hptAt : IsPointAt p (rayFrom p η t) (1 / t) (rayFrom p η 1) := by
        have h0 := isPointAt_rayFrom p η le_rfl ht_pos.le hu0 hu1
        have hlin : (1 - 1 / t) * 0 + (1 / t) * t = 1 := by
          rw [mul_zero, zero_add, one_div_mul_cancel ht_pos.ne']
        rwa [rayFrom_zero, hlin] at h0
      have heq := haff w hw p hp (rayFrom p η t) hpt (1 / t) ⟨hu0, hu1⟩ (rayFrom p η 1) hptAt
      have hmul : t * busemann o w (rayFrom p η 1) =
          (t - 1) * busemann o w p + busemann o w (rayFrom p η t) := by
        have h1 : t * (1 / t) = 1 := mul_one_div_cancel ht_pos.ne'
        calc t * busemann o w (rayFrom p η 1)
          _ = t * ((1 - 1 / t) * busemann o w p + (1 / t) * busemann o w (rayFrom p η t)) := by
              rw [heq]
          _ = (t - t * (1 / t)) * busemann o w p +
                (t * (1 / t)) * busemann o w (rayFrom p η t) := by ring
          _ = (t - 1) * busemann o w p + busemann o w (rayFrom p η t) := by rw [h1]; ring
      nlinarith
  have hray_const : ∀ w ∈ A, ∀ p ∈ V, ∀ η ∈ idealBoundary V, ∀ t : ℝ, 0 ≤ t →
      busemann o w (rayFrom p η t) = busemann o w p := by
    intro w hw p hp η hη t ht
    have hp1 : rayFrom p η 1 ∈ V :=
      rayFrom_mem_of_mem_idealBoundary hV_min.2.1 hV_min.2.2.1 hp hη zero_le_one
    let a : VisualBoundary X → ℝ := fun w' => busemann o w' (rayFrom p η 1) - busemann o w' p
    have ha_eq_on_A : ∀ w' ∈ A, a w' = -Real.cos (angDist o w' η) := by
      intro w' hw'
      have hlim1 : Tendsto
          (fun n : ℕ => busemann o w' (rayFrom p η ((n : ℝ) + 1)) / ((n : ℝ) + 1))
          atTop (𝓝 (-Real.cos (angDist o w' η))) :=
        (tendsto_busemann_ray_slope o p w' η).comp tendsto_nat_add_one_atTop
      have hlim2 : Tendsto
          (fun n : ℕ => busemann o w' (rayFrom p η ((n : ℝ) + 1)) / ((n : ℝ) + 1))
          atTop (𝓝 (a w')) := by
        have h0 : Tendsto
            (fun n : ℕ => busemann o w' p / ((n : ℝ) + 1) + a w')
            atTop (𝓝 (0 + a w')) :=
          (tendsto_const_div_nat_add_one (busemann o w' p)).add tendsto_const_nhds
        rw [zero_add] at h0
        refine h0.congr fun n => ?_
        have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [hray_lin w' hw' p hp η hη ((n : ℝ) + 1) hn0.le, add_div,
          mul_div_cancel_left₀ _ hn0.ne']
      exact (tendsto_nhds_unique hlim1 hlim2).symm
    have ha_cont : Continuous a :=
      (continuous_busemann_boundary o (rayFrom p η 1)).sub (continuous_busemann_boundary o p)
    have ha_int : Integrable a lam :=
      (integrable_busemann o (rayFrom p η 1) lam).sub (integrable_busemann o p lam)
    have ha_nn : ∀ᵐ w' ∂lam, 0 ≤ a w' := by
      have haeA : ∀ᵐ w' ∂lam, w' ∈ A := mem_ae_iff.2 (measure_compl_topSupport o lam)
      filter_upwards [haeA,
        ae_neg_cos_angDist_nonneg o hK_comp hK_anti hlam_stat.2.1 hlam_nonatom hBH99 η] with w' hw'A hcos
      rwa [ha_eq_on_A w' hw'A]
    have ha_int0 : ∫ w', a w' ∂lam = 0 := by
      change ∫ w', (busemann o w' (rayFrom p η 1) - busemann o w' p) ∂lam = 0
      rw [integral_sub (integrable_busemann o (rayFrom p η 1) lam) (integrable_busemann o p lam)]
      change F (rayFrom p η 1) - F p = 0
      rw [hF_zero _ hp1, hF_zero _ hp, sub_self]
    have haw0 : a w = 0 :=
      eq_zero_on_topSupport_of_integral_eq_zero o lam ha_cont ha_int ha_nn ha_int0 w hw
    rw [hray_lin w hw p hp η hη t ht]
    change busemann o w p + t * a w = busemann o w p
    rw [haw0, mul_zero, add_zero]
  -- Step 2(c): b_{w, o}|_V is bounded above and below for every w ∈ A.
  have hbus_cont_X : ∀ w' : VisualBoundary X, Continuous (fun x : X => busemann o w' x) :=
    fun w' => Metric.continuous_iff.2 fun y ε hε =>
      ⟨ε, hε, fun x hx =>
        (Real.dist_eq _ _).trans_lt ((abs_busemann_sub_le o w' x y).trans_lt hx)⟩
  have hbdd : ∀ w ∈ A, BddAbove (busemann o w '' V) ∧ BddBelow (busemann o w '' V) := by
    intro w hw
    constructor
    · let C : ℕ → Set X := fun n => {x ∈ V | (n : ℝ) ≤ busemann o w x}
      by_cases hemp : ∃ n : ℕ, C n = ∅
      · obtain ⟨n, hn⟩ := hemp
        refine ⟨(n : ℝ), ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        by_contra! hgt
        exact Set.eq_empty_iff_forall_notMem.1 hn x ⟨hx, hgt.le⟩
      · exfalso
        push_neg at hemp
        have hC_sub : ∀ n, C n ⊆ V := fun _ _ hx => hx.1
        have hC_closed : ∀ n, IsClosed (C n) := fun n =>
          hV_min.2.1.inter (isClosed_Ici.preimage (hbus_cont_X w))
        have hC_conv : ∀ n, IsGeodConvex (C n) := by
          intro n x hx y hy u hu b hb
          refine ⟨hV_min.2.2.1 x hx.1 y hy.1 u hu b hb, ?_⟩
          rw [haff w hw x hx.1 y hy.1 u hu b hb]
          nlinarith [hu.1, hu.2, hx.2, hy.2]
        have hC_anti : Antitone C := fun n₁ n₂ hn x hx =>
          ⟨hx.1, (Nat.cast_le.2 hn).trans hx.2⟩
        have hC_empty : (⋂ n, C n) = ∅ := by
          refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
          obtain ⟨n, hn⟩ := exists_nat_gt (busemann o w x)
          exact hn.not_ge (Set.mem_iInter.1 hx n).2
        have hC_bdry : ∀ n, idealBoundary (C n) = idealBoundary V := by
          intro n
          ext η
          refine ⟨fun ⟨r, hrC, hq⟩ => ⟨r, fun t ht => (hrC t ht).1, hq⟩, fun hηV => ?_⟩
          obtain ⟨p, hp⟩ := hemp n
          refine ⟨rayFromRay p η, fun t ht => ?_, rayFromRay_mk p η⟩
          rw [← rayFrom_eq_rayFromRay]
          refine ⟨rayFrom_mem_of_mem_idealBoundary hV_min.2.1 hV_min.2.2.1 hp.1 hηV ht, ?_⟩
          rw [hray_const w hw p hp.1 η hηV t ht]
          exact hp.2
        have hZ_eq : (⋂ n, idealBoundary (C n)) = idealBoundary V := by
          simp_rw [hC_bdry]
          exact Set.iInter_const _
        obtain ⟨c, hcV, hc_fix⟩ := apply_decreasing_sublevel_center ho hV_min.2.1 hV_min.2.2.1
          hV_dim hBH99 hJung C hC_sub hemp hC_closed hC_conv hC_anti hC_empty
        obtain ⟨h, hh⟩ := hV_nofix c hcV
        refine hh (hc_fix (ρ h) fun ξ => ?_)
        rw [hZ_eq]
        exact mem_idealBoundary_isoAct_iff ρ hV_min.2.2.2.1 h ξ
    · let C' : ℕ → Set X := fun n => {x ∈ V | busemann o w x ≤ -(n : ℝ)}
      by_cases hemp : ∃ n : ℕ, C' n = ∅
      · obtain ⟨n, hn⟩ := hemp
        refine ⟨-(n : ℝ), ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        by_contra! hlt
        exact Set.eq_empty_iff_forall_notMem.1 hn x ⟨hx, hlt.le⟩
      · exfalso
        push_neg at hemp
        have hC_sub : ∀ n, C' n ⊆ V := fun _ _ hx => hx.1
        have hC_closed : ∀ n, IsClosed (C' n) := fun n =>
          hV_min.2.1.inter (isClosed_Iic.preimage (hbus_cont_X w))
        have hC_conv : ∀ n, IsGeodConvex (C' n) := by
          intro n x hx y hy u hu b hb
          refine ⟨hV_min.2.2.1 x hx.1 y hy.1 u hu b hb, ?_⟩
          rw [haff w hw x hx.1 y hy.1 u hu b hb]
          nlinarith [hu.1, hu.2, hx.2, hy.2]
        have hC_anti : Antitone C' := fun n₁ n₂ hn x hx =>
          ⟨hx.1, hx.2.trans (neg_le_neg (Nat.cast_le.2 hn))⟩
        have hC_empty : (⋂ n, C' n) = ∅ := by
          refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
          obtain ⟨n, hn⟩ := exists_nat_gt (-busemann o w x)
          have hle : busemann o w x ≤ -(n : ℝ) := (Set.mem_iInter.1 hx n).2
          linarith
        have hC_bdry : ∀ n, idealBoundary (C' n) = idealBoundary V := by
          intro n
          ext η
          refine ⟨fun ⟨r, hrC, hq⟩ => ⟨r, fun t ht => (hrC t ht).1, hq⟩, fun hηV => ?_⟩
          obtain ⟨p, hp⟩ := hemp n
          refine ⟨rayFromRay p η, fun t ht => ?_, rayFromRay_mk p η⟩
          rw [← rayFrom_eq_rayFromRay]
          refine ⟨rayFrom_mem_of_mem_idealBoundary hV_min.2.1 hV_min.2.2.1 hp.1 hηV ht, ?_⟩
          rw [hray_const w hw p hp.1 η hηV t ht]
          exact hp.2
        have hZ_eq : (⋂ n, idealBoundary (C' n)) = idealBoundary V := by
          simp_rw [hC_bdry]
          exact Set.iInter_const _
        obtain ⟨c, hcV, hc_fix⟩ := apply_decreasing_sublevel_center ho hV_min.2.1 hV_min.2.2.1
          hV_dim hBH99 hJung C' hC_sub hemp hC_closed hC_conv hC_anti hC_empty
        obtain ⟨h, hh⟩ := hV_nofix c hcV
        refine hh (hc_fix (ρ h) fun ξ => ?_)
        rw [hZ_eq]
        exact mem_idealBoundary_isoAct_iff ρ hV_min.2.2.2.1 h ξ
  -- Step 2(d): Normalized energy functional g̃ on V.
  haveI : Nonempty V := ⟨⟨o, ho⟩⟩
  let d : ℕ → V := TopologicalSpace.denseSeq V
  have hd_dense : DenseRange d := TopologicalSpace.denseRange_denseSeq V
  let cVal : VisualBoundary X → ℝ := fun w => sInf (busemann o w '' V)
  let CVal : VisualBoundary X → ℝ := fun w => sSup (busemann o w '' V)
  let mVal : VisualBoundary X → ℝ := fun w => (cVal w + CVal w) / 2
  let RVal : VisualBoundary X → ℝ := fun w => CVal w - cVal w
  let cSeq : VisualBoundary X → ℝ := fun w => ⨅ k : ℕ, busemann o w (d k).1
  let CSeq : VisualBoundary X → ℝ := fun w => ⨆ k : ℕ, busemann o w (d k).1
  let mSeq : VisualBoundary X → ℝ := fun w => (cSeq w + CSeq w) / 2
  let RSeq : VisualBoundary X → ℝ := fun w => CSeq w - cSeq w
  have hc_meas : Measurable cSeq :=
    Measurable.iInf fun k => (continuous_busemann_boundary o (d k).1).measurable
  have hC_meas : Measurable CSeq :=
    Measurable.iSup fun k => (continuous_busemann_boundary o (d k).1).measurable
  have hc_eq : ∀ w ∈ A, cVal w = cSeq w := by
    intro w hw
    change sInf (busemann o w '' V) = sInf (Set.range (fun k : ℕ => busemann o w (d k).1))
    refine le_antisymm ?_ ?_
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨k, rfl⟩
      exact csInf_le (hbdd w hw).2 ⟨(d k).1, (d k).2, rfl⟩
    · have hbdd_rng : BddBelow (Set.range (fun k : ℕ => busemann o w (d k).1)) := by
        refine (hbdd w hw).2.mono ?_
        rintro _ ⟨k, rfl⟩
        exact ⟨(d k).1, (d k).2, rfl⟩
      refine le_csInf ⟨busemann o w o, o, ho, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      by_contra! hgt
      let ε : ℝ := (sInf (Set.range (fun k : ℕ => busemann o w (d k).1)) - busemann o w x) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      obtain ⟨k, hk⟩ := Metric.denseRange_iff.1 hd_dense ⟨x, hx⟩ ε hε
      have hdist_k : dist x (d k).1 < ε := hk
      have hlip : busemann o w (d k).1 - busemann o w x ≤ dist (d k).1 x :=
        (le_abs_self _).trans (abs_busemann_sub_le o w (d k).1 x)
      rw [dist_comm] at hlip
      have hinf_le : sInf (Set.range (fun k : ℕ => busemann o w (d k).1)) ≤
          busemann o w (d k).1 := csInf_le hbdd_rng ⟨k, rfl⟩
      dsimp [ε] at hdist_k
      linarith
  have hC_eq : ∀ w ∈ A, CVal w = CSeq w := by
    intro w hw
    change sSup (busemann o w '' V) = sSup (Set.range (fun k : ℕ => busemann o w (d k).1))
    refine le_antisymm ?_ ?_
    · have hbdd_rng : BddAbove (Set.range (fun k : ℕ => busemann o w (d k).1)) := by
        refine (hbdd w hw).1.mono ?_
        rintro _ ⟨k, rfl⟩
        exact ⟨(d k).1, (d k).2, rfl⟩
      refine csSup_le ⟨busemann o w o, o, ho, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      by_contra! hgt
      let ε : ℝ := (busemann o w x - sSup (Set.range (fun k : ℕ => busemann o w (d k).1))) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      obtain ⟨k, hk⟩ := Metric.denseRange_iff.1 hd_dense ⟨x, hx⟩ ε hε
      have hdist_k : dist x (d k).1 < ε := hk
      have hlip : busemann o w x - busemann o w (d k).1 ≤ dist x (d k).1 :=
        (le_abs_self _).trans (abs_busemann_sub_le o w x (d k).1)
      have hle_sup : busemann o w (d k).1 ≤
          sSup (Set.range (fun k : ℕ => busemann o w (d k).1)) := le_csSup hbdd_rng ⟨k, rfl⟩
      dsimp [ε] at hdist_k
      linarith
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨k, rfl⟩
      exact le_csSup (hbdd w hw).1 ⟨(d k).1, (d k).2, rfl⟩
  let φ : X → VisualBoundary X → ℝ :=
    fun x w => (busemann o w x - mVal w) ^ 2 / (1 + RVal w ^ 2)
  let φSeq : X → VisualBoundary X → ℝ :=
    fun x w => (busemann o w x - mSeq w) ^ 2 / (1 + RSeq w ^ 2)
  have hφSeq_meas : ∀ x : X, Measurable (φSeq x) := fun x =>
    (((continuous_busemann_boundary o x).measurable.sub
      ((hc_meas.add hC_meas).div_const 2)).pow_const 2).div
      (measurable_const.add ((hC_meas.sub hc_meas).pow_const 2))
  have hφ_ae_eq : ∀ x : X, φSeq x =ᵐ[lam] φ x := by
    intro x
    filter_upwards [mem_ae_iff.2 (measure_compl_topSupport o lam)] with w hwA
    dsimp [φSeq, φ, mSeq, mVal, RSeq, RVal]
    rw [hc_eq w hwA, hC_eq w hwA]
  have hbus_bounds_on_A : ∀ w ∈ A, ∀ x ∈ V,
      cVal w ≤ busemann o w x ∧ busemann o w x ≤ CVal w ∧
      |busemann o w x - mVal w| ≤ RVal w / 2 ∧ 0 ≤ RVal w := by
    intro w hw x hx
    have hlo : cVal w ≤ busemann o w x := csInf_le (hbdd w hw).2 ⟨x, hx, rfl⟩
    have hhi : busemann o w x ≤ CVal w := le_csSup (hbdd w hw).1 ⟨x, hx, rfl⟩
    refine ⟨hlo, hhi, abs_le.2 ⟨?_, ?_⟩, ?_⟩ <;> dsimp [mVal, RVal] <;> linarith
  have hφ_int : ∀ x ∈ V, Integrable (φ x) lam := by
    intro x hx
    have hseq_int : Integrable (φSeq x) lam := by
      refine Integrable.of_bound (hφSeq_meas x).aestronglyMeasurable (1 / 4) ?_
      filter_upwards [hφ_ae_eq x, mem_ae_iff.2 (measure_compl_topSupport o lam)] with w heq hwA
      rw [heq, Real.norm_eq_abs]
      have hnn : 0 ≤ φ x w := by
        dsimp [φ]
        exact div_nonneg (sq_nonneg _) (by positivity)
      rw [abs_of_nonneg hnn]
      obtain ⟨_, _, hbm, hR0⟩ := hbus_bounds_on_A w hwA x hx
      have hR2 : 0 ≤ RVal w / 2 := by linarith
      have hsq : (busemann o w x - mVal w) ^ 2 ≤ (RVal w / 2) ^ 2 :=
        sq_le_sq.2 (by rwa [abs_of_nonneg hR2])
      have hden_pos : 0 < 1 + RVal w ^ 2 := by positivity
      dsimp [φ]
      rw [div_le_iff₀ hden_pos]
      nlinarith
    exact (integrable_congr (hφ_ae_eq x)).1 hseq_int
  have hφ_cocycle : ∀ (h : H), ∀ w ∈ A, ∀ x : X,
      φ (ρ h x) w = φ x (isoActBoundary (ρ h⁻¹) w) := by
    intro h w hwA x
    have hA_inv := topSupport_invariant_of_stationary ρ o μ hlam_stat
    let w' := isoActBoundary (ρ h⁻¹) w
    have hw'A : w' ∈ A := hA_inv h⁻¹ w hwA
    let δ := busemann o w (ρ h o)
    have himg : busemann o w '' V = (fun u => u + δ) '' (busemann o w' '' V) := by
      ext z
      constructor
      · rintro ⟨y, hyV, rfl⟩
        refine ⟨busemann o w' (ρ h⁻¹ y), ⟨ρ h⁻¹ y, hV_min.2.2.2.1 h⁻¹ y hyV, rfl⟩, ?_⟩
        have hc := busemann_cocycle o w (ρ h) (ρ h⁻¹ y)
        have hy_eq : ρ h (ρ h⁻¹ y) = y := by
          rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, IsometryEquiv.coe_one,
            id_eq]
        rw [hy_eq, ← map_inv] at hc
        exact hc.symm
      · rintro ⟨_, ⟨y, hyV, rfl⟩, rfl⟩
        refine ⟨ρ h y, hV_min.2.2.2.1 h y hyV, ?_⟩
        have hc := busemann_cocycle o w (ρ h) y
        rw [← map_inv] at hc
        exact hc
    have hneS' : (busemann o w' '' V).Nonempty := ⟨busemann o w' o, o, ho, rfl⟩
    have hc_tr : cVal w = cVal w' + δ := by
      dsimp [cVal]
      rw [himg, sInf_image_add_const hneS' (hbdd w' hw'A).2 δ]
    have hC_tr : CVal w = CVal w' + δ := by
      dsimp [CVal]
      rw [himg, sSup_image_add_const hneS' (hbdd w' hw'A).1 δ]
    have hm_tr : mVal w = mVal w' + δ := by
      dsimp [mVal]; rw [hc_tr, hC_tr]; ring
    have hR_tr : RVal w = RVal w' := by
      dsimp [RVal]; rw [hc_tr, hC_tr]; ring
    have hbus_tr : busemann o w (ρ h x) - mVal w = busemann o w' x - mVal w' := by
      have hc := busemann_cocycle o w (ρ h) x
      rw [← map_inv] at hc
      change busemann o w (ρ h x) = busemann o w' x + δ at hc
      rw [hc, hm_tr]
      ring
    dsimp [φ]
    rw [hbus_tr, hR_tr]
  let gTilde : X → ℝ := fun x => ∫ w, φ x w ∂lam
  have hg_bdd : ∃ m₀ : ℝ, ∀ x ∈ V, m₀ ≤ gTilde x :=
    ⟨0, fun x _ => integral_nonneg fun w => div_nonneg (sq_nonneg _) (by positivity)⟩
  have hg_cont : ContinuousOn gTilde V := by
    refine Metric.continuousOn_iff.2 fun y hy ε hε => ⟨ε, hε, fun x hx hxy => ?_⟩
    have hsub : gTilde x - gTilde y = ∫ w, (φ x w - φ y w) ∂lam :=
      (integral_sub (hφ_int x hx) (hφ_int y hy)).symm
    have hae_lip : ∀ᵐ w ∂lam, ‖φ x w - φ y w‖ ≤ dist x y := by
      filter_upwards [mem_ae_iff.2 (measure_compl_topSupport o lam)] with w hwA
      rw [Real.norm_eq_abs]
      obtain ⟨_, _, hbx, hR0⟩ := hbus_bounds_on_A w hwA x hx
      obtain ⟨_, _, hby, _⟩ := hbus_bounds_on_A w hwA y hy
      have hden_pos : 0 < 1 + RVal w ^ 2 := by positivity
      have hdiff : φ x w - φ y w =
          ((busemann o w x - busemann o w y) *
            ((busemann o w x - mVal w) + (busemann o w y - mVal w))) / (1 + RVal w ^ 2) := by
        dsimp [φ]; ring
      rw [hdiff, abs_div, abs_mul, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
      have h1 : |busemann o w x - busemann o w y| ≤ dist x y := abs_busemann_sub_le o w x y
      have h2 : |(busemann o w x - mVal w) + (busemann o w y - mVal w)| ≤ RVal w :=
        (abs_add_le _ _).trans (by linarith)
      have h3 : RVal w ≤ 1 + RVal w ^ 2 := by nlinarith [sq_nonneg (RVal w - 1)]
      calc |busemann o w x - busemann o w y| *
            |(busemann o w x - mVal w) + (busemann o w y - mVal w)|
        _ ≤ dist x y * RVal w :=
            mul_le_mul h1 h2 (abs_nonneg _) dist_nonneg
        _ ≤ dist x y * (1 + RVal w ^ 2) :=
            mul_le_mul_of_nonneg_left h3 dist_nonneg
    have hnorm := norm_integral_le_of_norm_le_const hae_lip
    have habs : |gTilde x - gTilde y| ≤ dist x y := by
      rw [hsub]
      simpa [Real.norm_eq_abs, measureReal_def] using hnorm
    exact (Real.dist_eq _ _).trans_lt (habs.trans_lt hxy)
  have hg_conv : ∀ x ∈ V, ∀ y ∈ V, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ b : X,
      IsPointAt x y u b → gTilde b ≤ (1 - u) * gTilde x + u * gTilde y := by
    intro x hx y hy u hu b hb
    have hbV : b ∈ V := hV_min.2.2.1 x hx y hy u hu b hb
    have hae_le : ∀ᵐ w ∂lam, φ b w ≤ (1 - u) * φ x w + u * φ y w := by
      filter_upwards [mem_ae_iff.2 (measure_compl_topSupport o lam)] with w hwA
      have hbw := haff w hwA x hx y hy u hu b hb
      have hden_pos : 0 < 1 + RVal w ^ 2 := by positivity
      have hsq : (busemann o w b - mVal w) ^ 2 ≤
          (1 - u) * (busemann o w x - mVal w) ^ 2 + u * (busemann o w y - mVal w) ^ 2 := by
        rw [hbw]
        have hdiff :
            ((1 - u) * (busemann o w x - mVal w) ^ 2 + u * (busemann o w y - mVal w) ^ 2) -
              (((1 - u) * busemann o w x + u * busemann o w y) - mVal w) ^ 2 =
            u * (1 - u) * (busemann o w x - busemann o w y) ^ 2 := by ring
        have hnn : 0 ≤ u * (1 - u) * (busemann o w x - busemann o w y) ^ 2 :=
          mul_nonneg (mul_nonneg hu.1 (sub_nonneg.2 hu.2)) (sq_nonneg _)
        linarith
      dsimp [φ]
      have hdiv := div_le_div_of_nonneg_right hsq hden_pos.le
      calc (busemann o w b - mVal w) ^ 2 / (1 + RVal w ^ 2)
        _ ≤ ((1 - u) * (busemann o w x - mVal w) ^ 2 + u * (busemann o w y - mVal w) ^ 2) /
              (1 + RVal w ^ 2) := hdiv
        _ = (1 - u) * ((busemann o w x - mVal w) ^ 2 / (1 + RVal w ^ 2)) +
              u * ((busemann o w y - mVal w) ^ 2 / (1 + RVal w ^ 2)) := by ring
    calc gTilde b
      _ ≤ ∫ w, ((1 - u) * φ x w + u * φ y w) ∂lam :=
          integral_mono_ae (hφ_int b hbV)
            (((hφ_int x hx).const_mul (1 - u)).fun_add ((hφ_int y hy).const_mul u)) hae_le
      _ = (1 - u) * gTilde x + u * gTilde y := by
          rw [integral_add ((hφ_int x hx).const_mul (1 - u)) ((hφ_int y hy).const_mul u),
            integral_const_mul, integral_const_mul]
  have hg_harm : ∀ x ∈ V, ∑ h ∈ μ.support, μ.prob h * gTilde (ρ h x) = gTilde x := by
    intro x hx
    have hcongr : ∀ h : H, gTilde (ρ h x) = ∫ w, φ x (isoActBoundary (ρ h⁻¹) w) ∂lam := by
      intro h
      refine integral_congr_ae ?_
      filter_upwards [mem_ae_iff.2 (measure_compl_topSupport o lam)] with w hwA
      exact hφ_cocycle h w hwA x
    simp_rw [hcongr]
    exact stationary_inv_sum_integral ρ o μ hlam_stat (hφ_int x hx)
  have hg_const := apply_const_of_convex_harmonic ρ μ ho hV_min hV_dim hV_nofix hBH99 hJung
    gTilde hg_cont hg_conv hg_bdd hg_harm
  -- Step 2(e): Midpoint parallelogram identity yields busemann o w x = 0 on A × V.
  intro w hw x hx
  obtain ⟨p, hp_mid⟩ := CompleteCAT0Space.exists_mid x o
  have hpV : p ∈ V := hV_min.2.2.1 x hx o ho (1 / 2) ⟨by norm_num, by norm_num⟩ p hp_mid
  let ψ : VisualBoundary X → ℝ := fun w' => (busemann o w' x) ^ 2 / (4 * (1 + RVal w' ^ 2))
  let rhs : VisualBoundary X → ℝ := fun w' => ((1 / 2) * φ x w' + (1 / 2) * φ o w') - φ p w'
  have hrhs_int : Integrable rhs lam :=
    (((hφ_int x hx).const_mul (1 / 2)).fun_add ((hφ_int o ho).const_mul (1 / 2))).sub' (hφ_int p hpV)
  have hψ_ae_eq : rhs =ᵐ[lam] ψ := by
    filter_upwards [mem_ae_iff.2 (measure_compl_topSupport o lam)] with w' hw'A
    have hmid_aff := haff w' hw'A x hx o ho (1 / 2) ⟨by norm_num, by norm_num⟩ p hp_mid
    rw [busemann_self] at hmid_aff
    dsimp only [rhs, ψ, φ]
    rw [hmid_aff, busemann_self]
    have hden : 0 < 1 + RVal w' ^ 2 := by positivity
    have hden4 : (4 * (1 + RVal w' ^ 2)) ≠ 0 := by positivity
    rw [eq_div_iff hden4]
    calc (((1 / 2) * ((busemann o w' x - mVal w') ^ 2 / (1 + RVal w' ^ 2)) +
            (1 / 2) * ((0 - mVal w') ^ 2 / (1 + RVal w' ^ 2))) -
            (((1 - 1 / 2) * busemann o w' x + (1 / 2) * 0 - mVal w') ^ 2 / (1 + RVal w' ^ 2))) *
            (4 * (1 + RVal w' ^ 2))
      _ = (2 * (busemann o w' x - mVal w') ^ 2 + 2 * (0 - mVal w') ^ 2 -
            4 * ((1 - 1 / 2) * busemann o w' x + (1 / 2) * 0 - mVal w') ^ 2) *
            ((1 + RVal w' ^ 2) / (1 + RVal w' ^ 2)) := by ring
      _ = (busemann o w' x) ^ 2 := by rw [div_self hden.ne']; ring
  have hψ_int : Integrable ψ lam := (integrable_congr hψ_ae_eq).1 hrhs_int
  have hψ_nn : ∀ᵐ w' ∂lam, 0 ≤ ψ w' :=
    Filter.Eventually.of_forall fun w' => div_nonneg (sq_nonneg _) (by positivity)
  have hψ_int0 : ∫ w', ψ w' ∂lam = 0 := by
    rw [← integral_congr_ae hψ_ae_eq]
    dsimp [rhs]
    rw [integral_sub (((hφ_int x hx).const_mul (1 / 2)).fun_add ((hφ_int o ho).const_mul (1 / 2)))
        (hφ_int p hpV),
      integral_add ((hφ_int x hx).const_mul (1 / 2)) ((hφ_int o ho).const_mul (1 / 2)),
      integral_const_mul, integral_const_mul]
    change ((1 / 2) * gTilde x + (1 / 2) * gTilde o) - gTilde p = 0
    rw [hg_const x hx, hg_const p hpV]
    ring
  have hae0 : ψ =ᵐ[lam] 0 := (integral_eq_zero_iff_of_nonneg_ae hψ_nn hψ_int).1 hψ_int0
  have hae_bus0 : (fun w' : VisualBoundary X => busemann o w' x) =ᵐ[lam] 0 := by
    filter_upwards [hae0] with w' hw'0
    have hden : (4 * (1 + RVal w' ^ 2)) ≠ 0 := by positivity
    have hsq0 : (busemann o w' x) ^ 2 = 0 := by
      rcases div_eq_zero_iff.1 hw'0 with h1 | h2
      · exact h1
      · exact False.elim (hden h2)
    exact sq_eq_zero_iff.1 hsq0
  have hnull : lam ((fun w' : VisualBoundary X => busemann o w' x) ⁻¹' ({(0 : ℝ)}ᶜ)) = 0 :=
    ae_iff.1 hae_bus0
  have hopen : IsOpen ((fun w' : VisualBoundary X => busemann o w' x) ⁻¹' ({(0 : ℝ)}ᶜ)) :=
    isClosed_singleton.isOpen_compl.preimage (continuous_busemann_boundary o x)
  by_contra hne
  exact (hw _ hopen hne).ne' hnull

/-! ### 6. Main Theorems 1.2(1), 1.2(2), and Cocompact Flat-Rank Specializations -/

/-- **Theorem 1.2(1)** (Nonnegative drift and zero-drift rigidity, version 1). -/
theorem theorem_1_2_part1_proved
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    (ρ : H →* (X ≃ᵢ X)) (μ : SymmetricFinSuppGenProb H)
    (V : Set X) (o : X) (ho : o ∈ V)
    (hV_min : IsMinimalCarrier ρ V)
    (hV_dim : HasFiniteGeomTitsDim o V)
    (hV_nofix : ∀ ξ ∈ idealBoundary V, ∃ h : H, isoActBoundary (ρ h) ξ ≠ ξ)
    (K : Set (VisualBoundary X))
    (hK_comp : @IsCompact _ (visualBoundaryTopology o) K)
    (hK_inv : ∀ h : H, ∀ w ∈ K, isoActBoundary (ρ h) w ∈ K)
    (hK_anti : PairwiseAntipodal o K)
    (lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)))
    (hlam_stat : IsStationaryProbOn ρ o μ K lam)
    (hlam_nonatom : IsNonatomicMeasure o lam)
    (hBH99 : BH99TitsCAT1Input o)
    (hJung : MCF26JungCenterInput o V)
    (hHW : HurewiczWallmanInput.{0}) :
    0 ≤ avgBusemannDrift ρ o μ lam ∧
    (avgBusemannDrift ρ o μ lam = 0 ↔
      ∀ w ∈ topSupport o lam, ∀ x ∈ V, busemann o w x = 0) ∧
    (avgBusemannDrift ρ o μ lam = 0 →
      ∀ w ∈ topSupport o lam,
        (∀ x ∈ V, ∀ y ∈ V, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
          dist (rayFrom x w s) (rayFrom y w t) =
            Real.sqrt (dist x y ^ 2 + (s - t) ^ 2)) ∧
        ∀ (v : ℕ → V) (s : ℕ → ℝ) (ω : Ultrafilter ℕ) (hs : ∀ n, 0 < s n),
          Tendsto s atTop atTop → IsNonPrincipal ω →
          (∃ Φ : AsymptoticCone v s ω hs → Set.Ici (0 : ℝ) →
              AsymptoticCone (fun n => (v n).1) s ω hs,
            ∀ p q : AsymptoticCone v s ω hs, ∀ a b : Set.Ici (0 : ℝ),
              dist (Φ p a) (Φ q b) = Real.sqrt (dist p q ^ 2 + (a.1 - b.1) ^ 2)) ∧
          ∀ D : ℕ, HasCompactCoveringDimLE (AsymptoticCone (fun n => (v n).1) s ω hs) D →
            1 ≤ D ∧ HasCompactCoveringDimLE (AsymptoticCone v s ω hs) (D - 1)) := by
  have hnonneg := avgBusemannDrift_nonneg_proved ρ μ ho hV_min hV_dim hV_nofix
    hK_comp hK_anti hlam_stat hlam_nonatom hBH99 hJung
  have hiff : avgBusemannDrift ρ o μ lam = 0 ↔
      ∀ w ∈ topSupport o lam, ∀ x ∈ V, busemann o w x = 0 := by
    refine ⟨zero_drift_implies_busemann_zero ρ μ ho hV_min hV_dim hV_nofix
      hK_comp hK_anti hlam_stat hlam_nonatom hBH99 hJung, fun hzero => ?_⟩
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
    letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
    unfold avgBusemannDrift
    refine Finset.sum_eq_zero fun h _ => ?_
    have hint0 : ∫ w : VisualBoundary X, busemann o w (ρ h o) ∂lam = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [mem_ae_iff.2 (measure_compl_topSupport o lam)] with w hwA
      exact hzero w hwA (ρ h o) (hV_min.2.2.2.1 h o ho)
    rw [hint0, mul_zero]
  refine ⟨hnonneg, hiff, fun hdrift w hw => ?_⟩
  have hbus_zero : ∀ x ∈ V, busemann o w x = 0 := hiff.1 hdrift w hw
  have hbus_ray : ∀ x ∈ V, ∀ t : ℝ, 0 ≤ t → busemann o w (rayFrom x w t) = -t := by
    intro x hx t ht
    have hch := busemann_change_basepoint o x w (rayFrom x w t)
    rw [busemann_rayFrom_self x w ht, hbus_zero x hx, sub_zero] at hch
    exact hch.symm
  have hΨ := exact_halfLine_embedding ho hV_min.2.1 hV_min.2.2.1 w hbus_zero
    (abs_busemann_sub_le o w) hbus_ray
  refine ⟨hΨ, fun v s ω hs _ _ => ?_⟩
  obtain ⟨Φ, hΦ⟩ := asymptoticCone_halfLine_embedding (fun x t => rayFrom x w t)
    (fun x _ => rayFrom_zero x w) hΨ v s ω hs
  exact ⟨⟨Φ, hΦ⟩, fun D hZ =>
    compactCoveringDim_drop_of_halfLine_embed Φ hΦ hHW
      (nonempty_asymptoticCone v s ω hs) hZ⟩

/-- **Theorem 1.2(2)** (Automatic orthogonality and unconditional half-line splitting, version 1). -/
theorem theorem_1_2_part2_proved
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    (ρ : H →* (X ≃ᵢ X)) (μ : SymmetricFinSuppGenProb H)
    (V : Set X) (o : X) (ho : o ∈ V)
    (hV_min : IsMinimalCarrier ρ V)
    (hV_dim : HasFiniteGeomTitsDim o V)
    (hV_nofix : ∀ ξ ∈ idealBoundary V, ∃ h : H, isoActBoundary (ρ h) ξ ≠ ξ)
    (K : Set (VisualBoundary X))
    (hK_ne : K.Nonempty)
    (hK_comp : @IsCompact _ (visualBoundaryTopology o) K)
    (hK_inv : ∀ h : H, ∀ w ∈ K, isoActBoundary (ρ h) w ∈ K)
    (hK_anti : PairwiseAntipodal o K)
    (hK_nofin : ∀ w ∈ K, ¬ (Set.range (fun h : H => isoActBoundary (ρ h) w)).Finite)
    (hBH99 : BH99TitsCAT1Input o)
    (hJung : MCF26JungCenterInput o V)
    (hHW : HurewiczWallmanInput.{0}) :
    ContainsF2 H ∨
    ((∀ ξ ∈ visualLimitSet ρ o, ∀ w ∈ K, angDist o ξ w = Real.pi / 2) ∧
     (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ h : H, ∀ w ∈ K,
       |busemann o w (ρ h o)| ≤ ε * dist o (ρ h o) + R) ∧
     (∃ lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)),
       IsStationaryProbOn ρ o μ K lam) ∧
     (∀ lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)),
       IsStationaryProbOn ρ o μ K lam →
       IsNonatomicMeasure o lam ∧ avgBusemannDrift ρ o μ lam = 0 ∧
       (∀ w ∈ topSupport o lam, ∀ x ∈ V, busemann o w x = 0) ∧
       (∀ w ∈ topSupport o lam,
         (∀ x ∈ V, ∀ y ∈ V, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
           dist (rayFrom x w s) (rayFrom y w t) =
             Real.sqrt (dist x y ^ 2 + (s - t) ^ 2)) ∧
         ∀ (v : ℕ → V) (s : ℕ → ℝ) (ω : Ultrafilter ℕ) (hs : ∀ n, 0 < s n),
           Tendsto s atTop atTop → IsNonPrincipal ω →
           (∃ Φ : AsymptoticCone v s ω hs → Set.Ici (0 : ℝ) →
               AsymptoticCone (fun n => (v n).1) s ω hs,
             ∀ p q : AsymptoticCone v s ω hs, ∀ a b : Set.Ici (0 : ℝ),
               dist (Φ p a) (Φ q b) = Real.sqrt (dist p q ^ 2 + (a.1 - b.1) ^ 2)) ∧
           ∀ D : ℕ, HasCompactCoveringDimLE (AsymptoticCone (fun n => (v n).1) s ω hs) D →
             1 ≤ D ∧ HasCompactCoveringDimLE (AsymptoticCone v s ω hs) (D - 1)))) := by
  rcases prop_3_4_orthog_or_free ρ o K hK_ne hK_comp hK_inv hK_anti hK_nofin hBH99 with
    hF2 | ⟨horth, hsub⟩
  · exact Or.inl hF2
  · refine Or.inr ⟨horth, hsub, exists_stationaryProbOn ρ o μ hK_ne hK_comp hK_inv, ?_⟩
    intro lam hlam_stat
    have hnonatom : IsNonatomicMeasure o lam :=
      isNonatomic_of_stationary_no_finite_orbit ρ o μ hK_comp hK_nofin hlam_stat
    have hdrift0 : avgBusemannDrift ρ o μ lam = 0 := by
      by_contra hκ_ne
      let κ := avgBusemannDrift ρ o μ lam
      have hκ_pos : 0 < |κ| := abs_pos.2 hκ_ne
      let M : ℝ := ∑ s ∈ μ.support, μ.prob s * dist o (ρ s o)
      have hM_nn : 0 ≤ M :=
        Finset.sum_nonneg fun s _ => mul_nonneg (μ.prob_nonneg s) dist_nonneg
      let ε : ℝ := |κ| / (2 * (M + 1))
      have hε : 0 < ε := div_pos hκ_pos (by linarith)
      obtain ⟨R₀, hR₀⟩ := hsub ε hε
      let R : ℝ := max R₀ 0
      have hF_sub : ∀ h : H, |avgBusemannFun o lam (ρ h o)| ≤ ε * dist o (ρ h o) + R := by
        intro h
        letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
        letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
        haveI : IsProbabilityMeasure lam := hlam_stat.1
        have hae : ∀ᵐ w ∂lam, ‖busemann o w (ρ h o)‖ ≤ ε * dist o (ρ h o) + R := by
          filter_upwards [mem_ae_iff.2 hlam_stat.2.1] with w hwK
          rw [Real.norm_eq_abs]
          linarith [hR₀ h w hwK, le_max_left R₀ 0]
        have h1 := norm_integral_le_of_norm_le_const hae
        simpa [avgBusemannFun, Real.norm_eq_abs, measureReal_def] using h1
      have hεM : ε * M ≤ |κ| / 2 := by
        have hden_M : 0 < 2 * (M + 1) := by linarith
        dsimp [ε]
        rw [div_mul_eq_mul_div, div_le_iff₀ hden_M]
        nlinarith
      obtain ⟨N, hN⟩ := exists_nat_gt (R / (|κ| / 2))
      have hit1 := iterMarkov_abs_le_of_sublinear ρ μ o hε hF_sub N 1
      have hit2 := iterMarkov_drift ρ μ (avgBusemannFun_markov ρ o μ hlam_stat) N (ρ 1 o)
      rw [hit2, map_one, IsometryEquiv.coe_one, id_eq, avgBusemannFun_base, zero_add, dist_self,
        zero_add, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)] at hit1
      change (N : ℝ) * |κ| ≤ ε * ((N : ℝ) * M) + R at hit1
      have hNm : (N : ℝ) * (ε * M) ≤ (N : ℝ) * (|κ| / 2) :=
        mul_le_mul_of_nonneg_left hεM (Nat.cast_nonneg N)
      have hNlt : R < (N : ℝ) * (|κ| / 2) := (div_lt_iff₀ (half_pos hκ_pos)).1 hN
      nlinarith
    have h1 := theorem_1_2_part1_proved ρ μ V o ho hV_min hV_dim hV_nofix
      K hK_comp hK_inv hK_anti lam hlam_stat hnonatom hBH99 hJung hHW
    exact ⟨hnonatom, hdrift0, h1.2.1.1 hdrift0, h1.2.2 hdrift0⟩

/-- **Theorem 1.2(1), cocompact flat-rank specialization** (version 1). -/
theorem theorem_1_2_part1_cocompact_flatRank_proved
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    (ρ : H →* (X ≃ᵢ X)) (μ : SymmetricFinSuppGenProb H)
    (V : Set X) (o : X) (ho : o ∈ V) (D : ℕ)
    (hV_min : IsMinimalCarrier ρ V)
    (hV_nofix : ∀ ξ ∈ idealBoundary V, ∃ h : H, isoActBoundary (ρ h) ξ ≠ ξ)
    (hCoc : IsCocompactFullIso X)
    (hRank : HasFlatRankLE X D)
    (K : Set (VisualBoundary X))
    (hK_comp : @IsCompact _ (visualBoundaryTopology o) K)
    (hK_inv : ∀ h : H, ∀ w ∈ K, isoActBoundary (ρ h) w ∈ K)
    (hK_anti : PairwiseAntipodal o K)
    (lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)))
    (hlam_stat : IsStationaryProbOn ρ o μ K lam)
    (hlam_nonatom : IsNonatomicMeasure o lam)
    (hBH99 : BH99TitsCAT1Input o)
    (hJung : MCF26JungCenterInput o V)
    (hHW : HurewiczWallmanInput.{0})
    (hKle : KleinerFlatRankInput o D)
    (hdrift : avgBusemannDrift ρ o μ lam = 0) :
    ∀ (v : ℕ → V) (s : ℕ → ℝ) (ω : Ultrafilter ℕ) (hs : ∀ n, 0 < s n),
      Tendsto s atTop atTop → IsNonPrincipal ω →
      1 ≤ D ∧ HasCompactCoveringDimLE (AsymptoticCone v s ω hs) (D - 1) := by
  intro v s ω hs hs_top hω
  have hV_dim := hKle.geomTitsDim_finite hCoc hRank V hV_min.2.1 hV_min.2.2.1
  have h1 := theorem_1_2_part1_proved ρ μ V o ho hV_min hV_dim hV_nofix
    K hK_comp hK_inv hK_anti lam hlam_stat hlam_nonatom hBH99 hJung hHW
  obtain ⟨w, hw⟩ := topSupport_nonempty o lam hlam_stat.1
  have hfixed := hKle.fixedCone_compactCoveringDim_le hCoc hRank s ω hs hs_top hω
  have hmov := hasCompactCoveringDimLE_moving_of_fixed o hCoc (fun n => (v n).1) s ω hs
    hs_top hfixed
  exact ((h1.2.2 hdrift w hw).2 v s ω hs hs_top hω).2 D hmov

/-- **Theorem 1.2(2), cocompact flat-rank specialization** (version 1). -/
theorem theorem_1_2_part2_cocompact_flatRank_proved
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    (ρ : H →* (X ≃ᵢ X)) (μ : SymmetricFinSuppGenProb H)
    (V : Set X) (o : X) (ho : o ∈ V) (D : ℕ)
    (hV_min : IsMinimalCarrier ρ V)
    (hV_nofix : ∀ ξ ∈ idealBoundary V, ∃ h : H, isoActBoundary (ρ h) ξ ≠ ξ)
    (hCoc : IsCocompactFullIso X)
    (hRank : HasFlatRankLE X D)
    (K : Set (VisualBoundary X))
    (hK_ne : K.Nonempty)
    (hK_comp : @IsCompact _ (visualBoundaryTopology o) K)
    (hK_inv : ∀ h : H, ∀ w ∈ K, isoActBoundary (ρ h) w ∈ K)
    (hK_anti : PairwiseAntipodal o K)
    (hK_nofin : ∀ w ∈ K, ¬ (Set.range (fun h : H => isoActBoundary (ρ h) w)).Finite)
    (hBH99 : BH99TitsCAT1Input o)
    (hJung : MCF26JungCenterInput o V)
    (hHW : HurewiczWallmanInput.{0})
    (hKle : KleinerFlatRankInput o D) :
    ContainsF2 H ∨
    ∀ (v : ℕ → V) (s : ℕ → ℝ) (ω : Ultrafilter ℕ) (hs : ∀ n, 0 < s n),
      Tendsto s atTop atTop → IsNonPrincipal ω →
      1 ≤ D ∧ HasCompactCoveringDimLE (AsymptoticCone v s ω hs) (D - 1) := by
  have hV_dim := hKle.geomTitsDim_finite hCoc hRank V hV_min.2.1 hV_min.2.2.1
  rcases theorem_1_2_part2_proved ρ μ V o ho hV_min hV_dim hV_nofix
    K hK_ne hK_comp hK_inv hK_anti hK_nofin hBH99 hJung hHW with
    hF2 | ⟨_, _, ⟨lam, hlam_stat⟩, hall⟩
  · exact Or.inl hF2
  · refine Or.inr fun v s ω hs hs_top hω => ?_
    obtain ⟨w, hw⟩ := topSupport_nonempty o lam hlam_stat.1
    obtain ⟨_, _, _, hsplit⟩ := hall lam hlam_stat
    have hfixed := hKle.fixedCone_compactCoveringDim_le hCoc hRank s ω hs hs_top hω
    have hmov := hasCompactCoveringDimLE_moving_of_fixed o hCoc (fun n => (v n).1) s ω hs
      hs_top hfixed
    exact ((hsplit w hw).2 v s ω hs hs_top hω).2 D hmov

end CatZeroRigidity
