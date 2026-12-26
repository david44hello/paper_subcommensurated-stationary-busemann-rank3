-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CatZeroRigidity.Proofs.Boundary
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Ping-pong, Neumann coset avoidance, topological support, and Krylov–Bogoliubov stationary measures

Proves from Lean's three standard axioms only:
- B. H. Neumann's finite coset-cover avoidance for pairs with infinite orbits
  (`exists_disjoint_pair_of_infinite_orbits`), using Mathlib's `Subgroup.exists_finiteIndex_of_leftCoset_cover`.
- Four-set Ping-Pong producing `ContainsF2 H` (`containsF2_of_four_set_pingPong`).
- Topological support API on compact metrizable `(∂X, visualBoundaryTopology o)`:
  closedness, inclusion in compact support `K`, full measure, nonemptiness, and `H`-invariance
  under a `μ`-stationary measure.
- Nonatomicity of any `μ`-stationary probability measure on a set with no finite `H`-orbit.
- Existence of a `μ`-stationary Borel probability measure on any nonempty visually compact
  `H`-invariant subset `K ⊆ ∂X` (Krylov–Bogoliubov / Prokhorov compactness of `ProbabilityMeasure`).
-/

@[expose] public section

namespace CatZeroRigidity

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical

private def stabSubgroup {H α : Type*} [Group H] (act : H →* Equiv.Perm α) (w : α) :
    Subgroup H where
  carrier := { h : H | act h w = w }
  mul_mem' {a b} ha hb := by
    change act (a * b) w = w
    rw [map_mul, Equiv.Perm.mul_apply, hb, ha]
  one_mem' := by
    change act 1 w = w
    rw [map_one, Equiv.Perm.one_apply]
  inv_mem' {a} ha := by
    change act a⁻¹ w = w
    have h1 : act a⁻¹ (act a w) = act a⁻¹ w := congrArg (act a⁻¹) ha
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply] at h1
    exact h1.symm

section CosetAvoidance

open scoped Pointwise

private lemma orbit_finite_of_stab_finiteIndex {H α : Type*} [Group H]
    (act : H →* Equiv.Perm α) (w : α) [(stabSubgroup act w).FiniteIndex] :
    (Set.range (fun h : H => act h w)).Finite := by
  obtain ⟨t, -, ht⟩ :=
    Subgroup.exists_leftTransversal_of_FiniteIndex (le_top : stabSubgroup act w ≤ ⊤)
  refine (t.image (fun g : (⊤ : Subgroup H) => act (g : H) w)).finite_toSet.subset ?_
  rintro _ ⟨h, rfl⟩
  have hmem : h ∈ ⋃ g ∈ t, (g : H) • (stabSubgroup act w : Set H) := by
    rw [ht]
    exact SetLike.mem_coe.mpr (Subgroup.mem_top h)
  rw [Set.mem_iUnion₂] at hmem
  obtain ⟨g, hg, hcoset⟩ := hmem
  rw [mem_leftCoset_iff] at hcoset
  have hact : act ((g : H)⁻¹ * h) w = w := hcoset
  have hact' : act (g : H) (act ((g : H)⁻¹ * h) w) = act (g : H) w := congrArg (act (g : H)) hact
  rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel_left] at hact'
  rw [Finset.coe_image, Set.mem_image]
  exact ⟨g, hg, hact'.symm⟩

/-- **Neumann's coset avoidance lemma** for two points with infinite `H`-orbits:
there exists `c : H` sending `{w₁, w₂}` disjoint from `{w₁, w₂}`. -/
theorem exists_disjoint_pair_of_infinite_orbits {H α : Type*} [Group H]
    (act : H →* Equiv.Perm α) {w₁ w₂ : α}
    (h₁ : ¬ (Set.range (fun h : H => act h w₁)).Finite)
    (h₂ : ¬ (Set.range (fun h : H => act h w₂)).Finite) :
    ∃ c : H, act c w₁ ≠ w₁ ∧ act c w₁ ≠ w₂ ∧ act c w₂ ≠ w₁ ∧ act c w₂ ≠ w₂ := by
  by_contra hnot
  let S₁ : Subgroup H := stabSubgroup act w₁
  let S₂ : Subgroup H := stabSubgroup act w₂
  let c₁₂ : H := if h : ∃ c : H, act c w₁ = w₂ then h.choose else 1
  let c₂₁ : H := if h : ∃ c : H, act c w₂ = w₁ then h.choose else 1
  let g : Bool × Bool → H
    | (false, false) => 1
    | (false, true) => c₁₂
    | (true, false) => c₂₁
    | (true, true) => 1
  let K : Bool × Bool → Subgroup H
    | (false, _) => S₁
    | (true, _) => S₂
  have hcovers : ⋃ i ∈ (Finset.univ : Finset (Bool × Bool)), g i • (K i : Set H) = Set.univ := by
    rw [Set.iUnion₂_eq_univ_iff]
    intro c
    by_cases hc11 : act c w₁ = w₁
    · refine ⟨(false, false), Finset.mem_univ _, ?_⟩
      dsimp only [g, K]
      rw [mem_leftCoset_iff]
      change act ((1 : H)⁻¹ * c) w₁ = w₁
      simpa using hc11
    · by_cases hc12 : act c w₁ = w₂
      · refine ⟨(false, true), Finset.mem_univ _, ?_⟩
        have hex : ∃ c' : H, act c' w₁ = w₂ := ⟨c, hc12⟩
        have hc₁₂_eq : act c₁₂ w₁ = w₂ := by
          dsimp only [c₁₂]
          rw [dif_pos hex]
          exact hex.choose_spec
        dsimp only [g, K]
        rw [mem_leftCoset_iff]
        change act (c₁₂⁻¹ * c) w₁ = w₁
        rw [map_mul, Equiv.Perm.mul_apply, hc12, ← hc₁₂_eq, ← Equiv.Perm.mul_apply, ← map_mul,
          inv_mul_cancel, map_one, Equiv.Perm.one_apply]
      · by_cases hc21 : act c w₂ = w₁
        · refine ⟨(true, false), Finset.mem_univ _, ?_⟩
          have hex : ∃ c' : H, act c' w₂ = w₁ := ⟨c, hc21⟩
          have hc₂₁_eq : act c₂₁ w₂ = w₁ := by
            dsimp only [c₂₁]
            rw [dif_pos hex]
            exact hex.choose_spec
          dsimp only [g, K]
          rw [mem_leftCoset_iff]
          change act (c₂₁⁻¹ * c) w₂ = w₂
          rw [map_mul, Equiv.Perm.mul_apply, hc21, ← hc₂₁_eq, ← Equiv.Perm.mul_apply, ← map_mul,
            inv_mul_cancel, map_one, Equiv.Perm.one_apply]
        · have hc22 : act c w₂ = w₂ :=
            by_contra fun hc22 => hnot ⟨c, hc11, hc12, hc21, hc22⟩
          refine ⟨(true, true), Finset.mem_univ _, ?_⟩
          dsimp only [g, K]
          rw [mem_leftCoset_iff]
          change act ((1 : H)⁻¹ * c) w₂ = w₂
          simpa using hc22
  obtain ⟨k, -, hkfi⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover hcovers
  rcases k with ⟨false | true, _⟩
  · haveI : (stabSubgroup act w₁).FiniteIndex := hkfi
    exact h₁ (orbit_finite_of_stab_finiteIndex act w₁)
  · haveI : (stabSubgroup act w₂).FiniteIndex := hkfi
    exact h₂ (orbit_finite_of_stab_finiteIndex act w₂)

end CosetAvoidance

private lemma exists_isReduced_mk {α : Type*} (w : FreeGroup α) :
    ∃ L : List (α × Bool), FreeGroup.IsReduced L ∧ FreeGroup.mk L = w := by
  refine Quot.inductionOn w fun L₀ => ?_
  suffices ∀ n (L : List (α × Bool)), L.length ≤ n →
      ∃ L', FreeGroup.IsReduced L' ∧ FreeGroup.mk L' = FreeGroup.mk L from
    this L₀.length L₀ le_rfl
  intro n
  induction n with
  | zero =>
    intro L hL
    cases L with
    | nil => exact ⟨[], FreeGroup.IsReduced.nil, rfl⟩
    | cons _ _ => simp at hL
  | succ n ih =>
    intro L hL
    by_cases hred : FreeGroup.IsReduced L
    · exact ⟨L, hred, rfl⟩
    · have hstep_ex : ∃ L₁, FreeGroup.Red.Step L L₁ := by
        by_contra hno
        apply hred
        rw [FreeGroup.isReduced_iff_not_step]
        intro L₁ hst
        exact hno ⟨L₁, hst⟩
      obtain ⟨L₁, hstep⟩ := hstep_ex
      have hmk : FreeGroup.mk L = FreeGroup.mk L₁ := Quot.sound hstep
      have hlen : L₁.length ≤ n := by
        cases hstep
        simp only [List.length_append, List.length_cons] at hL ⊢
        omega
      obtain ⟨L', hL'red, hL'mk⟩ := ih L₁ hlen
      exact ⟨L', hL'red, hL'mk.trans hmk.symm⟩

/-- **Four-set Ping-Pong lemma**: if `a, d : H` act on `α` with pairwise disjoint subsets
`V₊, V₋, W₊, W₋ ⊆ α` and a basepoint `u₀ ∉ V₊ ∪ V₋ ∪ W₊ ∪ W₋` such that
`a(α \ V₋) ⊆ V₊`, `a⁻¹(α \ V₊) ⊆ V₋`, `d(α \ W₋) ⊆ W₊`, `d⁻¹(α \ W₊) ⊆ W₋`,
then `⟨a, d⟩ ≅ F₂`, so `ContainsF2 H`. -/
theorem containsF2_of_four_set_pingPong {H α : Type*} [Group H]
    (act : H →* Equiv.Perm α) (a d : H)
    (Vp Vm Wp Wm : Set α) (u₀ : α)
    (hdisj : Disjoint Vp Vm ∧ Disjoint Vp Wp ∧ Disjoint Vp Wm ∧
      Disjoint Vm Wp ∧ Disjoint Vm Wm ∧ Disjoint Wp Wm)
    (hu₀ : u₀ ∉ Vp ∧ u₀ ∉ Vm ∧ u₀ ∉ Wp ∧ u₀ ∉ Wm)
    (ha : ∀ x, x ∉ Vm → act a x ∈ Vp)
    (hai : ∀ x, x ∉ Vp → act a⁻¹ x ∈ Vm)
    (hd : ∀ x, x ∉ Wm → act d x ∈ Wp)
    (hdi : ∀ x, x ∉ Wp → act d⁻¹ x ∈ Wm) :
    ContainsF2 H := by
  rcases hdisj with ⟨hd_VpVm, hd_VpWp, hd_VpWm, hd_VmWp, hd_VmWm, hd_WpWm⟩
  rcases hu₀ with ⟨hu_Vp, hu_Vm, hu_Wp, hu_Wm⟩
  let gen : Fin 2 → H := fun i => if i = 0 then a else d
  let f : FreeGroup (Fin 2) →* H := FreeGroup.lift gen
  let targetSet : Fin 2 × Bool → Set α := fun p =>
    if p.1 = 0 then (if p.2 then Vp else Vm) else (if p.2 then Wp else Wm)
  have hfin2_eq : ∀ {i j : Fin 2}, i ≠ 0 → j ≠ 0 → i = j := by
    intro i j hi hj
    have hi0 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    have hj0 : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    have hi2 := i.isLt
    have hj2 := j.isLt
    exact Fin.ext (by omega)
  have hbase : ∀ p : Fin 2 × Bool,
      act (cond p.2 (gen p.1) (gen p.1)⁻¹) u₀ ∈ targetSet p := by
    rintro ⟨i, b⟩
    by_cases hi : i = 0
    · cases b with
      | false =>
        simp only [gen, targetSet, hi, if_true, if_false, Bool.false_eq_true, cond_false]
        exact hai u₀ hu_Vp
      | true =>
        simp only [gen, targetSet, hi, if_true, cond_true]
        exact ha u₀ hu_Vm
    · cases b with
      | false =>
        simp only [gen, targetSet, hi, if_false, Bool.false_eq_true, cond_false]
        exact hdi u₀ hu_Wp
      | true =>
        simp only [gen, targetSet, hi, if_false, if_true, cond_true]
        exact hd u₀ hu_Wm
  have hstep : ∀ (p : Fin 2 × Bool) (y : α) (q : Fin 2 × Bool),
      (p.1 = q.1 → p.2 = q.2) → y ∈ targetSet q →
      act (cond p.2 (gen p.1) (gen p.1)⁻¹) y ∈ targetSet p := by
    rintro ⟨i, b⟩ y ⟨j, c⟩ hpq hy
    by_cases hi : i = 0
    · cases b with
      | false =>
        simp only [gen, targetSet, hi, if_true, if_false, Bool.false_eq_true, cond_false]
        refine hai y ?_
        by_cases hj : j = 0
        · have hc : false = c := hpq (hi.trans hj.symm)
          subst hc
          simp only [targetSet, hj, if_true, if_false, Bool.false_eq_true] at hy
          exact Set.disjoint_right.mp hd_VpVm hy
        · cases c with
          | false =>
            simp only [targetSet, hj, if_false, Bool.false_eq_true] at hy
            exact Set.disjoint_right.mp hd_VpWm hy
          | true =>
            simp only [targetSet, hj, if_false, if_true] at hy
            exact Set.disjoint_right.mp hd_VpWp hy
      | true =>
        simp only [gen, targetSet, hi, if_true, cond_true]
        refine ha y ?_
        by_cases hj : j = 0
        · have hc : true = c := hpq (hi.trans hj.symm)
          subst hc
          simp only [targetSet, hj, if_true] at hy
          exact Set.disjoint_left.mp hd_VpVm hy
        · cases c with
          | false =>
            simp only [targetSet, hj, if_false, Bool.false_eq_true] at hy
            exact Set.disjoint_right.mp hd_VmWm hy
          | true =>
            simp only [targetSet, hj, if_false, if_true] at hy
            exact Set.disjoint_right.mp hd_VmWp hy
    · cases b with
      | false =>
        simp only [gen, targetSet, hi, if_false, Bool.false_eq_true, cond_false]
        refine hdi y ?_
        by_cases hj : j = 0
        · cases c with
          | false =>
            simp only [targetSet, hj, if_true, if_false, Bool.false_eq_true] at hy
            exact Set.disjoint_left.mp hd_VmWp hy
          | true =>
            simp only [targetSet, hj, if_true] at hy
            exact Set.disjoint_left.mp hd_VpWp hy
        · have hc : false = c := hpq (hfin2_eq hi hj)
          subst hc
          simp only [targetSet, hj, if_false, Bool.false_eq_true] at hy
          exact Set.disjoint_right.mp hd_WpWm hy
      | true =>
        simp only [gen, targetSet, hi, if_false, if_true, cond_true]
        refine hd y ?_
        by_cases hj : j = 0
        · cases c with
          | false =>
            simp only [targetSet, hj, if_true, if_false, Bool.false_eq_true] at hy
            exact Set.disjoint_left.mp hd_VmWm hy
          | true =>
            simp only [targetSet, hj, if_true] at hy
            exact Set.disjoint_left.mp hd_VpWm hy
        · have hc : true = c := hpq (hfin2_eq hi hj)
          subst hc
          simp only [targetSet, hj, if_false, if_true] at hy
          exact Set.disjoint_left.mp hd_WpWm hy
  have hword : ∀ (tl : List (Fin 2 × Bool)) (p : Fin 2 × Bool),
      FreeGroup.IsReduced (p :: tl) →
      act (f (FreeGroup.mk (p :: tl))) u₀ ∈ targetSet p := by
    intro tl
    induction tl with
    | nil =>
      intro p _
      have hmk : f (FreeGroup.mk [p]) = cond p.2 (gen p.1) (gen p.1)⁻¹ := by
        simp [f, FreeGroup.lift_mk]
      rw [hmk]
      exact hbase p
    | cons q tl' ih =>
      intro p hred
      obtain ⟨hpq, hred'⟩ := FreeGroup.isReduced_cons_cons.mp hred
      have hmk : f (FreeGroup.mk (p :: q :: tl')) =
          cond p.2 (gen p.1) (gen p.1)⁻¹ * f (FreeGroup.mk (q :: tl')) := by
        simp only [f, FreeGroup.lift_mk, List.map_cons, List.prod_cons]
      rw [hmk, map_mul, Equiv.Perm.mul_apply]
      exact hstep p _ q hpq (ih q hred')
  refine ⟨f, fun w₁ w₂ hw => ?_⟩
  suffices hker : ∀ w : FreeGroup (Fin 2), f w = 1 → w = 1 by
    have h1 : f (w₁⁻¹ * w₂) = 1 := by rw [map_mul, map_inv, hw, inv_mul_cancel]
    calc
      w₁ = w₁ * 1 := (mul_one w₁).symm
      _ = w₁ * (w₁⁻¹ * w₂) := by rw [hker _ h1]
      _ = w₂ := mul_inv_cancel_left w₁ w₂
  intro w hfw
  obtain ⟨L, hLred, hLmk⟩ := exists_isReduced_mk w
  cases L with
  | nil =>
    exact hLmk.symm.trans FreeGroup.one_eq_mk.symm
  | cons p tl =>
    have hmem : act (f (FreeGroup.mk (p :: tl))) u₀ ∈ targetSet p := hword tl p hLred
    rw [hLmk, hfw, map_one, Equiv.Perm.one_apply] at hmem
    rcases p with ⟨i, b⟩
    by_cases hi : i = 0
    · cases b with
      | false =>
        simp only [targetSet, hi, if_true, if_false, Bool.false_eq_true] at hmem
        exact False.elim (hu_Vm hmem)
      | true =>
        simp only [targetSet, hi, if_true] at hmem
        exact False.elim (hu_Vp hmem)
    · cases b with
      | false =>
        simp only [targetSet, hi, if_false, Bool.false_eq_true] at hmem
        exact False.elim (hu_Wm hmem)
      | true =>
        simp only [targetSet, hi, if_false, if_true] at hmem
        exact False.elim (hu_Wp hmem)

/-- Boundary action `isoActBoundary g` is a visual homeomorphism on `∂X`. -/
theorem continuous_isoActBoundary {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (g : X ≃ᵢ X) :
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
    Continuous (isoActBoundary g) := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : Cslib.CompleteCAT0Space X := toCslibCAT0
  have hInd : Topology.IsInducing (fun ξ (n : ℕ) => rayFrom o ξ (n : ℝ)) := ⟨rfl⟩
  refine hInd.continuous_iff.mpr (continuous_pi fun n => ?_)
  change Continuous (fun ξ : VisualBoundary X => rayFrom o (isoActBoundary g ξ) (n : ℝ))
  by_cases hn : n = 0
  · subst hn
    have hconst : (fun ξ : VisualBoundary X => rayFrom o (isoActBoundary g ξ) ((0 : ℕ) : ℝ)) =
        fun _ => o := by
      ext ξ
      simp [rayFrom_zero]
    rw [hconst]
    exact continuous_const
  · set r : ℝ := (n : ℝ)
    have hr_pos : 0 < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hr_nn : 0 ≤ r := hr_pos.le
    set C : ℝ := dist o (g o)
    have hC_nn : 0 ≤ C := dist_nonneg
    have hseg_cont : Continuous (fun y : X => segPoint o y r) :=
      Metric.continuous_iff.mpr fun x ε hε =>
        ⟨ε, hε, fun y hy => (dist_segPoint_le o hr_nn y x).trans_lt hy⟩
    have hΦT_cont : ∀ {T : ℝ}, 0 ≤ T →
        Continuous (fun ξ : VisualBoundary X => segPoint o (g (rayFrom o ξ T)) r) :=
      fun hT => hseg_cont.comp (g.continuous.comp (continuous_rayFrom_eval o hT))
    rw [continuous_iff_continuousAt]
    intro ξ₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    set T : ℝ := max (r + C + 1) (6 * r * C / ε + 1)
    have hT_ge1 : r + C + 1 ≤ T := le_max_left _ _
    have hT_ge2 : 6 * r * C / ε + 1 ≤ T := le_max_right _ _
    have hT_pos : 0 < T := by linarith
    have hT_nn : 0 ≤ T := hT_pos.le
    have hunif : ∀ ξ : VisualBoundary X,
        dist (segPoint o (g (rayFrom o ξ T)) r) (rayFrom o (isoActBoundary g ξ) r) < ε / 3 := by
      intro ξ
      set η := isoActBoundary g ξ
      set y₁ := g (rayFrom o ξ T)
      set y₂ := rayFrom o η T
      have hy₁_eq : y₁ = rayFrom (g o) η T := (rayFrom_isoAct g o ξ hT_nn).symm
      have hdy : dist y₁ y₂ ≤ C := by
        rw [hy₁_eq]
        exact (dist_rayFrom_rayFrom_le (g o) o η hT_nn).trans_eq (dist_comm (g o) o)
      have hdy₂ : dist o y₂ = T := dist_base_rayFrom o η hT_nn
      have hd₁_lo : T - C ≤ dist o y₁ := by
        have htri := dist_triangle o y₁ y₂
        linarith
      have hd₁_hi : dist o y₁ ≤ T + C := by
        have htri := dist_triangle o y₂ y₁
        rw [dist_comm y₂ y₁] at htri
        linarith
      have hr_le_d₁ : r ≤ dist o y₁ := by linarith
      have hd₁_pos : 0 < dist o y₁ := by linarith
      have hr_le_T : r ≤ T := by linarith
      have hray_eq : rayFrom o η r = segPoint o y₂ r :=
        (segPoint_rayFrom o η hr_nn hr_le_T).symm
      rw [hray_eq]
      set u₁ : ℝ := r / dist o y₁
      set u₂ : ℝ := r / T
      have hu₁0 : 0 ≤ u₁ := div_nonneg hr_nn hd₁_pos.le
      have hu₁1 : u₁ ≤ 1 := (div_le_one₀ hd₁_pos).mpr hr_le_d₁
      have hu₂0 : 0 ≤ u₂ := div_nonneg hr_nn hT_pos.le
      have hu₂1 : u₂ ≤ 1 := (div_le_one₀ hT_pos).mpr hr_le_T
      have hseg₁ : segPoint o y₁ r = Cslib.CAT0.geod o y₁ u₁ := by
        rw [segPoint_eq_cslib_ray o y₁ hr_nn, min_eq_left hr_le_d₁]
        change Cslib.CAT0.geod o y₁ (min 1 (r / dist o y₁)) = Cslib.CAT0.geod o y₁ u₁
        rw [min_eq_right hu₁1]
      have hseg₂ : segPoint o y₂ r = Cslib.CAT0.geod o y₂ u₂ := by
        rw [segPoint_eq_cslib_ray o y₂ hr_nn, hdy₂, min_eq_left hr_le_T]
        change Cslib.CAT0.geod o y₂ (min 1 (r / dist o y₂)) = Cslib.CAT0.geod o y₂ u₂
        rw [hdy₂, min_eq_right hu₂1]
      rw [hseg₁, hseg₂]
      have hpart₁ : dist (Cslib.CAT0.geod o y₁ u₁) (Cslib.CAT0.geod o y₁ u₂) ≤ u₂ * C := by
        have hu₁_mul : u₁ * dist o y₁ = r := div_mul_cancel₀ r hd₁_pos.ne'
        have hu₂_mul : u₂ * T = r := div_mul_cancel₀ r hT_pos.ne'
        rcases le_total u₁ u₂ with hle | hle
        · rw [Cslib.CAT0.dist_geod_geod_self o y₁ hu₂0 hu₂1 hu₁0 hle]
          have hmul : u₂ * dist o y₁ ≤ u₂ * (T + C) :=
            mul_le_mul_of_nonneg_left hd₁_hi hu₂0
          rw [sub_mul, hu₁_mul]
          rw [mul_add, hu₂_mul] at hmul
          linarith
        · rw [dist_comm, Cslib.CAT0.dist_geod_geod_self o y₁ hu₁0 hu₁1 hu₂0 hle]
          have hmul : u₂ * (T - C) ≤ u₂ * dist o y₁ :=
            mul_le_mul_of_nonneg_left hd₁_lo hu₂0
          rw [sub_mul, hu₁_mul]
          rw [mul_sub, hu₂_mul] at hmul
          linarith
      have hpart₂ : dist (Cslib.CAT0.geod o y₁ u₂) (Cslib.CAT0.geod o y₂ u₂) ≤ u₂ * C :=
        (Cslib.CAT0.dist_geod_geod_le o y₁ y₂ hu₂0 hu₂1).trans
          (mul_le_mul_of_nonneg_left hdy hu₂0)
      have hsum : dist (Cslib.CAT0.geod o y₁ u₁) (Cslib.CAT0.geod o y₂ u₂) ≤ 2 * r * C / T := by
        have htri := dist_triangle (Cslib.CAT0.geod o y₁ u₁)
          (Cslib.CAT0.geod o y₁ u₂) (Cslib.CAT0.geod o y₂ u₂)
        have h2 : u₂ * C + u₂ * C = 2 * r * C / T := by
          dsimp only [u₂]
          ring
        linarith
      have hlt : 2 * r * C / T < ε / 3 := by
        rw [div_lt_iff₀ hT_pos]
        have h0 : 6 * r * C / ε < T := by linarith [hT_ge2]
        have h1 : 6 * r * C < T * ε := (div_lt_iff₀ hε).mp h0
        have h2 : 3 * (2 * r * C) = 6 * r * C := by ring
        have h3 : 3 * (ε / 3 * T) = T * ε := by ring
        rw [← h2, ← h3] at h1
        linarith
      exact hsum.trans_lt hlt
    have hcontAt := (hΦT_cont hT_nn).continuousAt (x := ξ₀)
    rw [ContinuousAt, Metric.tendsto_nhds] at hcontAt
    filter_upwards [hcontAt (ε / 3) (by positivity)] with ξ hξ
    have h1 := hunif ξ
    have h2 := hunif ξ₀
    have htri1 := dist_triangle (rayFrom o (isoActBoundary g ξ) r)
      (segPoint o (g (rayFrom o ξ T)) r) (segPoint o (g (rayFrom o ξ₀ T)) r)
    have htri2 := dist_triangle (rayFrom o (isoActBoundary g ξ) r)
      (segPoint o (g (rayFrom o ξ₀ T)) r) (rayFrom o (isoActBoundary g ξ₀) r)
    rw [dist_comm (rayFrom o (isoActBoundary g ξ) r) (segPoint o (g (rayFrom o ξ T)) r)] at htri1
    linarith

/-- `topSupport o lam` is visually closed. -/
theorem isClosed_topSupport {X : Type*} [MetricSpace X] (o : X)
    (lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o))) :
    @IsClosed _ (visualBoundaryTopology o) (topSupport o lam) := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro w hw
  have hnot : ¬ ∀ U : Set (VisualBoundary X), IsOpen U → w ∈ U → 0 < lam U := hw
  have hex : ∃ U : Set (VisualBoundary X), IsOpen U ∧ w ∈ U ∧ ¬ (0 < lam U) := by
    by_contra hno
    exact hnot fun U hUo hwU => by_contra fun hle => hno ⟨U, hUo, hwU, hle⟩
  obtain ⟨U, hUo, hwU, hle⟩ := hex
  refine ⟨U, fun z hzU hz_supp => hle (hz_supp U hUo hzU), hUo, hwU⟩

/-- If `K` is visually closed and `lam Kᶜ = 0`, then `topSupport o lam ⊆ K`. -/
theorem topSupport_subset_of_closed {X : Type*} [MetricSpace X] (o : X)
    {K : Set (VisualBoundary X)} (hK : @IsClosed _ (visualBoundaryTopology o) K)
    {lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o))}
    (hsupp : lam Kᶜ = 0) :
    topSupport o lam ⊆ K := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  intro w hw
  by_contra hwK
  have hpos : 0 < lam Kᶜ := hw Kᶜ hK.isOpen_compl hwK
  rw [hsupp] at hpos
  exact lt_irrefl 0 hpos

/-- In a second-countable space `(∂X, visualBoundaryTopology o)`, `lam (topSupport o lam)ᶜ = 0`. -/
theorem measure_compl_topSupport {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o))) :
    lam (topSupport o lam)ᶜ = 0 := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  haveI : SecondCountableTopology (VisualBoundary X) := secondCountable_visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  let B₀ : Set (Set (VisualBoundary X)) :=
    { b ∈ TopologicalSpace.countableBasis (VisualBoundary X) | lam b = 0 }
  have hB₀_count : B₀.Countable :=
    (TopologicalSpace.countable_countableBasis (VisualBoundary X)).mono (Set.sep_subset _ _)
  have hsub : (topSupport o lam)ᶜ ⊆ ⋃ b ∈ B₀, b := by
    intro w hw
    have hnot : ¬ ∀ U : Set (VisualBoundary X), IsOpen U → w ∈ U → 0 < lam U := hw
    have hex : ∃ U : Set (VisualBoundary X), IsOpen U ∧ w ∈ U ∧ lam U = 0 := by
      by_contra hno
      apply hnot
      intro U hUo hwU
      exact lt_of_le_of_ne zero_le (Ne.symm fun h0 => hno ⟨U, hUo, hwU, h0⟩)
    obtain ⟨U, hUo, hwU, hU0⟩ := hex
    obtain ⟨b, hb_mem, hwb, hbU⟩ :=
      (TopologicalSpace.isBasis_countableBasis (VisualBoundary X)).exists_subset_of_mem_open hwU hUo
    rw [Set.mem_iUnion₂]
    exact ⟨b, ⟨hb_mem, measure_mono_null hbU hU0⟩, hwb⟩
  exact measure_mono_null hsub ((measure_biUnion_null_iff hB₀_count).mpr fun b hb => hb.2)

/-- For a Borel probability measure `lam` on `(∂X, visualBoundaryTopology o)`, `topSupport o lam`
is nonempty. -/
theorem topSupport_nonempty {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) (lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)))
    (hprob : @IsProbabilityMeasure _ (@borel _ (visualBoundaryTopology o)) lam) :
    (topSupport o lam).Nonempty := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have h0 : lam (topSupport o lam)ᶜ = 0 := measure_compl_topSupport o lam
  rw [hne, Set.compl_empty] at h0
  have h1 : lam Set.univ = 1 := hprob.measure_univ
  exact one_ne_zero (h1.symm.trans h0)

private lemma geodesicRay_ext {X : Type*} [PseudoMetricSpace X]
    {r₁ r₂ : GeodesicRay X} (h : ∀ t, r₁.toFun t = r₂.toFun t) : r₁ = r₂ := by
  cases r₁ with
  | mk f₁ _ =>
    cases r₂ with
    | mk f₂ _ =>
      have hf : f₁ = f₂ := funext h
      subst hf
      rfl

private lemma isoActBoundary_one {X : Type*} [PseudoMetricSpace X] (ξ : VisualBoundary X) :
    isoActBoundary (1 : X ≃ᵢ X) ξ = ξ :=
  Quotient.inductionOn ξ fun r =>
    congrArg (Quotient.mk (asymptoticSetoid X))
      (geodesicRay_ext fun t => congrFun IsometryEquiv.coe_one (r.toFun t))

private lemma isoActBoundary_mul {X : Type*} [PseudoMetricSpace X]
    (g₁ g₂ : X ≃ᵢ X) (ξ : VisualBoundary X) :
    isoActBoundary (g₁ * g₂) ξ = isoActBoundary g₁ (isoActBoundary g₂ ξ) :=
  Quotient.inductionOn ξ fun r =>
    congrArg (Quotient.mk (asymptoticSetoid X))
      (geodesicRay_ext fun t => IsometryEquiv.mul_apply g₁ g₂ (r.toFun t))

private lemma invariant_of_support_invariant {X H : Type*} [PseudoMetricSpace X] [Group H]
    (ρ : H →* (X ≃ᵢ X)) (μ : SymmetricFinSuppGenProb H) (S : Set (VisualBoundary X))
    (hsupp : ∀ h ∈ μ.support, ∀ w ∈ S, isoActBoundary (ρ h) w ∈ S) :
    ∀ h : H, ∀ w ∈ S, isoActBoundary (ρ h) w ∈ S := by
  let G₀ : Subgroup H :=
    { carrier := { h : H | (∀ w ∈ S, isoActBoundary (ρ h) w ∈ S) ∧
        (∀ w ∈ S, isoActBoundary (ρ h⁻¹) w ∈ S) }
      mul_mem' := fun {a b} ha hb => by
        refine ⟨fun w hw => ?_, fun w hw => ?_⟩
        · rw [map_mul, isoActBoundary_mul]
          exact ha.1 _ (hb.1 w hw)
        · rw [mul_inv_rev, map_mul, isoActBoundary_mul]
          exact hb.2 _ (ha.2 w hw)
      one_mem' := by
        refine ⟨fun w hw => ?_, fun w hw => ?_⟩
        · rw [map_one, isoActBoundary_one]
          exact hw
        · rw [inv_one, map_one, isoActBoundary_one]
          exact hw
      inv_mem' := fun {a} ha => ⟨ha.2, by simpa only [inv_inv] using ha.1⟩ }
  have hle : Subgroup.closure (μ.support : Set H) ≤ G₀ := by
    rw [Subgroup.closure_le]
    intro h hh
    have hh_inv : h⁻¹ ∈ μ.support := by
      rw [μ.mem_support_iff, μ.symm]
      exact (μ.mem_support_iff h).mp hh
    exact ⟨hsupp h hh, hsupp h⁻¹ hh_inv⟩
  rw [μ.generates] at hle
  intro h w hw
  have hhG : h ∈ G₀ := hle (Subgroup.mem_top h)
  exact hhG.1 w hw

private lemma eq_of_sum_prob_mul_eq {H : Type*} [Group H]
    (μ : SymmetricFinSuppGenProb H) (v : H → ℝ≥0∞) {a : ℝ≥0∞} (ha_top : a ≠ ⊤)
    (hle : ∀ g ∈ μ.support, v g ≤ a)
    (hsum : ∑ g ∈ μ.support, ENNReal.ofReal (μ.prob g) * v g = a) :
    ∀ h ∈ μ.support, v h = a := by
  intro h hh
  have hv_top : ∀ g ∈ μ.support, v g ≠ ⊤ := fun g hg =>
    ne_top_of_le_ne_top ha_top (hle g hg)
  have hterm_top : ∀ g ∈ μ.support, ENNReal.ofReal (μ.prob g) * v g ≠ ⊤ := fun g hg =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hv_top g hg)
  have hreal : ∑ g ∈ μ.support, μ.prob g * (v g).toReal =
      ∑ g ∈ μ.support, μ.prob g * a.toReal := by
    calc
      ∑ g ∈ μ.support, μ.prob g * (v g).toReal
          = ∑ g ∈ μ.support, (ENNReal.ofReal (μ.prob g) * v g).toReal := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (μ.prob_nonneg g)]
      _ = (∑ g ∈ μ.support, ENNReal.ofReal (μ.prob g) * v g).toReal :=
            (ENNReal.toReal_sum hterm_top).symm
      _ = a.toReal := by rw [hsum]
      _ = 1 * a.toReal := (one_mul _).symm
      _ = (∑ g ∈ μ.support, μ.prob g) * a.toReal := by rw [μ.sum_eq_one]
      _ = ∑ g ∈ μ.support, μ.prob g * a.toReal := Finset.sum_mul _ _ _
  have herase : ∑ g ∈ μ.support.erase h, μ.prob g * (v g).toReal ≤
      ∑ g ∈ μ.support.erase h, μ.prob g * a.toReal :=
    Finset.sum_le_sum fun g hg =>
      mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono ha_top (hle g (Finset.mem_of_mem_erase hg)))
        (μ.prob_nonneg g)
  have h_le : μ.prob h * (v h).toReal ≤ μ.prob h * a.toReal :=
    mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ha_top (hle h hh)) (μ.prob_nonneg h)
  have hsplit₁ := Finset.sum_erase_add μ.support (fun g => μ.prob g * (v g).toReal) hh
  have hsplit₂ := Finset.sum_erase_add μ.support (fun g => μ.prob g * a.toReal) hh
  have hmul_eq : μ.prob h * (v h).toReal = μ.prob h * a.toReal := by linarith
  have hprob_pos : 0 < μ.prob h := (μ.mem_support_iff h).mp hh
  have htoReal_eq : (v h).toReal = a.toReal :=
    mul_left_cancel₀ (ne_of_gt hprob_pos) hmul_eq
  exact (ENNReal.toReal_eq_toReal_iff' (hv_top h hh) ha_top).mp htoReal_eq

/-- If `lam` is `μ`-stationary on `K`, then `topSupport o lam` is `H`-invariant. -/
theorem topSupport_invariant_of_stationary {X H : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] [Group H] (ρ : H →* (X ≃ᵢ X)) (o : X) (μ : SymmetricFinSuppGenProb H)
    {K : Set (VisualBoundary X)}
    {lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o))}
    (hstat : IsStationaryProbOn ρ o μ K lam) :
    ∀ h : H, ∀ w ∈ topSupport o lam, isoActBoundary (ρ h) w ∈ topSupport o lam := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : BorelSpace (VisualBoundary X) := ⟨rfl⟩
  haveI : IsProbabilityMeasure lam := hstat.1
  let A : Set (VisualBoundary X) := topSupport o lam
  have hA_closed : IsClosed A := isClosed_topSupport o lam
  have hA_one : lam A = 1 := by
    have h1 := measure_add_measure_compl (μ := lam) hA_closed.measurableSet
    rw [measure_compl_topSupport o lam, add_zero, measure_univ] at h1
    exact h1
  refine invariant_of_support_invariant ρ μ A fun h hh => ?_
  have hpre_closed : IsClosed ((isoActBoundary (ρ h)) ⁻¹' A) :=
    hA_closed.preimage (continuous_isoActBoundary o (ρ h))
  have hsum : ∑ g ∈ μ.support, ENNReal.ofReal (μ.prob g) * lam ((isoActBoundary (ρ g)) ⁻¹' A) = 1 := by
    rw [hstat.2.2 A hA_closed.measurableSet, hA_one]
  have hle : ∀ g ∈ μ.support, lam ((isoActBoundary (ρ g)) ⁻¹' A) ≤ 1 := fun g _ =>
    (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hpre_one : lam ((isoActBoundary (ρ h)) ⁻¹' A) = 1 :=
    eq_of_sum_prob_mul_eq μ (fun g => lam ((isoActBoundary (ρ g)) ⁻¹' A)) (by simp)
      hle hsum h hh
  have hpre_compl_zero : lam ((isoActBoundary (ρ h)) ⁻¹' A)ᶜ = 0 := by
    rw [prob_compl_eq_one_sub hpre_closed.measurableSet, hpre_one, tsub_self]
  exact topSupport_subset_of_closed o hpre_closed hpre_compl_zero

/-- Any `μ`-stationary probability measure on a visually compact `H`-invariant set `K` with no
finite `H`-orbit is nonatomic. -/
theorem isNonatomic_of_stationary_no_finite_orbit {X H : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] [Group H] (ρ : H →* (X ≃ᵢ X)) (o : X) (μ : SymmetricFinSuppGenProb H)
    {K : Set (VisualBoundary X)}
    (hK_comp : @IsCompact _ (visualBoundaryTopology o) K)
    (hK_nofin : ∀ w ∈ K, ¬ (Set.range (fun h : H => isoActBoundary (ρ h) w)).Finite)
    {lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o))}
    (hstat : IsStationaryProbOn ρ o μ K lam) :
    IsNonatomicMeasure o lam := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  haveI : T2Space (VisualBoundary X) := t2Space_visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : BorelSpace (VisualBoundary X) := ⟨rfl⟩
  haveI : IsProbabilityMeasure lam := hstat.1
  have _ := hK_comp
  by_contra hnot
  have hex : ∃ w₀ : VisualBoundary X, lam {w₀} ≠ 0 := by
    by_contra h0
    exact hnot fun w => by_contra fun hw => h0 ⟨w, hw⟩
  obtain ⟨w₀, hw₀⟩ := hex
  have hw₀_le_one : lam {w₀} ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hw₀_top : lam {w₀} ≠ ⊤ := ne_top_of_le_ne_top (by simp) hw₀_le_one
  let S₀ : Set (VisualBoundary X) := { w : VisualBoundary X | lam {w₀} ≤ lam {w} }
  have hS₀_fin : S₀.Finite := by
    by_contra hS₀_inf
    have hInf : S₀.Infinite := hS₀_inf
    set δ : ℝ := (lam {w₀}).toReal
    have hδ_pos : 0 < δ := ENNReal.toReal_pos hw₀ hw₀_top
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
    obtain ⟨F, hF_sub, hF_card⟩ := hInf.exists_subset_card_eq m
    have hdisj : Set.PairwiseDisjoint (F : Set (VisualBoundary X))
        (fun w => ({w} : Set (VisualBoundary X))) := by
      intro u _ v _ huv
      exact Set.disjoint_singleton.mpr huv
    have hsum_le : ∑ w ∈ F, lam {w} ≤ 1 := by
      rw [← measure_biUnion_finset hdisj (fun w _ => isClosed_singleton.measurableSet)]
      exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    have hF_top : ∀ w ∈ F, lam {w} ≠ ⊤ := fun w _ =>
      ne_top_of_le_ne_top (by simp) ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
    have hreal_le : ∑ w ∈ F, (lam {w}).toReal ≤ 1 := by
      have h1 := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) hsum_le
      rwa [ENNReal.toReal_sum hF_top, ENNReal.toReal_one] at h1
    have hreal_ge : (m : ℝ) * δ ≤ ∑ w ∈ F, (lam {w}).toReal := by
      calc
        (m : ℝ) * δ = ∑ _w ∈ F, δ := by
          rw [Finset.sum_const, hF_card, nsmul_eq_mul]
        _ ≤ ∑ w ∈ F, (lam {w}).toReal :=
          Finset.sum_le_sum fun w hw =>
            ENNReal.toReal_mono (hF_top w hw) (hF_sub (Finset.mem_coe.mpr hw))
    have hgt : 1 < (m : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hm
    linarith
  let F₀ : Finset (VisualBoundary X) := hS₀_fin.toFinset
  have hw₀_S₀ : w₀ ∈ S₀ := Set.mem_ofPred.mpr (le_refl (lam {w₀}))
  have hF₀_ne : F₀.Nonempty := ⟨w₀, hS₀_fin.mem_toFinset.mpr hw₀_S₀⟩
  obtain ⟨w_max, hw_max_mem, hw_max_ge⟩ := Finset.exists_max_image F₀ (fun w => lam {w}) hF₀_ne
  set a : ℝ≥0∞ := lam {w_max}
  have hw₀_le_a : lam {w₀} ≤ a := Set.mem_ofPred.mp (hS₀_fin.mem_toFinset.mp hw_max_mem)
  have ha_ne_zero : a ≠ 0 := fun ha0 => hw₀ (le_antisymm (hw₀_le_a.trans_eq ha0) zero_le)
  have ha_top : a ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
  have hall_le_a : ∀ w : VisualBoundary X, lam {w} ≤ a := by
    intro w
    by_cases hwS : lam {w₀} ≤ lam {w}
    · exact hw_max_ge w (hS₀_fin.mem_toFinset.mpr (Set.mem_ofPred.mpr hwS))
    · exact (not_le.mp hwS).le.trans hw₀_le_a
  let M : Set (VisualBoundary X) := { w : VisualBoundary X | lam {w} = a }
  have hM_sub_S₀ : M ⊆ S₀ := fun w hw =>
    Set.mem_ofPred.mpr (hw₀_le_a.trans_eq (Set.mem_ofPred.mp hw).symm)
  have hM_fin : M.Finite := hS₀_fin.subset hM_sub_S₀
  have hpre_singleton : ∀ (g : H) (w : VisualBoundary X),
      (isoActBoundary (ρ g)) ⁻¹' ({w} : Set (VisualBoundary X)) = {isoActBoundary (ρ g⁻¹) w} := by
    intro g w
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hu
      have h1 := congrArg (isoActBoundary (ρ g⁻¹)) hu
      rwa [← isoActBoundary_mul, ← map_mul, inv_mul_cancel, map_one, isoActBoundary_one] at h1
    · rintro rfl
      rw [← isoActBoundary_mul, ← map_mul, mul_inv_cancel, map_one, isoActBoundary_one]
  have hM_inv : ∀ h : H, ∀ w ∈ M, isoActBoundary (ρ h) w ∈ M := by
    refine invariant_of_support_invariant ρ μ M fun h hh w hw => ?_
    have hh_inv : h⁻¹ ∈ μ.support := by
      rw [μ.mem_support_iff, μ.symm]
      exact (μ.mem_support_iff h).mp hh
    have hsum : ∑ g ∈ μ.support, ENNReal.ofReal (μ.prob g) * lam {isoActBoundary (ρ g⁻¹) w} = a := by
      have hst := hstat.2.2 {w} isClosed_singleton.measurableSet
      have hw_eq : lam {w} = a := Set.mem_ofPred.mp hw
      rw [hw_eq] at hst
      simpa only [hpre_singleton] using hst
    have hle : ∀ g ∈ μ.support, lam {isoActBoundary (ρ g⁻¹) w} ≤ a :=
      fun g _ => hall_le_a _
    have heq := eq_of_sum_prob_mul_eq μ (fun g => lam {isoActBoundary (ρ g⁻¹) w})
      ha_top hle hsum h⁻¹ hh_inv
    rw [inv_inv] at heq
    exact Set.mem_ofPred.mpr heq
  have hw_max_M : w_max ∈ M := Set.mem_ofPred.mpr rfl
  have hw_max_K : w_max ∈ K := by
    by_contra hwK
    have hwKc : w_max ∈ Kᶜ := (Set.mem_compl_iff K w_max).mpr hwK
    have h0 : lam {w_max} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hwKc) hstat.2.1
    exact ha_ne_zero h0
  have horb_sub : Set.range (fun h : H => isoActBoundary (ρ h) w_max) ⊆ M := by
    rintro _ ⟨h, rfl⟩
    exact hM_inv h w_max hw_max_M
  exact hK_nofin w_max hw_max_K (hM_fin.subset horb_sub)

private lemma sum_range_sub_eq (u : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (u (k + 1) - u k) = u (n + 1) - u 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- **Existence of a `μ`-stationary Borel probability measure** on any nonempty visually compact
`H`-invariant subset `K ⊆ ∂X` (Krylov–Bogoliubov via Prokhorov compactness of `ProbabilityMeasure`). -/
theorem exists_stationaryProbOn {X H : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] [Group H] (ρ : H →* (X ≃ᵢ X)) (o : X) (μ : SymmetricFinSuppGenProb H)
    {K : Set (VisualBoundary X)} (hK_ne : K.Nonempty)
    (hK_comp : @IsCompact _ (visualBoundaryTopology o) K)
    (hK_inv : ∀ h : H, ∀ w ∈ K, isoActBoundary (ρ h) w ∈ K) :
    ∃ lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)),
      IsStationaryProbOn ρ o μ K lam := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  haveI : CompactSpace (VisualBoundary X) := compactSpace_visualBoundaryTopology o
  haveI : T2Space (VisualBoundary X) := t2Space_visualBoundaryTopology o
  have hInd : Topology.IsInducing (fun ξ (n : ℕ) => rayFrom o ξ (n : ℝ)) := ⟨rfl⟩
  haveI : TopologicalSpace.PseudoMetrizableSpace (VisualBoundary X) := hInd.pseudoMetrizableSpace
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : BorelSpace (VisualBoundary X) := ⟨rfl⟩
  have hKc_mble : MeasurableSet Kᶜ := hK_comp.isClosed.measurableSet.compl
  let stepMeas : Measure (VisualBoundary X) → Measure (VisualBoundary X) := fun ν =>
    ∑ h ∈ μ.support, ENNReal.ofReal (μ.prob h) • ν.map (isoActBoundary (ρ h))
  have hstep_apply : ∀ (ν : Measure (VisualBoundary X)) {B : Set (VisualBoundary X)},
      MeasurableSet B →
      stepMeas ν B = ∑ h ∈ μ.support, ENNReal.ofReal (μ.prob h) * ν ((isoActBoundary (ρ h)) ⁻¹' B) := by
    intro ν B hB
    simp only [stepMeas, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Measure.map_apply (continuous_isoActBoundary o (ρ h)).measurable hB]
  have hstep_prob : ∀ (ν : Measure (VisualBoundary X)),
      IsProbabilityMeasure ν → IsProbabilityMeasure (stepMeas ν) := by
    intro ν hν
    refine ⟨?_⟩
    rw [hstep_apply ν MeasurableSet.univ]
    have h1 : ∀ h ∈ μ.support,
        ENNReal.ofReal (μ.prob h) * ν ((isoActBoundary (ρ h)) ⁻¹' Set.univ) =
        ENNReal.ofReal (μ.prob h) := by
      intro h _
      rw [Set.preimage_univ, hν.measure_univ, mul_one]
    rw [Finset.sum_congr rfl h1, ← ENNReal.ofReal_sum_of_nonneg (fun h _ => μ.prob_nonneg h),
      μ.sum_eq_one, ENNReal.ofReal_one]
  have hstep_supp : ∀ (ν : Measure (VisualBoundary X)),
      ν Kᶜ = 0 → stepMeas ν Kᶜ = 0 := by
    intro ν hνK
    rw [hstep_apply ν hKc_mble]
    refine Finset.sum_eq_zero fun h _ => ?_
    have hsub : (isoActBoundary (ρ h)) ⁻¹' Kᶜ ⊆ Kᶜ := fun w hw hwK => hw (hK_inv h w hwK)
    rw [measure_mono_null hsub hνK, mul_zero]
  obtain ⟨w₀, hw₀⟩ := hK_ne
  let ν₀ : Measure (VisualBoundary X) := Measure.dirac w₀
  have hiter_prob_supp : ∀ k : ℕ,
      IsProbabilityMeasure (stepMeas^[k] ν₀) ∧ (stepMeas^[k] ν₀) Kᶜ = 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨Measure.dirac.isProbabilityMeasure, ?_⟩
      change Measure.dirac w₀ Kᶜ = 0
      rw [Measure.dirac_apply' w₀ hKc_mble]
      exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hw₀) _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨hstep_prob _ ih.1, hstep_supp _ ih.2⟩
  let lamSeq : ℕ → Measure (VisualBoundary X) := fun n =>
    ENNReal.ofReal (1 / ((n : ℝ) + 1)) • ∑ k ∈ Finset.range (n + 1), stepMeas^[k] ν₀
  have hlamSeq_prob : ∀ n : ℕ, IsProbabilityMeasure (lamSeq n) := by
    intro n
    refine ⟨?_⟩
    simp only [lamSeq, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
    have h1 : ∀ k ∈ Finset.range (n + 1), (stepMeas^[k] ν₀) Set.univ = ENNReal.ofReal (1 : ℝ) := by
      intro k _
      rw [(hiter_prob_supp k).1.measure_univ, ENNReal.ofReal_one]
    rw [Finset.sum_congr rfl h1, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => zero_le_one)]
    have hsum_one : ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) = (n : ℝ) + 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one]
    rw [hsum_one]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1)),
      one_div_mul_cancel hpos.ne', ENNReal.ofReal_one]
  have hlamSeq_supp : ∀ n : ℕ, lamSeq n Kᶜ = 0 := by
    intro n
    simp only [lamSeq, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero fun k _ => (hiter_prob_supp k).2, mul_zero]
  let probSeq : ℕ → ProbabilityMeasure (VisualBoundary X) := fun n =>
    ⟨lamSeq n, hlamSeq_prob n⟩
  let S : Set (ProbabilityMeasure (VisualBoundary X)) :=
    { ν : ProbabilityMeasure (VisualBoundary X) | ∀ _ : ℕ, ν Kᶜ ≤ (0 : ℝ≥0) }
  have hS_comp : IsCompact S :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      tendsto_const_nhds (fun _ => hK_comp) (Or.inr monotone_const)
  have hprobSeq_mem : ∀ n : ℕ, probSeq n ∈ S := by
    intro n _
    have h0 : probSeq n Kᶜ = 0 :=
      (ProbabilityMeasure.null_iff_toMeasure_null (probSeq n) Kᶜ).mpr (hlamSeq_supp n)
    rw [h0]
  let ℱ : Ultrafilter ℕ := Ultrafilter.of atTop
  have hℱ_le : (ℱ : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hmap_mem : S ∈ ℱ.map probSeq :=
    Ultrafilter.mem_map.mpr (Filter.Eventually.of_forall hprobSeq_mem)
  obtain ⟨νlim, hνlim_mem, hνlim_le⟩ := hS_comp.ultrafilter_le_nhds' (ℱ.map probSeq) hmap_mem
  have hνlim_tendsto : Tendsto probSeq (ℱ : Filter ℕ) (𝓝 νlim) := by
    rwa [Ultrafilter.coe_map] at hνlim_le
  have hνlim_supp : (νlim : Measure (VisualBoundary X)) Kᶜ = 0 := by
    have h0 : νlim Kᶜ = 0 := nonpos_iff_eq_zero.mp (hνlim_mem 0)
    exact (ProbabilityMeasure.null_iff_toMeasure_null νlim Kᶜ).mp h0
  let compAct (h : H) (f : BoundedContinuousFunction (VisualBoundary X) ℝ≥0) :
      BoundedContinuousFunction (VisualBoundary X) ℝ≥0 :=
    f.compContinuous ⟨isoActBoundary (ρ h), continuous_isoActBoundary o (ρ h)⟩
  let I (m : Measure (VisualBoundary X))
      (f : BoundedContinuousFunction (VisualBoundary X) ℝ≥0) : ℝ :=
    (∫⁻ x, (f x : ℝ≥0∞) ∂m).toReal
  have hI_step : ∀ (m : Measure (VisualBoundary X)), IsProbabilityMeasure m →
      ∀ (f : BoundedContinuousFunction (VisualBoundary X) ℝ≥0),
      I (stepMeas m) f = ∑ h ∈ μ.support, μ.prob h * I m (compAct h f) := by
    intro m hm f
    dsimp only [I, stepMeas]
    rw [lintegral_finsetSum_measure]
    have hterm_eq : ∀ h ∈ μ.support,
        ∫⁻ x, (f x : ℝ≥0∞) ∂(ENNReal.ofReal (μ.prob h) • m.map (isoActBoundary (ρ h))) =
        ENNReal.ofReal (μ.prob h) * ∫⁻ x, ((compAct h f) x : ℝ≥0∞) ∂m := by
      intro h _
      rw [lintegral_smul_measure, smul_eq_mul,
        lintegral_map (BoundedContinuousFunction.measurable_coe_ennreal_comp f)
          (continuous_isoActBoundary o (ρ h)).measurable]
      simp only [compAct, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
    rw [Finset.sum_congr rfl hterm_eq]
    have hterm_top : ∀ h ∈ μ.support,
        ENNReal.ofReal (μ.prob h) * ∫⁻ x, ((compAct h f) x : ℝ≥0∞) ∂m ≠ ⊤ := fun h _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (BoundedContinuousFunction.lintegral_lt_top_of_nnreal m (compAct h f)).ne
    rw [ENNReal.toReal_sum hterm_top]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (μ.prob_nonneg h)]
  have hI_lamSeq : ∀ (n : ℕ) (f : BoundedContinuousFunction (VisualBoundary X) ℝ≥0),
      I (lamSeq n) f =
        (1 / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range (n + 1), I (stepMeas^[k] ν₀) f := by
    intro n f
    dsimp only [I, lamSeq]
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_finsetSum_measure, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1))]
    have hterm_top : ∀ k ∈ Finset.range (n + 1),
        ∫⁻ x, (f x : ℝ≥0∞) ∂(stepMeas^[k] ν₀) ≠ ⊤ := fun k _ => by
      haveI : IsProbabilityMeasure (stepMeas^[k] ν₀) := (hiter_prob_supp k).1
      exact (BoundedContinuousFunction.lintegral_lt_top_of_nnreal (stepMeas^[k] ν₀) f).ne
    rw [ENNReal.toReal_sum hterm_top]
  have hI_bdd : ∀ (m : Measure (VisualBoundary X)), IsProbabilityMeasure m →
      ∀ (f : BoundedContinuousFunction (VisualBoundary X) ℝ≥0),
      0 ≤ I m f ∧ I m f ≤ (nndist 0 f : ℝ) := by
    intro m hm f
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have hle : ∫⁻ x, (f x : ℝ≥0∞) ∂m ≤ (nndist 0 f : ℝ≥0∞) := by
      calc
        ∫⁻ x, (f x : ℝ≥0∞) ∂m ≤ ∫⁻ _x, (nndist 0 f : ℝ≥0∞) ∂m :=
          lintegral_mono fun x =>
            ENNReal.coe_le_coe.mpr (BoundedContinuousFunction.apply_le_nndist_zero f x)
        _ = (nndist 0 f : ℝ≥0∞) * m Set.univ := lintegral_const _
        _ = (nndist 0 f : ℝ≥0∞) := by rw [hm.measure_univ, mul_one]
    have h1 := ENNReal.toReal_mono ENNReal.coe_ne_top hle
    simpa only [ENNReal.coe_toReal] using h1
  have hI_tendsto : ∀ (g : BoundedContinuousFunction (VisualBoundary X) ℝ≥0),
      Tendsto (fun n => I (lamSeq n) g) (ℱ : Filter ℕ) (𝓝 (I (νlim : Measure _) g)) := by
    intro g
    have hlin :=
      (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hνlim_tendsto) g
    have htop : (∫⁻ x, (g x : ℝ≥0∞) ∂(νlim : Measure (VisualBoundary X))) ≠ ⊤ :=
      (BoundedContinuousFunction.lintegral_lt_top_of_nnreal (νlim : Measure (VisualBoundary X)) g).ne
    simpa only [Function.comp_def, I, probSeq, ProbabilityMeasure.coe_mk] using
      (ENNReal.tendsto_toReal htop).comp hlin
  have hstep_eq : stepMeas (νlim : Measure (VisualBoundary X)) = (νlim : Measure (VisualBoundary X)) := by
    haveI : IsProbabilityMeasure (stepMeas (νlim : Measure (VisualBoundary X))) :=
      hstep_prob (νlim : Measure (VisualBoundary X)) νlim.prop
    refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
    have htop₁ : (∫⁻ x, (f x : ℝ≥0∞) ∂stepMeas (νlim : Measure (VisualBoundary X))) ≠ ⊤ :=
      (BoundedContinuousFunction.lintegral_lt_top_of_nnreal _ f).ne
    have htop₂ : (∫⁻ x, (f x : ℝ≥0∞) ∂(νlim : Measure (VisualBoundary X))) ≠ ⊤ :=
      (BoundedContinuousFunction.lintegral_lt_top_of_nnreal _ f).ne
    refine (ENNReal.toReal_eq_toReal_iff' htop₁ htop₂).mp ?_
    change I (stepMeas (νlim : Measure _)) f = I (νlim : Measure _) f
    have hdiff_eq : ∀ n : ℕ,
        I (stepMeas (lamSeq n)) f - I (lamSeq n) f =
          (1 / ((n : ℝ) + 1)) * (I (stepMeas^[n + 1] ν₀) f - I (stepMeas^[0] ν₀) f) := by
      intro n
      rw [hI_step (lamSeq n) (hlamSeq_prob n) f]
      have hswap : ∑ h ∈ μ.support, μ.prob h * I (lamSeq n) (compAct h f) =
          (1 / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range (n + 1), I (stepMeas^[k + 1] ν₀) f := by
        calc
          ∑ h ∈ μ.support, μ.prob h * I (lamSeq n) (compAct h f)
              = ∑ h ∈ μ.support, μ.prob h *
                  ((1 / ((n : ℝ) + 1)) *
                    ∑ k ∈ Finset.range (n + 1), I (stepMeas^[k] ν₀) (compAct h f)) := by
                refine Finset.sum_congr rfl fun h _ => ?_
                rw [hI_lamSeq n (compAct h f)]
          _ = (1 / ((n : ℝ) + 1)) *
                ∑ h ∈ μ.support, ∑ k ∈ Finset.range (n + 1),
                  μ.prob h * I (stepMeas^[k] ν₀) (compAct h f) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun h _ => ?_
                rw [← mul_assoc, mul_comm (μ.prob h) (1 / ((n : ℝ) + 1)), mul_assoc, Finset.mul_sum]
          _ = (1 / ((n : ℝ) + 1)) *
                ∑ k ∈ Finset.range (n + 1), ∑ h ∈ μ.support,
                  μ.prob h * I (stepMeas^[k] ν₀) (compAct h f) := by
                rw [Finset.sum_comm]
          _ = (1 / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range (n + 1), I (stepMeas^[k + 1] ν₀) f := by
                congr 1
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Function.iterate_succ_apply',
                  ← hI_step (stepMeas^[k] ν₀) (hiter_prob_supp k).1 f]
      rw [hswap, hI_lamSeq n f, ← mul_sub, ← Finset.sum_sub_distrib,
        sum_range_sub_eq (fun k => I (stepMeas^[k] ν₀) f) n]
    set C : ℝ := (nndist 0 f : ℝ)
    have hdiff_tendsto_zero :
        Tendsto (fun n : ℕ => I (stepMeas (lamSeq n)) f - I (lamSeq n) f) atTop (𝓝 0) := by
      rw [tendsto_order]
      refine ⟨fun a ha => ?_, fun b hb => ?_⟩
      · rw [Filter.eventually_atTop]
        have ha_pos : 0 < -a := neg_pos.mpr ha
        obtain ⟨N, hN⟩ := exists_nat_gt (C / (-a))
        refine ⟨N, fun n hn => ?_⟩
        rw [hdiff_eq n]
        have hb1 := hI_bdd (stepMeas^[n + 1] ν₀) (hiter_prob_supp (n + 1)).1 f
        have hb0 := hI_bdd (stepMeas^[0] ν₀) (hiter_prob_supp 0).1 f
        have hsub : -C ≤ I (stepMeas^[n + 1] ν₀) f - I (stepMeas^[0] ν₀) f := by linarith
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hinv_nn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        have hm := mul_le_mul_of_nonneg_left hsub hinv_nn
        have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have hdiv_lt : C / (-a) < (n : ℝ) + 1 := by linarith [hN, hN_le]
        have hlt1 : C < ((n : ℝ) + 1) * (-a) := (div_lt_iff₀ ha_pos).mp hdiv_lt
        have hlt1' : a * ((n : ℝ) + 1) < -C := by
          linarith [hlt1, show ((n : ℝ) + 1) * (-a) = -(a * ((n : ℝ) + 1)) by ring]
        have hlt2 : a < -C / ((n : ℝ) + 1) := (lt_div_iff₀ hpos).mpr hlt1'
        have heq_div : (1 / ((n : ℝ) + 1)) * (-C) = -C / ((n : ℝ) + 1) := by ring
        exact (hlt2.trans_eq heq_div.symm).trans_le hm
      · rw [Filter.eventually_atTop]
        obtain ⟨N, hN⟩ := exists_nat_gt (C / b)
        refine ⟨N, fun n hn => ?_⟩
        rw [hdiff_eq n]
        have hb1 := hI_bdd (stepMeas^[n + 1] ν₀) (hiter_prob_supp (n + 1)).1 f
        have hb0 := hI_bdd (stepMeas^[0] ν₀) (hiter_prob_supp 0).1 f
        have hsub : I (stepMeas^[n + 1] ν₀) f - I (stepMeas^[0] ν₀) f ≤ C := by linarith
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hinv_nn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        have hm := mul_le_mul_of_nonneg_left hsub hinv_nn
        have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have hdiv_lt : C / b < (n : ℝ) + 1 := by linarith [hN, hN_le]
        have hlt1 : C < ((n : ℝ) + 1) * b := (div_lt_iff₀ hb).mp hdiv_lt
        have hlt1' : C < b * ((n : ℝ) + 1) := by rwa [mul_comm] at hlt1
        have hlt2 : C / ((n : ℝ) + 1) < b := (div_lt_iff₀ hpos).mpr hlt1'
        have heq_div : (1 / ((n : ℝ) + 1)) * C = C / ((n : ℝ) + 1) := by ring
        exact (hm.trans_eq heq_div).trans_lt hlt2
    have hdiff_ℱ_zero :
        Tendsto (fun n : ℕ => I (stepMeas (lamSeq n)) f - I (lamSeq n) f) (ℱ : Filter ℕ) (𝓝 0) :=
      hdiff_tendsto_zero.mono_left hℱ_le
    have hstep_tendsto :
        Tendsto (fun n : ℕ => I (stepMeas (lamSeq n)) f) (ℱ : Filter ℕ)
          (𝓝 (I (stepMeas (νlim : Measure _)) f)) := by
      have hcongr : (fun n : ℕ => I (stepMeas (lamSeq n)) f) =
          fun n : ℕ => ∑ h ∈ μ.support, μ.prob h * I (lamSeq n) (compAct h f) := by
        ext n
        exact hI_step (lamSeq n) (hlamSeq_prob n) f
      rw [hcongr, hI_step (νlim : Measure _) νlim.prop f]
      exact tendsto_finsetSum μ.support fun h _ =>
        (hI_tendsto (compAct h f)).const_mul (μ.prob h)
    have hdiff_ℱ_lim :
        Tendsto (fun n : ℕ => I (stepMeas (lamSeq n)) f - I (lamSeq n) f) (ℱ : Filter ℕ)
          (𝓝 (I (stepMeas (νlim : Measure _)) f - I (νlim : Measure _) f)) :=
      hstep_tendsto.sub (hI_tendsto f)
    have heq0 : I (stepMeas (νlim : Measure _)) f - I (νlim : Measure _) f = 0 :=
      tendsto_nhds_unique hdiff_ℱ_lim hdiff_ℱ_zero
    linarith
  refine ⟨(νlim : Measure (VisualBoundary X)), νlim.prop, hνlim_supp, fun B hB => ?_⟩
  rw [← hstep_apply (νlim : Measure (VisualBoundary X)) hB, hstep_eq]

end CatZeroRigidity
