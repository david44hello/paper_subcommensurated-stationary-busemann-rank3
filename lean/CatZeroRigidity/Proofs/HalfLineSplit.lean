-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CatZeroRigidity.Proofs.Boundary
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Tendsto
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Continuous
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Inseparable
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Exact half-line splitting, moving-basepoint asymptotic cone embedding, and dimension drop

Proves Step 3 of Theorem 1.2 from Lean's three standard axioms only:
- Exact L² product distance formula `d(r_x(s), r_y(t)) = √(d(x, y)² + (s - t)²)` when `b_{w,o}|_V ≡ 0`,
  using `projConvex`, `dist_projConvex_sq_add_sq_le`, and `dist_sq_of_flat_rectangle` from `Bridge.lean`.
- Induced L² isometric embedding `AsymptoticCone v s ω hs × [0, ∞) ↪ AsymptoticCone (v ·).1 s ω hs`.
- Moving-basepoint recentering equivalence `AsymptoticCone v s ω hs ≃ᵢ AsymptoticCone (fun _ => o) s ω hs`
  when `IsCocompactFullIso X`.
- Compact covering dimension drop `HasCompactCoveringDimLE X_ω D → 1 ≤ D ∧ HasCompactCoveringDimLE V_ω (D - 1)`
  from `HurewiczWallmanInput.{0}`.
-/

@[expose] public section

namespace CatZeroRigidity

open Set Filter Topology
open scoped Classical

private theorem isPointAt_rayFrom {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (x : X) (w : VisualBoundary X) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (hT : 0 < T) :
    IsPointAt x (rayFrom x w T) (s / T) (rayFrom x w s) := by
  have : Cslib.CompleteCAT0Space X := toCslibCAT0
  have h0 : 0 ≤ s / T := div_nonneg hs hT.le
  have h1 : s / T ≤ 1 := (div_le_one hT).mpr hsT
  have hgeod : rayFrom x w s = Cslib.CAT0.geod x (rayFrom x w T) (s / T) := by
    have h := geodesicRay_eq_geod (rayFromRay x w) hs hsT hT
    rw [rayFromRay_zero x w] at h
    simpa only [rayFrom_eq_rayFromRay x w] using h
  rw [isPointAt_iff_cslib, hgeod]
  exact Cslib.CAT0.isPointAt_geod x (rayFrom x w T) h0 h1

/-- If `V ⊆ X` is nonempty, closed, geodesically convex, `o ∈ V`, and `busemann o w x = 0` for
all `x ∈ V` (given the Busemann 1-Lipschitz and own-ray properties), then `Ψ(x, t) = rayFrom x w t`
is an exact L² isometric embedding `V × [0, ∞) ↪ X`. -/
theorem exact_halfLine_embedding {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    {V : Set X} {o : X} (ho : o ∈ V) (hV_closed : IsClosed V) (hV_conv : IsGeodConvex V)
    (w : VisualBoundary X)
    (hbus_zero : ∀ x ∈ V, busemann o w x = 0)
    (hbus_lip : ∀ x y : X, |busemann o w x - busemann o w y| ≤ dist x y)
    (hbus_ray : ∀ x ∈ V, ∀ t : ℝ, 0 ≤ t → busemann o w (rayFrom x w t) = -t) :
    ∀ x ∈ V, ∀ y ∈ V, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      dist (rayFrom x w s) (rayFrom y w t) = Real.sqrt (dist x y ^ 2 + (s - t) ^ 2) := by
  intro x hx y hy s t hs ht
  have hV_ne : V.Nonempty := ⟨o, ho⟩
  let T : ℝ := max (max s t) 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hT_nonneg : 0 ≤ T := hT_pos.le
  have hT_ne : T ≠ 0 := hT_pos.ne'
  have hsT : s ≤ T := (le_max_left s t).trans (le_max_left _ _)
  have htT : t ≤ T := (le_max_right s t).trans (le_max_left _ _)
  let u : X := rayFrom x w T
  let v : X := rayFrom y w T
  have hxu : dist x u = T := dist_base_rayFrom x w hT_nonneg
  have hyv : dist y v = T := dist_base_rayFrom y w hT_nonneg
  have hproj_u : x = projConvex hV_closed hV_ne hV_conv u := by
    refine eq_projConvex_of_dist_le hV_closed hV_ne hV_conv hx fun q hq => ?_
    have hbu : busemann o w u = -T := hbus_ray x hx T hT_nonneg
    have hbq : busemann o w q = 0 := hbus_zero q hq
    have hlip := hbus_lip u q
    rw [hbu, hbq, sub_zero, abs_neg, abs_of_nonneg hT_nonneg] at hlip
    rwa [dist_comm, hxu]
  have hproj_v : y = projConvex hV_closed hV_ne hV_conv v := by
    refine eq_projConvex_of_dist_le hV_closed hV_ne hV_conv hy fun q hq => ?_
    have hbv : busemann o w v = -T := hbus_ray y hy T hT_nonneg
    have hbq : busemann o w q = 0 := hbus_zero q hq
    have hlip := hbus_lip v q
    rw [hbv, hbq, sub_zero, abs_neg, abs_of_nonneg hT_nonneg] at hlip
    rwa [dist_comm, hyv]
  have huv : dist u v = dist x y := by
    refine le_antisymm (dist_rayFrom_rayFrom_le x y w hT_nonneg) ?_
    have h := dist_projConvex_projConvex_le hV_closed hV_ne hV_conv u v
    rwa [← hproj_u, ← hproj_v] at h
  have hdiag_uy : T ^ 2 + dist x y ^ 2 ≤ dist u y ^ 2 := by
    have h := dist_projConvex_sq_add_sq_le hV_closed hV_ne hV_conv u hy
    rw [← hproj_u] at h
    have hux : dist u x = T := (dist_comm u x).trans hxu
    linarith [congrArg (· ^ 2) hux]
  have hdiag_xv : T ^ 2 + dist x y ^ 2 ≤ dist x v ^ 2 := by
    have h := dist_projConvex_sq_add_sq_le hV_closed hV_ne hV_conv v hx
    rw [← hproj_v] at h
    have hvy : dist v y = T := (dist_comm v y).trans hyv
    have hyx : dist y x = dist x y := dist_comm y x
    have hvx : dist v x = dist x v := dist_comm v x
    linarith [congrArg (· ^ 2) hvy, congrArg (· ^ 2) hyx, congrArg (· ^ 2) hvx]
  have ha : IsPointAt x u (s / T) (rayFrom x w s) := isPointAt_rayFrom x w hs hsT hT_pos
  have hb : IsPointAt y v (t / T) (rayFrom y w t) := isPointAt_rayFrom y w ht htT hT_pos
  have hsq : dist (rayFrom x w s) (rayFrom y w t) ^ 2 = dist x y ^ 2 + (s - t) ^ 2 := by
    have hrect := dist_sq_of_flat_rectangle hxu hyv huv rfl hdiag_xv hdiag_uy
      (div_nonneg hs hT_nonneg) ((div_le_one hT_pos).mpr hsT)
      (div_nonneg ht hT_nonneg) ((div_le_one hT_pos).mpr htT) ha hb
    have h1 : (s / T - t / T) * T = s - t := by
      rw [sub_mul, div_mul_cancel₀ s hT_ne, div_mul_cancel₀ t hT_ne]
    calc dist (rayFrom x w s) (rayFrom y w t) ^ 2
        = dist x y ^ 2 + (s / T - t / T) ^ 2 * T ^ 2 := hrect
      _ = dist x y ^ 2 + ((s / T - t / T) * T) ^ 2 := by rw [mul_pow]
      _ = dist x y ^ 2 + (s - t) ^ 2 := by rw [h1]
  rw [← hsq, Real.sqrt_sq dist_nonneg]

private theorem tendsto_limUnder_of_eventually_le (ω : Ultrafilter ℕ) {f : ℕ → ℝ}
    (hf0 : ∀ n, 0 ≤ f n) (hfC : ∃ C : ℝ, ∀ᶠ n in (ω : Filter ℕ), f n ≤ C) :
    Tendsto f (ω : Filter ℕ) (𝓝 (Filter.limUnder (ω : Filter ℕ) f)) := by
  obtain ⟨C, hC⟩ := hfC
  let M : ℝ := max C 0
  have hM0 : 0 ≤ M := le_max_right C 0
  let g : ℕ → ℝ := fun n => min (f n) M
  have hg_bdd : ∀ n, |g n| ≤ M := fun n => by
    rw [abs_of_nonneg (le_min (hf0 n) hM0)]
    exact min_le_right (f n) M
  have hg_tend : Tendsto g (ω : Filter ℕ) (𝓝 (Cslib.Ultralimit.ulim ω g)) :=
    Cslib.Ultralimit.tendsto_ulim ω hg_bdd
  have hgf : g =ᶠ[(ω : Filter ℕ)] f :=
    hC.mono fun n hn => min_eq_left (hn.trans (le_max_left C 0))
  have hf_tend : Tendsto f (ω : Filter ℕ) (𝓝 (Cslib.Ultralimit.ulim ω g)) :=
    hg_tend.congr' hgf
  have heq : Cslib.Ultralimit.ulim ω f = Cslib.Ultralimit.ulim ω g :=
    Cslib.Ultralimit.ulim_eq ω hf_tend
  change Tendsto f (ω : Filter ℕ) (𝓝 (Cslib.Ultralimit.ulim ω f))
  rwa [heq]

private theorem tendsto_rescaledDist {X : Type*} [PseudoMetricSpace X]
    {v : ℕ → X} {s : ℕ → ℝ} {ω : Ultrafilter ℕ} {hs : ∀ n, 0 < s n}
    (x y : RescaledSeq v s ω hs) :
    Tendsto (fun n => dist (x.seq n) (y.seq n) / s n) (ω : Filter ℕ) (𝓝 (dist x y)) := by
  obtain ⟨Cx, hCx⟩ := x.bounded
  obtain ⟨Cy, hCy⟩ := y.bounded
  refine tendsto_limUnder_of_eventually_le ω (fun n => div_nonneg dist_nonneg (hs n).le)
    ⟨Cx + Cy, (hCx.and hCy).mono fun n ⟨hnx, hny⟩ => ?_⟩
  have htri : dist (x.seq n) (y.seq n) ≤ dist (v n) (x.seq n) + dist (v n) (y.seq n) :=
    dist_triangle_left (x.seq n) (y.seq n) (v n)
  calc dist (x.seq n) (y.seq n) / s n
      ≤ (dist (v n) (x.seq n) + dist (v n) (y.seq n)) / s n :=
        div_le_div_of_nonneg_right htri (hs n).le
    _ = dist (v n) (x.seq n) / s n + dist (v n) (y.seq n) / s n := add_div _ _ _
    _ ≤ Cx + Cy := add_le_add hnx hny

private theorem halfLine_rescaled_dist_eq {X : Type*} [MetricSpace X]
    {V : Set X} {Ψ : X → ℝ → X}
    (hΨ : ∀ x ∈ V, ∀ y ∈ V, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      dist (Ψ x s) (Ψ y t) = Real.sqrt (dist x y ^ 2 + (s - t) ^ 2))
    {p q : X} (hp : p ∈ V) (hq : q ∈ V) {c α β : ℝ} (hc : 0 < c) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    dist (Ψ p (c * α)) (Ψ q (c * β)) / c = Real.sqrt ((dist p q / c) ^ 2 + (α - β) ^ 2) := by
  have hc0 : 0 ≤ c := hc.le
  have hc_ne : c ≠ 0 := hc.ne'
  have hnum_nonneg : 0 ≤ dist p q ^ 2 + (c * α - c * β) ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hdiv : (dist p q ^ 2 + (c * α - c * β) ^ 2) / c ^ 2 = (dist p q / c) ^ 2 + (α - β) ^ 2 := by
    rw [add_div, div_pow, ← mul_sub, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hc_ne)]
  calc dist (Ψ p (c * α)) (Ψ q (c * β)) / c
      = Real.sqrt (dist p q ^ 2 + (c * α - c * β) ^ 2) / c := by
        rw [hΨ p hp q hq (c * α) (c * β) (mul_nonneg hc0 hα) (mul_nonneg hc0 hβ)]
    _ = Real.sqrt (dist p q ^ 2 + (c * α - c * β) ^ 2) / Real.sqrt (c ^ 2) :=
        congrArg (Real.sqrt (dist p q ^ 2 + (c * α - c * β) ^ 2) / ·) (Real.sqrt_sq hc0).symm
    _ = Real.sqrt ((dist p q ^ 2 + (c * α - c * β) ^ 2) / c ^ 2) :=
        (Real.sqrt_div hnum_nonneg (c ^ 2)).symm
    _ = Real.sqrt ((dist p q / c) ^ 2 + (α - β) ^ 2) := by rw [hdiv]

private noncomputable def halfLineRaw {X : Type*} [MetricSpace X]
    {V : Set X} (Ψ : X → ℝ → X)
    (hΨ0 : ∀ x ∈ V, Ψ x 0 = x)
    (hΨ : ∀ x ∈ V, ∀ y ∈ V, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      dist (Ψ x s) (Ψ y t) = Real.sqrt (dist x y ^ 2 + (s - t) ^ 2))
    {v : ℕ → V} {s : ℕ → ℝ} {ω : Ultrafilter ℕ} {hs : ∀ n, 0 < s n}
    (x : RescaledSeq v s ω hs) (a : Set.Ici (0 : ℝ)) :
    RescaledSeq (fun n => (v n).1) s ω hs where
  seq := fun n => Ψ (x.seq n).1 (s n * a.1)
  bounded := by
    obtain ⟨C, hC⟩ := x.bounded
    refine ⟨max C 0 + a.1, hC.mono fun n hn => ?_⟩
    have hv0 : (v n).1 = Ψ (v n).1 (s n * 0) := by
      rw [mul_zero, hΨ0 (v n).1 (v n).2]
    have hdist : dist (v n).1 (Ψ (x.seq n).1 (s n * a.1)) / s n =
        Real.sqrt ((dist (v n) (x.seq n) / s n) ^ 2 + (0 - a.1) ^ 2) := by
      calc dist (v n).1 (Ψ (x.seq n).1 (s n * a.1)) / s n
          = dist (Ψ (v n).1 (s n * 0)) (Ψ (x.seq n).1 (s n * a.1)) / s n :=
            congrArg (fun z => dist z (Ψ (x.seq n).1 (s n * a.1)) / s n) hv0
        _ = Real.sqrt ((dist (v n).1 (x.seq n).1 / s n) ^ 2 + (0 - a.1) ^ 2) :=
            halfLine_rescaled_dist_eq hΨ (v n).2 (x.seq n).2 (hs n) le_rfl a.2
        _ = Real.sqrt ((dist (v n) (x.seq n) / s n) ^ 2 + (0 - a.1) ^ 2) := rfl
    rw [hdist]
    have hd0 : 0 ≤ dist (v n) (x.seq n) / s n := div_nonneg dist_nonneg (hs n).le
    have hdM : dist (v n) (x.seq n) / s n ≤ max C 0 := hn.trans (le_max_left C 0)
    have hM0 : 0 ≤ max C 0 := le_max_right C 0
    have ha0 : 0 ≤ a.1 := a.2
    have hsq_le : (dist (v n) (x.seq n) / s n) ^ 2 + (0 - a.1) ^ 2 ≤ (max C 0 + a.1) ^ 2 := by
      nlinarith [hd0, hdM, hM0, ha0]
    calc Real.sqrt ((dist (v n) (x.seq n) / s n) ^ 2 + (0 - a.1) ^ 2)
        ≤ Real.sqrt ((max C 0 + a.1) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = max C 0 + a.1 := Real.sqrt_sq (add_nonneg hM0 ha0)

private theorem dist_halfLineRaw {X : Type*} [MetricSpace X]
    {V : Set X} (Ψ : X → ℝ → X)
    (hΨ0 : ∀ x ∈ V, Ψ x 0 = x)
    (hΨ : ∀ x ∈ V, ∀ y ∈ V, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      dist (Ψ x s) (Ψ y t) = Real.sqrt (dist x y ^ 2 + (s - t) ^ 2))
    {v : ℕ → V} {s : ℕ → ℝ} {ω : Ultrafilter ℕ} {hs : ∀ n, 0 < s n}
    (x y : RescaledSeq v s ω hs) (a b : Set.Ici (0 : ℝ)) :
    dist (halfLineRaw Ψ hΨ0 hΨ x a) (halfLineRaw Ψ hΨ0 hΨ y b) =
      Real.sqrt (dist x y ^ 2 + (a.1 - b.1) ^ 2) := by
  have hF : Continuous (fun d : ℝ => Real.sqrt (d ^ 2 + (a.1 - b.1) ^ 2)) :=
    ((continuous_pow 2).add continuous_const).sqrt
  have htend : Tendsto
      (fun n => Real.sqrt ((dist (x.seq n) (y.seq n) / s n) ^ 2 + (a.1 - b.1) ^ 2))
      (ω : Filter ℕ) (𝓝 (Real.sqrt (dist x y ^ 2 + (a.1 - b.1) ^ 2))) :=
    (hF.tendsto (dist x y)).comp (tendsto_rescaledDist x y)
  have hterm : ∀ n,
      dist ((halfLineRaw Ψ hΨ0 hΨ x a).seq n) ((halfLineRaw Ψ hΨ0 hΨ y b).seq n) / s n =
        Real.sqrt ((dist (x.seq n) (y.seq n) / s n) ^ 2 + (a.1 - b.1) ^ 2) := fun n =>
    halfLine_rescaled_dist_eq hΨ (x.seq n).2 (y.seq n).2 (hs n) a.2 b.2
  have htend' : Tendsto
      (fun n => dist ((halfLineRaw Ψ hΨ0 hΨ x a).seq n) ((halfLineRaw Ψ hΨ0 hΨ y b).seq n) / s n)
      (ω : Filter ℕ) (𝓝 (Real.sqrt (dist x y ^ 2 + (a.1 - b.1) ^ 2))) :=
    htend.congr fun n => (hterm n).symm
  exact Cslib.Ultralimit.ulim_eq ω htend'

/-- Given an exact L² half-line embedding `Ψ : V × [0, ∞) ↪ X`, every moving-basepoint asymptotic
cone `V_ω` admits an exact L² isometric embedding `V_ω × [0, ∞) ↪ X_ω`. -/
theorem asymptoticCone_halfLine_embedding {X : Type*} [MetricSpace X]
    {V : Set X} (Ψ : X → ℝ → X)
    (hΨ0 : ∀ x ∈ V, Ψ x 0 = x)
    (hΨ : ∀ x ∈ V, ∀ y ∈ V, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      dist (Ψ x s) (Ψ y t) = Real.sqrt (dist x y ^ 2 + (s - t) ^ 2))
    (v : ℕ → V) (s : ℕ → ℝ) (ω : Ultrafilter ℕ) (hs : ∀ n, 0 < s n) :
    ∃ Φ : AsymptoticCone v s ω hs → Set.Ici (0 : ℝ) →
        AsymptoticCone (fun n => (v n).1) s ω hs,
      ∀ p q : AsymptoticCone v s ω hs, ∀ a b : Set.Ici (0 : ℝ),
        dist (Φ p a) (Φ q b) = Real.sqrt (dist p q ^ 2 + (a.1 - b.1) ^ 2) := by
  have hwd : ∀ (a : Set.Ici (0 : ℝ)) (x y : RescaledSeq v s ω hs),
      Inseparable x y →
        (SeparationQuotient.mk (halfLineRaw Ψ hΨ0 hΨ x a) :
          AsymptoticCone (fun n => (v n).1) s ω hs) =
        SeparationQuotient.mk (halfLineRaw Ψ hΨ0 hΨ y a) := by
    intro a x y hxy
    rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff]
    rw [dist_halfLineRaw Ψ hΨ0 hΨ x y a a, Metric.inseparable_iff.mp hxy, sub_self]
    have h0 : (0 : ℝ) ^ 2 + 0 ^ 2 = 0 := by ring
    rw [h0, Real.sqrt_zero]
  refine ⟨fun p a => SeparationQuotient.lift
      (fun x => SeparationQuotient.mk (halfLineRaw Ψ hΨ0 hΨ x a)) (hwd a) p, ?_⟩
  intro p q a b
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk p
  obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q
  simp only [SeparationQuotient.lift_mk, SeparationQuotient.dist_mk]
  exact dist_halfLineRaw Ψ hΨ0 hΨ x y a b

private theorem hasCoveringDimLE_of_homeomorph {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) {D : ℕ}
    (hB : HasCoveringDimLE B D) : HasCoveringDimLE A D := by
  intro m U hU_open hU_cov
  obtain ⟨k, V', hV'_open, hV'_cov, hV'_ref, hV'_mult⟩ :=
    hB m (fun i => e.symm ⁻¹' U i)
      (fun i => (hU_open i).preimage e.symm.continuous)
      (fun y => hU_cov (e.symm y))
  refine ⟨k, fun j => e ⁻¹' V' j,
    fun j => (hV'_open j).preimage e.continuous,
    fun x => hV'_cov (e x),
    fun j => ?_,
    fun x => ?_⟩
  · obtain ⟨i, hi⟩ := hV'_ref j
    refine ⟨i, fun x hx => ?_⟩
    have hx' : e.symm (e x) ∈ U i := hi hx
    rwa [e.symm_apply_apply] at hx'
  · have hfilt : Finset.univ.filter (fun j : Fin k => x ∈ e ⁻¹' V' j) =
        Finset.univ.filter (fun j : Fin k => e x ∈ V' j) :=
      Finset.filter_congr fun _ _ => Iff.rfl
    rw [hfilt]
    exact hV'_mult (e x)

private theorem hasCompactCoveringDimLE_of_homeomorph {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) {D : ℕ}
    (hB : HasCompactCoveringDimLE B D) : HasCompactCoveringDimLE A D := by
  intro Q hQ
  have hQ' : IsCompact (e '' Q) := hQ.image e.continuous
  exact hasCoveringDimLE_of_homeomorph (e.isEmbedding.homeomorphImage Q) (hB (e '' Q) hQ')

private theorem hasCoveringDimLE_of_isEmpty (Q : Type*) [TopologicalSpace Q] [hEmpty : IsEmpty Q]
    (D : ℕ) : HasCoveringDimLE Q D := by
  intro _ _ _ _
  exact ⟨0, Fin.elim0, fun j => j.elim0, fun x => hEmpty.elim x,
    fun j => j.elim0, fun x => hEmpty.elim x⟩

private theorem hasCoveringDimLE_prod_unitInterval_of_halfLine_embed
    {W Z : Type} [MetricSpace W] [MetricSpace Z]
    (Φ : W → Set.Ici (0 : ℝ) → Z)
    (hΦ : ∀ p q : W, ∀ a b : Set.Ici (0 : ℝ),
      dist (Φ p a) (Φ q b) = Real.sqrt (dist p q ^ 2 + (a.1 - b.1) ^ 2))
    {D : ℕ} (hZ : HasCompactCoveringDimLE Z D)
    (Q : Set W) (hQ : IsCompact Q) :
    HasCoveringDimLE (Q × Set.Icc (0 : ℝ) 1) D := by
  have : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let f : Q × Set.Icc (0 : ℝ) 1 → Z := fun x => Φ x.1.1 ⟨x.2.1, x.2.2.1⟩
  have hf_lip : LipschitzWith ⟨2, zero_le_two⟩ f :=
    LipschitzWith.of_dist_le_mul fun x y => by
      have h1 : dist x.1.1 y.1.1 ≤ dist x y := by
        rw [Prod.dist_eq]
        exact le_max_left (dist x.1 y.1) (dist x.2 y.2)
      have h2 : |x.2.1 - y.2.1| ≤ dist x y := by
        rw [Prod.dist_eq, ← Real.dist_eq]
        exact le_max_right (dist x.1 y.1) (dist x.2 y.2)
      have h1_nn : 0 ≤ dist x.1.1 y.1.1 := dist_nonneg
      have h2_nn : 0 ≤ |x.2.1 - y.2.1| := abs_nonneg _
      have hd_nn : 0 ≤ dist x y := dist_nonneg
      have hsq : dist x.1.1 y.1.1 ^ 2 + (x.2.1 - y.2.1) ^ 2 ≤ (2 * dist x y) ^ 2 := by
        nlinarith [h1, h2, h1_nn, h2_nn, hd_nn, sq_abs (x.2.1 - y.2.1)]
      change dist (f x) (f y) ≤ 2 * dist x y
      calc dist (f x) (f y)
          = Real.sqrt (dist x.1.1 y.1.1 ^ 2 + (x.2.1 - y.2.1) ^ 2) :=
            hΦ x.1.1 y.1.1 ⟨x.2.1, x.2.2.1⟩ ⟨y.2.1, y.2.2.1⟩
        _ ≤ Real.sqrt ((2 * dist x y) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 2 * dist x y := Real.sqrt_sq (mul_nonneg zero_le_two hd_nn)
  have hf_cont : Continuous f := hf_lip.continuous
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h0 : dist (f x) (f y) = 0 := by rw [hxy, dist_self]
    have h0' : Real.sqrt (dist x.1.1 y.1.1 ^ 2 + (x.2.1 - y.2.1) ^ 2) = 0 := by
      calc Real.sqrt (dist x.1.1 y.1.1 ^ 2 + (x.2.1 - y.2.1) ^ 2)
          = dist (f x) (f y) := (hΦ x.1.1 y.1.1 ⟨x.2.1, x.2.2.1⟩ ⟨y.2.1, y.2.2.1⟩).symm
        _ = 0 := h0
    have hsum : dist x.1.1 y.1.1 ^ 2 + (x.2.1 - y.2.1) ^ 2 = 0 := by
      rw [← Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), h0']
      ring
    have hx1 : dist x.1.1 y.1.1 = 0 := by
      have hsq1 : dist x.1.1 y.1.1 ^ 2 = 0 := by
        nlinarith [hsum, sq_nonneg (dist x.1.1 y.1.1), sq_nonneg (x.2.1 - y.2.1)]
      exact sq_eq_zero_iff.mp hsq1
    have hx2 : x.2.1 - y.2.1 = 0 := by
      have hsq2 : (x.2.1 - y.2.1) ^ 2 = 0 := by
        nlinarith [hsum, sq_nonneg (dist x.1.1 y.1.1), sq_nonneg (x.2.1 - y.2.1)]
      exact sq_eq_zero_iff.mp hsq2
    exact Prod.ext (Subtype.ext (dist_eq_zero.mp hx1)) (Subtype.ext (sub_eq_zero.mp hx2))
  have hf_emb : Topology.IsEmbedding f := (hf_cont.isClosedEmbedding hf_inj).toIsEmbedding
  exact hasCoveringDimLE_of_homeomorph hf_emb.toHomeomorph
    (hZ (Set.range f) (isCompact_range hf_cont))

/-- Compact covering dimension is monotone under isometric (or homeomorphic) embeddings into a
metric space, and drops by at least 1 under an L² isometric embedding `W × [0, ∞) ↪ Z`. -/
theorem compactCoveringDim_drop_of_halfLine_embed
    {W Z : Type} [MetricSpace W] [MetricSpace Z]
    (Φ : W → Set.Ici (0 : ℝ) → Z)
    (hΦ : ∀ p q : W, ∀ a b : Set.Ici (0 : ℝ),
      dist (Φ p a) (Φ q b) = Real.sqrt (dist p q ^ 2 + (a.1 - b.1) ^ 2))
    (hHW : HurewiczWallmanInput.{0})
    (hW_ne : Nonempty W)
    {D : ℕ} (hZ : HasCompactCoveringDimLE Z D) :
    1 ≤ D ∧ HasCompactCoveringDimLE W (D - 1) := by
  have h1D : 1 ≤ D := by
    obtain ⟨w₀⟩ := hW_ne
    let Q₀ : Set W := {w₀}
    have : CompactSpace Q₀ := isCompact_iff_compactSpace.mp isCompact_singleton
    have : Nonempty Q₀ := ⟨⟨w₀, Set.mem_singleton w₀⟩⟩
    have hdim₀ : HasCoveringDimLE (Q₀ × Set.Icc (0 : ℝ) 1) D :=
      hasCoveringDimLE_prod_unitInterval_of_halfLine_embed Φ hΦ hZ Q₀ isCompact_singleton
    exact (hHW.coveringDim_drop_unitInterval Q₀ D hdim₀).1
  refine ⟨h1D, fun Q hQ => ?_⟩
  by_cases hQ_ne : Q.Nonempty
  · obtain ⟨q, hq⟩ := hQ_ne
    have : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
    have : Nonempty Q := ⟨⟨q, hq⟩⟩
    have hdim : HasCoveringDimLE (Q × Set.Icc (0 : ℝ) 1) D :=
      hasCoveringDimLE_prod_unitInterval_of_halfLine_embed Φ hΦ hZ Q hQ
    exact (hHW.coveringDim_drop_unitInterval Q D hdim).2
  · have : IsEmpty Q := ⟨fun x => hQ_ne ⟨x.1, x.2⟩⟩
    exact hasCoveringDimLE_of_isEmpty Q (D - 1)

/-- Every moving-basepoint asymptotic cone `AsymptoticCone v s ω hs` is nonempty (contains the
basepoint sequence `v` itself). -/
theorem nonempty_asymptoticCone {X : Type*} [PseudoMetricSpace X]
    (v : ℕ → X) (s : ℕ → ℝ) (ω : Ultrafilter ℕ) (hs : ∀ n, 0 < s n) :
    Nonempty (AsymptoticCone v s ω hs) := by
  exact ⟨SeparationQuotient.mk
    { seq := v
      bounded := ⟨0, Eventually.of_forall fun _ => by simp⟩ }⟩

private theorem exists_pos_le_of_tendsto_atTop {s : ℕ → ℝ}
    (hs : ∀ n, 0 < s n) (hs_top : Tendsto s atTop atTop) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c ≤ s n := by
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hs_top 1
  let S : Finset ℝ := insert 1 ((Finset.range N).image s)
  have hS_ne : S.Nonempty := Finset.insert_nonempty 1 _
  let c : ℝ := S.min' hS_ne
  have hc_pos : 0 < c := by
    have hc_mem : c ∈ S := Finset.min'_mem S hS_ne
    rcases Finset.mem_insert.mp hc_mem with hc1 | hmem
    · rw [hc1]
      exact zero_lt_one
    · obtain ⟨k, _, hsk⟩ := Finset.mem_image.mp hmem
      rw [← hsk]
      exact hs k
  refine ⟨c, hc_pos, fun n => ?_⟩
  by_cases hn : n < N
  · exact S.min'_le (s n) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem s (Finset.mem_range.mpr hn)))
  · exact (S.min'_le 1 (Finset.mem_insert_self 1 _)).trans (hN n (not_lt.mp hn))

/-- Moving-basepoint recentering: if `Is(X)` acts cocompactly on `X` and `s_n → ∞`, then any
moving-basepoint asymptotic cone `AsymptoticCone v s ω hs` is isometric to the fixed-basepoint
cone `AsymptoticCone (fun _ => o) s ω hs`, so compact covering dimension `≤ D` transfers. -/
theorem hasCompactCoveringDimLE_moving_of_fixed {X : Type*} [MetricSpace X]
    (o : X) (hCoc : IsCocompactFullIso X)
    (v : ℕ → X) (s : ℕ → ℝ) (ω : Ultrafilter ℕ) (hs : ∀ n, 0 < s n)
    (hs_top : Tendsto s atTop atTop) {D : ℕ}
    (hfixed : HasCompactCoveringDimLE (AsymptoticCone (fun _ => o) s ω hs) D) :
    HasCompactCoveringDimLE (AsymptoticCone v s ω hs) D := by
  obtain ⟨K, hK_comp, hK_cov⟩ := hCoc
  obtain ⟨R, hKR⟩ := hK_comp.isBounded.subset_closedBall o
  obtain ⟨c, hc_pos, hcs⟩ := exists_pos_le_of_tendsto_atTop hs hs_top
  let g : ℕ → (X ≃ᵢ X) := fun n => (hK_cov (v n)).choose
  have hgK : ∀ n, g n (v n) ∈ K := fun n => (hK_cov (v n)).choose_spec
  let R₀ : ℝ := max R 0
  have hR₀_nn : 0 ≤ R₀ := le_max_right R 0
  have hdist_gv : ∀ n, dist o (g n (v n)) ≤ R₀ := fun n => by
    have hmem : g n (v n) ∈ Metric.closedBall o R := hKR (hgK n)
    rw [Metric.mem_closedBall, dist_comm] at hmem
    exact hmem.trans (le_max_left R 0)
  let toRaw : RescaledSeq v s ω hs → RescaledSeq (fun _ => o) s ω hs := fun x =>
    { seq := fun n => g n (x.seq n)
      bounded := by
        obtain ⟨C, hC⟩ := x.bounded
        refine ⟨R₀ / c + C, hC.mono fun n hn => ?_⟩
        have htri : dist o (g n (x.seq n)) ≤ R₀ + dist (v n) (x.seq n) := by
          calc dist o (g n (x.seq n))
              ≤ dist o (g n (v n)) + dist (g n (v n)) (g n (x.seq n)) :=
                dist_triangle o (g n (v n)) (g n (x.seq n))
            _ = dist o (g n (v n)) + dist (v n) (x.seq n) := by
                rw [(g n).dist_eq]
            _ ≤ R₀ + dist (v n) (x.seq n) :=
                add_le_add (hdist_gv n) le_rfl
        calc dist o (g n (x.seq n)) / s n
            ≤ (R₀ + dist (v n) (x.seq n)) / s n :=
              div_le_div_of_nonneg_right htri (hs n).le
          _ = R₀ / s n + dist (v n) (x.seq n) / s n := add_div _ _ _
          _ ≤ R₀ / c + C :=
              add_le_add (div_le_div_of_nonneg_left hR₀_nn hc_pos (hcs n)) hn }
  let invRaw : RescaledSeq (fun _ => o) s ω hs → RescaledSeq v s ω hs := fun y =>
    { seq := fun n => (g n).symm (y.seq n)
      bounded := by
        obtain ⟨C, hC⟩ := y.bounded
        refine ⟨R₀ / c + C, hC.mono fun n hn => ?_⟩
        have htri : dist (v n) ((g n).symm (y.seq n)) ≤ R₀ + dist o (y.seq n) := by
          calc dist (v n) ((g n).symm (y.seq n))
              = dist (g n (v n)) (g n ((g n).symm (y.seq n))) :=
                ((g n).dist_eq _ _).symm
            _ = dist (g n (v n)) (y.seq n) := by
                rw [(g n).apply_symm_apply]
            _ ≤ dist (g n (v n)) o + dist o (y.seq n) :=
                dist_triangle (g n (v n)) o (y.seq n)
            _ = dist o (g n (v n)) + dist o (y.seq n) := by
                rw [dist_comm (g n (v n)) o]
            _ ≤ R₀ + dist o (y.seq n) :=
                add_le_add (hdist_gv n) le_rfl
        calc dist (v n) ((g n).symm (y.seq n)) / s n
            ≤ (R₀ + dist o (y.seq n)) / s n :=
              div_le_div_of_nonneg_right htri (hs n).le
          _ = R₀ / s n + dist o (y.seq n) / s n := add_div _ _ _
          _ ≤ R₀ / c + C :=
              add_le_add (div_le_div_of_nonneg_left hR₀_nn hc_pos (hcs n)) hn }
  have hto_dist : ∀ x₁ x₂ : RescaledSeq v s ω hs, dist (toRaw x₁) (toRaw x₂) = dist x₁ x₂ := by
    intro x₁ x₂
    change Filter.limUnder (ω : Filter ℕ)
        (fun n => dist (g n (x₁.seq n)) (g n (x₂.seq n)) / s n) =
      Filter.limUnder (ω : Filter ℕ) (fun n => dist (x₁.seq n) (x₂.seq n) / s n)
    simp only [IsometryEquiv.dist_eq]
  have hinv_dist : ∀ y₁ y₂ : RescaledSeq (fun _ => o) s ω hs,
      dist (invRaw y₁) (invRaw y₂) = dist y₁ y₂ := by
    intro y₁ y₂
    change Filter.limUnder (ω : Filter ℕ)
        (fun n => dist ((g n).symm (y₁.seq n)) ((g n).symm (y₂.seq n)) / s n) =
      Filter.limUnder (ω : Filter ℕ) (fun n => dist (y₁.seq n) (y₂.seq n) / s n)
    simp only [IsometryEquiv.dist_eq]
  have hto_wd : ∀ x₁ x₂ : RescaledSeq v s ω hs, Inseparable x₁ x₂ →
      (SeparationQuotient.mk (toRaw x₁) : AsymptoticCone (fun _ => o) s ω hs) =
      SeparationQuotient.mk (toRaw x₂) := by
    intro x₁ x₂ h
    rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff, hto_dist]
    exact Metric.inseparable_iff.mp h
  have hinv_wd : ∀ y₁ y₂ : RescaledSeq (fun _ => o) s ω hs, Inseparable y₁ y₂ →
      (SeparationQuotient.mk (invRaw y₁) : AsymptoticCone v s ω hs) =
      SeparationQuotient.mk (invRaw y₂) := by
    intro y₁ y₂ h
    rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff, hinv_dist]
    exact Metric.inseparable_iff.mp h
  let eIso : AsymptoticCone v s ω hs ≃ᵢ AsymptoticCone (fun _ => o) s ω hs :=
    { toFun := SeparationQuotient.lift (fun x => SeparationQuotient.mk (toRaw x)) hto_wd
      invFun := SeparationQuotient.lift (fun y => SeparationQuotient.mk (invRaw y)) hinv_wd
      left_inv := fun p => by
        obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk p
        simp only [SeparationQuotient.lift_mk]
        rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff]
        change Filter.limUnder (ω : Filter ℕ)
            (fun n => dist ((g n).symm (g n (x.seq n))) (x.seq n) / s n) = 0
        simp only [IsometryEquiv.symm_apply_apply]
        exact rescaledDist_self x
      right_inv := fun q => by
        obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q
        simp only [SeparationQuotient.lift_mk]
        rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff]
        change Filter.limUnder (ω : Filter ℕ)
            (fun n => dist (g n ((g n).symm (y.seq n))) (y.seq n) / s n) = 0
        simp only [IsometryEquiv.apply_symm_apply]
        exact rescaledDist_self y
      isometry_toFun := Isometry.of_dist_eq fun p₁ p₂ => by
        obtain ⟨x₁, rfl⟩ := SeparationQuotient.surjective_mk p₁
        obtain ⟨x₂, rfl⟩ := SeparationQuotient.surjective_mk p₂
        simp only [SeparationQuotient.lift_mk, SeparationQuotient.dist_mk]
        exact hto_dist x₁ x₂ }
  exact hasCompactCoveringDimLE_of_homeomorph eIso.toHomeomorph hfixed

end CatZeroRigidity
