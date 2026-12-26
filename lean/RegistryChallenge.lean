-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.GroupTheory.Commensurable
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Challenge Statements — CatZeroRigidity (version 1)

Standalone Mathlib-only Lean 4 statements of the three numbered main theorems of
*Normal and commensurated subgroups of CAT(0) groups, stationary Busemann rigidity,
and flat rank three* (version 1): Theorems 1.1(1)–(2), 1.2(1)–(2) (with cocompact
flat-rank specializations), and 1.3(1). (Theorem 1.3(2)–(3), Propositions 4.1–4.3 & 4.5,
and Corollary 2.5 are proved in the library and excluded from this compared challenge file.)
-/

@[expose] public section

namespace CatZeroRigidity

open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators Classical

-- Core definitions
def IsPointAt {X : Type*} [PseudoMetricSpace X] (x v : X) (t : ℝ) (b : X) : Prop := ∀ z : X, dist z b ^ 2 ≤
    (1 - t) * dist z x ^ 2 + t * dist z v ^ 2 - t * (1 - t) * dist x v ^ 2
class CompleteCAT0Space (X : Type*) [MetricSpace X] : Prop extends CompleteSpace X where
  exists_mid : ∀ x v : X, ∃ m : X, IsPointAt x v (1 / 2) m
def IsGeodConvex {X : Type*} [PseudoMetricSpace X] (C : Set X) : Prop := ∀ x ∈ C, ∀ y ∈ C, ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → ∀ b : X, IsPointAt x y t b → b ∈ C
structure GeodesicRay (X : Type*) [PseudoMetricSpace X] where
  toFun : ℝ → X
  isometric : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (toFun s) (toFun t) = |s - t|
structure GeodesicLine (X : Type*) [PseudoMetricSpace X] where
  toFun : ℝ → X
  isometric : ∀ s t : ℝ, dist (toFun s) (toFun t) = |s - t|
def IsAsymptotic {X : Type*} [PseudoMetricSpace X] (r₁ r₂ : GeodesicRay X) : Prop := ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → dist (r₁.toFun t) (r₂.toFun t) ≤ C
def asymptoticSetoid (X : Type*) [PseudoMetricSpace X] : Setoid (GeodesicRay X) where
  r := IsAsymptotic
  iseqv :=
    { refl := fun r => ⟨0, fun t _ => le_of_eq (dist_self (r.toFun t))⟩
      symm := fun ⟨C, hC⟩ => ⟨C, fun t ht => (dist_comm _ _).le.trans (hC t ht)⟩
      trans := fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ => ⟨C₁ + C₂, fun t ht => (dist_triangle _ _ _).trans (add_le_add (h₁ t ht) (h₂ t ht))⟩ }
def VisualBoundary (X : Type*) [PseudoMetricSpace X] : Type _ :=
  Quotient (asymptoticSetoid X)
def GeodesicRay.mapIso {X : Type*} [PseudoMetricSpace X] (g : X ≃ᵢ X) (r : GeodesicRay X) : GeodesicRay X where
  toFun := fun t => g (r.toFun t)
  isometric := fun s t hs ht => (g.isometry.dist_eq (r.toFun s) (r.toFun t)).trans (r.isometric s t hs ht)
def isoActBoundary {X : Type*} [PseudoMetricSpace X] (g : X ≃ᵢ X) : VisualBoundary X → VisualBoundary X :=
  Quotient.map (GeodesicRay.mapIso g) (fun _ _ ⟨C, hC⟩ => ⟨C, fun t ht => (g.isometry.dist_eq _ _).le.trans (hC t ht)⟩)
noncomputable def rayFrom {X : Type*} [MetricSpace X] (o : X) (ξ : VisualBoundary X) : ℝ → X :=
  if h : ∃ r : GeodesicRay X, r.toFun 0 = o ∧ Quotient.mk (asymptoticSetoid X) r = ξ then h.choose.toFun
  else fun _ => o
noncomputable def segPoint {X : Type*} [MetricSpace X] (o x : X) (r : ℝ) : X :=
  if dist o x = 0 then o
  else if h : ∃ b : X, IsPointAt o x (min 1 (max 0 (r / dist o x))) b
  then h.choose
  else o
noncomputable def radialPoint {X : Type*} [MetricSpace X] (o : X) : X ⊕ VisualBoundary X → ℝ → X
  | Sum.inl x, r => segPoint o x r
  | Sum.inr ξ, r => rayFrom o ξ r
abbrev VisualCompactification (X : Type*) [PseudoMetricSpace X] : Type _ := X ⊕ VisualBoundary X
@[instance_reducible] noncomputable def visualCompactTopology {X : Type*} [MetricSpace X] (o : X) : TopologicalSpace (VisualCompactification X) :=
  TopologicalSpace.induced (fun z (n : ℕ) => radialPoint o z (n : ℝ)) Pi.topologicalSpace
@[instance_reducible] noncomputable def visualBoundaryTopology {X : Type*} [MetricSpace X] (o : X) : TopologicalSpace (VisualBoundary X) :=
  TopologicalSpace.induced (fun ξ (n : ℕ) => rayFrom o ξ (n : ℝ)) Pi.topologicalSpace
def idealBoundary {X : Type*} [PseudoMetricSpace X] (C : Set X) : Set (VisualBoundary X) :=
  { ξ : VisualBoundary X | ∃ r : GeodesicRay X, (∀ t : ℝ, 0 ≤ t → r.toFun t ∈ C) ∧ Quotient.mk (asymptoticSetoid X) r = ξ }
def visualLimitSet {X H : Type*} [MetricSpace X] [Group H] (ρ : H →* (X ≃ᵢ X)) (o : X) : Set (VisualBoundary X) :=
  letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
  { ξ : VisualBoundary X | Sum.inr ξ ∈ closure (Set.range (fun h : H => (Sum.inl (ρ h o) : VisualCompactification X))) }
noncomputable def compAngle {X : Type*} [PseudoMetricSpace X] (o x y : X) : ℝ :=
  if dist o x = 0 ∨ dist o y = 0 then 0
  else Real.arccos ((dist o x ^ 2 + dist o y ^ 2 - dist x y ^ 2) / (2 * dist o x * dist o y))
noncomputable def angDist {X : Type*} [MetricSpace X] (o : X) (ξ η : VisualBoundary X) : ℝ :=
  ⨆ (t : Set.Ioi (0 : ℝ)), compAngle o (rayFrom o ξ t.1) (rayFrom o η t.1)
noncomputable def angCurveLength {X : Type*} [MetricSpace X] (o : X) (γ : Set.Icc (0 : ℝ) 1 → VisualBoundary X) : ℝ≥0∞ :=
  ⨆ (n : ℕ), ⨆ (p : Fin (n + 1) → Set.Icc (0 : ℝ) 1),
    if Monotone p then ∑ i : Fin n, ENNReal.ofReal (angDist o (γ (p i.castSucc)) (γ (p i.succ)))
    else 0
noncomputable def titsDist {X : Type*} [MetricSpace X] (o : X) (ξ η : VisualBoundary X) : ℝ≥0∞ := sInf { L : ℝ≥0∞ | ∃ γ : Set.Icc (0 : ℝ) 1 → VisualBoundary X,
      γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ξ ∧ γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = η ∧ (∀ t : Set.Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ s : Set.Icc (0 : ℝ) 1, |s.1 - t.1| < δ → angDist o (γ s) (γ t) < ε) ∧ angCurveLength o γ ≤ L }
def PairwiseAntipodal {X : Type*} [MetricSpace X] (o : X) (K : Set (VisualBoundary X)) : Prop := ∀ u ∈ K, ∀ v ∈ K, u ≠ v → angDist o u v = Real.pi
noncomputable def busemann {X : Type*} [MetricSpace X] (o : X) (ξ : VisualBoundary X) (x : X) : ℝ := Filter.limUnder Filter.atTop (fun t : ℝ => dist x (rayFrom o ξ t) - t)
@[instance_reducible] noncomputable def titsTopology {X : Type*} [MetricSpace X] (o : X) : TopologicalSpace (VisualBoundary X) := TopologicalSpace.generateFrom
    { U : Set (VisualBoundary X) | ∃ (ξ : VisualBoundary X) (r : ℝ), 0 < r ∧ U = { η | titsDist o ξ η < ENNReal.ofReal r } }
def IsTitsComplete {X : Type*} [MetricSpace X] (o : X) (Z : Set (VisualBoundary X)) : Prop := ∀ u : ℕ → VisualBoundary X, (∀ n, u n ∈ Z) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, titsDist o (u m) (u n) < ENNReal.ofReal ε) → ∃ z ∈ Z, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, titsDist o (u n) z < ENNReal.ofReal ε
def IsPiConvex {X : Type*} [MetricSpace X] (o : X) (Z : Set (VisualBoundary X)) : Prop := ∀ ξ ∈ Z, ∀ η ∈ Z, titsDist o ξ η < ENNReal.ofReal Real.pi →
    ∃ γ : ℝ → VisualBoundary X, γ 0 = ξ ∧ γ (titsDist o ξ η).toReal = η ∧ (∀ t : ℝ, t ∈ Set.Icc 0 (titsDist o ξ η).toReal → γ t ∈ Z) ∧
      (∀ s ∈ Set.Icc 0 (titsDist o ξ η).toReal, ∀ t ∈ Set.Icc 0 (titsDist o ξ η).toReal, titsDist o (γ s) (γ t) = ENNReal.ofReal |s - t|)
def HasCoveringDimLE (Q : Type*) [TopologicalSpace Q] (D : ℕ) : Prop :=
  ∀ (m : ℕ) (U : Fin m → Set Q), (∀ i, IsOpen (U i)) → (∀ x : Q, ∃ i, x ∈ U i) → ∃ (k : ℕ) (V : Fin k → Set Q), (∀ j, IsOpen (V j)) ∧ (∀ x : Q, ∃ j, x ∈ V j) ∧
      (∀ j, ∃ i, V j ⊆ U i) ∧ (∀ x : Q, (Finset.univ.filter (fun j : Fin k => x ∈ V j)).card ≤ D + 1)
def HasCompactCoveringDimLE (Y : Type*) [TopologicalSpace Y] (D : ℕ) : Prop := ∀ Q : Set Y, IsCompact Q → HasCoveringDimLE Q D
def HasFiniteGeomTitsDim {X : Type*} [MetricSpace X] (o : X) (V : Set X) : Prop :=
  letI : TopologicalSpace (VisualBoundary X) := titsTopology o
  ∃ D : ℕ, ∀ Q : Set (VisualBoundary X), Q ⊆ idealBoundary V → IsCompact Q → HasCoveringDimLE Q D
def IsNonPrincipal (ω : Ultrafilter ℕ) : Prop := ∀ n : ℕ, (ω : Filter ℕ) ≠ pure n
structure RescaledSeq {X : Type*} [PseudoMetricSpace X] (v : ℕ → X) (s : ℕ → ℝ) (ω : Ultrafilter ℕ) (hs : ∀ n, 0 < s n) where
  seq : ℕ → X
  bounded : ∃ C : ℝ, ∀ᶠ (n : ℕ) in (ω : Filter ℕ), dist (v n) (seq n) / s n ≤ C
noncomputable def rescaledDist {X : Type*} [PseudoMetricSpace X] {v : ℕ → X} {s : ℕ → ℝ}
    {ω : Ultrafilter ℕ} {hs : ∀ n, 0 < s n} (x y : RescaledSeq v s ω hs) : ℝ :=
  Filter.limUnder (ω : Filter ℕ) (fun n => dist (x.seq n) (y.seq n) / s n)
noncomputable instance rescaledSeqPseudoMetricSpace {X : Type*} [PseudoMetricSpace X]
    (v : ℕ → X) (s : ℕ → ℝ) (ω : Ultrafilter ℕ) (hs : ∀ n, 0 < s n) :
    PseudoMetricSpace (RescaledSeq v s ω hs) where
  dist := rescaledDist
  dist_self x := by
    unfold rescaledDist
    have h0 : (fun n => dist (x.seq n) (x.seq n) / s n) = fun _ => (0 : ℝ) := by funext n; rw [dist_self, zero_div]
    rw [h0]; exact tendsto_const_nhds.limUnder_eq
  dist_comm x y := by
    unfold rescaledDist
    have hc : (fun n => dist (x.seq n) (y.seq n) / s n) = fun n => dist (y.seq n) (x.seq n) / s n := by funext n; rw [dist_comm]
    rw [hc]
  dist_triangle x y z := by
    have hT : ∀ a b : RescaledSeq v s ω hs, Tendsto (fun n => dist (a.seq n) (b.seq n) / s n) (ω : Filter ℕ) (𝓝 (rescaledDist a b)) := fun a b => by
      rcases a.bounded with ⟨Ca, hCa⟩; rcases b.bounded with ⟨Cb, hCb⟩
      have hM : ∀ᶠ (n : ℕ) in (ω : Filter ℕ), dist (a.seq n) (b.seq n) / s n ∈ Set.Icc (-(Ca + Cb)) (Ca + Cb) :=
        (hCa.and hCb).mono fun n hab => by
          have hnn : 0 ≤ dist (a.seq n) (b.seq n) / s n := div_nonneg dist_nonneg (hs n).le
          have htri : dist (a.seq n) (b.seq n) ≤ dist (v n) (a.seq n) + dist (v n) (b.seq n) := by rw [dist_comm (v n)]; exact dist_triangle _ _ _
          have hub : dist (a.seq n) (b.seq n) / s n ≤ Ca + Cb := calc
            dist (a.seq n) (b.seq n) / s n ≤ (dist (v n) (a.seq n) + dist (v n) (b.seq n)) / s n := div_le_div_of_nonneg_right htri (hs n).le
            _ = dist (v n) (a.seq n) / s n + dist (v n) (b.seq n) / s n := add_div _ _ _
            _ ≤ Ca + Cb := add_le_add hab.1 hab.2
          exact ⟨by linarith, hub⟩
      rcases isCompact_Icc.ultrafilter_le_nhds (ω.map _) (le_principal_iff.mpr hM) with ⟨L, _, hL⟩
      have hL' : Tendsto (fun n => dist (a.seq n) (b.seq n) / s n) (ω : Filter ℕ) (𝓝 L) := hL
      unfold rescaledDist; rwa [hL'.limUnder_eq]
    exact le_of_tendsto_of_tendsto (hT x z) ((hT x y).add (hT y z)) (Eventually.of_forall fun n => by
      calc dist (x.seq n) (z.seq n) / s n ≤ (dist (x.seq n) (y.seq n) + dist (y.seq n) (z.seq n)) / s n := div_le_div_of_nonneg_right (dist_triangle _ _ _) (hs n).le
        _ = dist (x.seq n) (y.seq n) / s n + dist (y.seq n) (z.seq n) / s n := add_div _ _ _)

abbrev AsymptoticCone {X : Type*} [PseudoMetricSpace X] (v : ℕ → X) (s : ℕ → ℝ) (ω : Ultrafilter ℕ) (hs : ∀ n, 0 < s n) : Type _ :=
  SeparationQuotient (RescaledSeq v s ω hs)
def IsCommensurated {G : Type*} [Group G] (A B : Subgroup G) : Prop := A ≤ B ∧ ∀ b ∈ B, (A ⊓ A.map (MulAut.conj b).toMonoidHom).IsFiniteRelIndex A
def IsCommensuratedChain {G : Type*} [Group G] (H L : Subgroup G) : Prop :=
  ∃ (r : ℕ) (C : Fin (r + 1) → Subgroup G), C 0 = H ∧ C (Fin.last r) = L ∧ ∀ i : Fin r, IsCommensurated (C i.castSucc) (C i.succ)
def IsVirtuallyAbelian (G : Type*) [Group G] : Prop := ∃ A : Subgroup G, A.FiniteIndex ∧ ∀ x y : A, x * y = y * x
def ContainsF2 (G : Type*) [Group G] : Prop := ∃ f : FreeGroup (Fin 2) →* G, Function.Injective f
def IsProperlyDiscontinuousAction {X Γ : Type*} [MetricSpace X] [Group Γ] (ρ : Γ →* (X ≃ᵢ X)) : Prop :=
  ∀ K : Set X, IsCompact K → { g : Γ | ((fun x => ρ g x) '' K ∩ K).Nonempty }.Finite
def IsCocompactOn {X Γ : Type*} [MetricSpace X] [Group Γ] (ρ : Γ →* (X ≃ᵢ X)) (Y : Set X) : Prop := ∃ K : Set X, K ⊆ Y ∧ IsCompact K ∧ ∀ y ∈ Y, ∃ g : Γ, ρ g y ∈ K
def IsGeometricAction {X Γ : Type*} [MetricSpace X] [Group Γ] (ρ : Γ →* (X ≃ᵢ X)) : Prop := IsProperlyDiscontinuousAction ρ ∧ IsCocompactOn ρ Set.univ
def IsConvexCocompact {X Γ : Type*} [MetricSpace X] [Group Γ] (ρ : Γ →* (X ≃ᵢ X)) (L : Subgroup Γ) : Prop := ∃ Y : Set X, Y.Nonempty ∧ IsClosed Y ∧ IsGeodConvex Y ∧
    (∀ g ∈ L, ∀ y ∈ Y, ρ g y ∈ Y) ∧ IsCocompactOn (ρ.comp L.subtype) Y
def BoundsFlatHalfPlane {X : Type*} [MetricSpace X] (c : GeodesicLine X) : Prop := ∃ f : ℝ → ℝ → X, (∀ t : ℝ, f t 0 = c.toFun t) ∧ (∀ s₁ s₂ t₁ t₂ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ →
      dist (f s₁ t₁) (f s₂ t₂) = Real.sqrt ((s₁ - s₂) ^ 2 + (t₁ - t₂) ^ 2))
def IsRankOneIsometry {X : Type*} [MetricSpace X] (g : X ≃ᵢ X) : Prop :=
  ∃ (c : GeodesicLine X) (τ : ℝ), 0 < τ ∧ (∀ t : ℝ, g (c.toFun t) = c.toFun (t + τ)) ∧ ¬ BoundsFlatHalfPlane c
def IsAmenable (G : Type*) [Group G] : Prop := ∃ m : (G → ℝ) → ℝ, (∀ f : G → ℝ, (∀ g, 0 ≤ f g) → (∃ C, ∀ g, |f g| ≤ C) → 0 ≤ m f) ∧ m (fun _ => 1) = 1 ∧
    (∀ (a b : ℝ) (f₁ f₂ : G → ℝ), (∃ C₁, ∀ g, |f₁ g| ≤ C₁) → (∃ C₂, ∀ g, |f₂ g| ≤ C₂) → m (fun g => a * f₁ g + b * f₂ g) = a * m f₁ + b * m f₂) ∧
    (∀ (h : G) (f : G → ℝ), (∃ C, ∀ g, |f g| ≤ C) → m (fun g => f (h * g)) = m f)
def IsMinimalCarrier {X H : Type*} [MetricSpace X] [Group H] (ρ : H →* (X ≃ᵢ X)) (V : Set X) : Prop :=
  V.Nonempty ∧ IsClosed V ∧ IsGeodConvex V ∧ (∀ h : H, ∀ v ∈ V, ρ h v ∈ V) ∧ ∀ W : Set X, W ⊆ V → W.Nonempty → IsClosed W → IsGeodConvex W →
    (∀ h : H, ∀ w ∈ W, ρ h w ∈ W) → W = V
structure SymmetricFinSuppGenProb (H : Type*) [Group H] where
  prob : H → ℝ
  support : Finset H
  prob_nonneg : ∀ h, 0 ≤ prob h
  mem_support_iff : ∀ h, h ∈ support ↔ 0 < prob h
  sum_eq_one : ∑ h ∈ support, prob h = 1
  symm : ∀ h, prob h⁻¹ = prob h
  generates : Subgroup.closure (support : Set H) = ⊤
def IsStationaryProbOn {X H : Type*} [MetricSpace X] [Group H] (ρ : H →* (X ≃ᵢ X)) (o : X) (μ : SymmetricFinSuppGenProb H) (K : Set (VisualBoundary X))
    (lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o))) : Prop :=
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  IsProbabilityMeasure lam ∧ lam Kᶜ = 0 ∧ ∀ B : Set (VisualBoundary X), MeasurableSet B →
    ∑ h ∈ μ.support, ENNReal.ofReal (μ.prob h) * lam ((isoActBoundary (ρ h)) ⁻¹' B) = lam B
def topSupport {X : Type*} [MetricSpace X] (o : X) (lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o))) : Set (VisualBoundary X) :=
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  { w : VisualBoundary X | ∀ U : Set (VisualBoundary X), IsOpen U → w ∈ U → 0 < lam U }
def IsNonatomicMeasure {X : Type*} [MetricSpace X] (o : X) (lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o))) : Prop :=
  ∀ w : VisualBoundary X, lam {w} = 0
noncomputable def avgBusemannDrift {X H : Type*} [MetricSpace X] [Group H] (ρ : H →* (X ≃ᵢ X)) (o : X) (μ : SymmetricFinSuppGenProb H)
    (lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o))) : ℝ :=
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  ∑ h ∈ μ.support, μ.prob h * ∫ w : VisualBoundary X, busemann o w (ρ h o) ∂lam
structure BH99TitsCAT1Input {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] (o : X) : Prop where
  angDist_triangle : ∀ ξ η ζ : VisualBoundary X, angDist o ξ ζ ≤ angDist o ξ η + angDist o η ζ
  titsDist_eq_angDist_of_lt_pi : ∀ ξ η : VisualBoundary X, angDist o ξ η < Real.pi → titsDist o ξ η = ENNReal.ofReal (angDist o ξ η)
  unique_tits_geodesic : ∀ ξ η : VisualBoundary X, titsDist o ξ η < ENNReal.ofReal Real.pi → ∀ γ₁ γ₂ : ℝ → VisualBoundary X, γ₁ 0 = ξ → γ₁ (titsDist o ξ η).toReal = η →
        (∀ s ∈ Set.Icc 0 (titsDist o ξ η).toReal, ∀ t ∈ Set.Icc 0 (titsDist o ξ η).toReal, titsDist o (γ₁ s) (γ₁ t) = ENNReal.ofReal |s - t|) →
        γ₂ 0 = ξ → γ₂ (titsDist o ξ η).toReal = η → (∀ s ∈ Set.Icc 0 (titsDist o ξ η).toReal, ∀ t ∈ Set.Icc 0 (titsDist o ξ η).toReal,
          titsDist o (γ₂ s) (γ₂ t) = ENNReal.ofReal |s - t|) → ∀ t ∈ Set.Icc 0 (titsDist o ξ η).toReal, γ₁ t = γ₂ t
  piConvex_idealBoundary : ∀ C : Set X, IsClosed C → IsGeodConvex C → IsPiConvex o (idealBoundary C)
  piConvex_closedTitsBall_halfPi : ∀ η : VisualBoundary X, IsPiConvex o { α : VisualBoundary X | angDist o α η ≤ Real.pi / 2 }
  tits_complete : IsTitsComplete o Set.univ
  tits_tendsto_visual : ∀ (u : ℕ → VisualBoundary X) (z : VisualBoundary X), (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, titsDist o (u n) z < ENNReal.ofReal ε) →
      Tendsto u atTop (@nhds _ (visualBoundaryTopology o) z)
structure MCF26JungCenterInput {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] (o : X) (V : Set X) : Prop where
  existsUnique_circumcenter : IsClosed V → IsGeodConvex V → HasFiniteGeomTitsDim o V → ∀ Zstar : Set (VisualBoundary X),
      Zstar.Nonempty → Zstar ⊆ idealBoundary V → IsTitsComplete o Zstar → IsPiConvex o Zstar → (∀ α ∈ Zstar, ∀ β ∈ Zstar, titsDist o α β ≤ ENNReal.ofReal (Real.pi / 2)) →
      ∃! c : VisualBoundary X, c ∈ Zstar ∧ ∀ x ∈ Zstar, ∀ r : ℝ, (∀ z ∈ Zstar, angDist o x z ≤ r) → (∀ z ∈ Zstar, angDist o c z ≤ r)
structure HurewiczWallmanInput.{u} : Prop where
  coveringDim_drop_unitInterval : ∀ (Q : Type u) [MetricSpace Q] [CompactSpace Q] [Nonempty Q] (D : ℕ),
      HasCoveringDimLE (Q × Set.Icc (0 : ℝ) 1) D → 1 ≤ D ∧ HasCoveringDimLE Q (D - 1)
def IsCocompactFullIso (X : Type*) [MetricSpace X] : Prop := ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : X ≃ᵢ X, g x ∈ K
def HasFlatRankLE (X : Type*) [MetricSpace X] (D : ℕ) : Prop := ¬ ∃ f : EuclideanSpace ℝ (Fin (D + 1)) → X, Isometry f
structure KleinerFlatRankInput {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] (o : X) (D : ℕ) : Prop where
  fixedCone_compactCoveringDim_le : IsCocompactFullIso X → HasFlatRankLE X D → ∀ (s : ℕ → ℝ) (ω : Ultrafilter ℕ) (hs : ∀ n, 0 < s n),
      Tendsto s atTop atTop → IsNonPrincipal ω → HasCompactCoveringDimLE (AsymptoticCone (fun _ => o) s ω hs) D
  geomTitsDim_finite : IsCocompactFullIso X → HasFlatRankLE X D → ∀ V : Set X, IsClosed V → IsGeodConvex V → HasFiniteGeomTitsDim o V

-- Theorem 1.1 definitions
def titsComponent {X : Type*} [MetricSpace X] (o : X) (ξ₀ : VisualBoundary X) : Set (VisualBoundary X) :=
  { η : VisualBoundary X | titsDist o ξ₀ η < ⊤ }
def IsTitsComponent {X : Type*} [MetricSpace X] (o : X) (C : Set (VisualBoundary X)) : Prop := ∃ ξ₀ : VisualBoundary X, C = titsComponent o ξ₀
def HasTitsDiamGePi {X : Type*} [MetricSpace X] (o : X) (C : Set (VisualBoundary X)) : Prop := ENNReal.ofReal Real.pi ≤ ⨆ (u : C), ⨆ (v : C), titsDist o u.1 v.1
def IsTitsSeparable {X : Type*} [MetricSpace X] (o : X) (C : Set (VisualBoundary X)) : Prop := ∃ S : Set (VisualBoundary X), S ⊆ C ∧ S.Countable ∧
    ∀ u ∈ C, ∀ ε : ℝ, 0 < ε → ∃ s ∈ S, titsDist o u s < ENNReal.ofReal ε
def HasGeomTitsDimLE {X : Type*} [MetricSpace X] (o : X) (C : Set (VisualBoundary X)) (D : ℕ) : Prop :=
  letI : TopologicalSpace (VisualBoundary X) := titsTopology o
  ∀ Q : Set (VisualBoundary X), Q ⊆ C → IsCompact Q → HasCoveringDimLE Q D
noncomputable def sphereAngleDist {d : ℕ}
    (u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) : ℝ :=
  Real.arccos (@inner ℝ (EuclideanSpace ℝ (Fin (d + 1))) _ u.1 v.1)
def IsMetricSphericalBuilding {X : Type*} [MetricSpace X] (o : X) (C : Set (VisualBoundary X)) (d : ℕ) : Prop :=
  ∃ (W : Subgroup (EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))), Finite W ∧
    ∃ (A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → VisualBoundary X)), (∀ φ ∈ A, ∀ u, φ u ∈ C) ∧
      (∀ φ ∈ A, ∀ u v, titsDist o (φ u) (φ v) = ENNReal.ofReal (sphereAngleDist u v)) ∧ (∀ x ∈ C, ∀ y ∈ C, ∃ φ ∈ A, (∃ u, φ u = x) ∧ (∃ v, φ v = y)) ∧
      (∀ φ₁ ∈ A, ∀ φ₂ ∈ A, ∀ u₁ u₂, φ₁ u₁ = φ₂ u₂ → ∃ w ∈ W, ∀ v, φ₁ v = φ₂ ⟨w v.1, by simp⟩ ∨ φ₁ v ∉ Set.range φ₂)
def IsSphericalJoin {X : Type*} [MetricSpace X] (o : X) (C C₁ C₂ : Set (VisualBoundary X)) : Prop := (C₁ = ∅ ∧ C = C₂) ∨ (C₂ = ∅ ∧ C = C₁) ∨
  (C₁.Nonempty ∧ C₂.Nonempty ∧ C₁ ⊆ C ∧ C₂ ⊆ C ∧ (∀ u ∈ C₁, ∀ v ∈ C₂, angDist o u v = Real.pi / 2) ∧ ∃ J : C₁ → C₂ → Set.Icc (0 : ℝ) (Real.pi / 2) → VisualBoundary X,
      (∀ u v t, J u v t ∈ C) ∧ (∀ u v, J u v ⟨0, le_rfl, by positivity⟩ = u.1) ∧ (∀ u v, J u v ⟨Real.pi / 2, by positivity, le_rfl⟩ = v.1) ∧ (∀ x ∈ C, ∃ u v t, J u v t = x) ∧
      (∀ u u' v v' t s, titsDist o (J u v t) (J u' v' s) = ENNReal.ofReal (Real.arccos (Real.cos t.1 * Real.cos s.1 * Real.cos (angDist o u.1 u'.1) +
             Real.sin t.1 * Real.sin s.1 * Real.cos (angDist o v.1 v'.1)))))
def IsAdmissiblePiece {X : Type*} [MetricSpace X] (o : X) (P : Set (VisualBoundary X)) : Prop := IsTitsSeparable o P ∨ (∃ d : ℕ, IsMetricSphericalBuilding o P d) ∨
  (∃ C₁ C₂ : Set (VisualBoundary X), IsSphericalJoin o P C₁ C₂ ∧ IsTitsSeparable o C₁ ∧ ((C₁ = ∅ ∧ ∃ d : ℕ, IsMetricSphericalBuilding o C₂ d) ∨
     IsMetricSphericalBuilding o C₂ 0))
def IsAdmissibleTitsComponent {X : Type*} [MetricSpace X] (o : X) (C : Set (VisualBoundary X)) : Prop := IsTitsSeparable o C ∨ HasGeomTitsDimLE o C 1 ∨
  (∃ d : ℕ, IsMetricSphericalBuilding o C d) ∨ (∃ C₁ C₂ : Set (VisualBoundary X), ∃ d : ℕ,
    IsSphericalJoin o C C₁ C₂ ∧ IsTitsSeparable o C₁ ∧ IsMetricSphericalBuilding o C₂ d) ∨ (∃ (ℱ : Set (Set (VisualBoundary X))), ℱ.Countable ∧ C = ⋃ P ∈ ℱ, P ∧
    (∀ P ∈ ℱ, @IsClosed _ (visualBoundaryTopology o) P) ∧ (∀ g : X ≃ᵢ X, (∀ ξ, ξ ∈ C ↔ isoActBoundary g ξ ∈ C) → ∀ P ∈ ℱ, isoActBoundary g '' P ∈ ℱ) ∧
    (∀ P ∈ ℱ, ∀ Q ∈ ℱ, P ≠ Q → IsTitsSeparable o (P ∩ Q)) ∧ (∀ P ∈ ℱ, IsAdmissiblePiece o P))
def IsIrreducibleCAT0 (X : Type) [MetricSpace X] : Prop := ¬ ∃ (A B : Type) (_ : MetricSpace A) (_ : MetricSpace B), (∃ a₁ a₂ : A, a₁ ≠ a₂) ∧ (∃ b₁ b₂ : B, b₁ ≠ b₂) ∧
      ∃ e : X ≃ A × B, ∀ x y : X, dist x y = Real.sqrt (dist (e x).1 (e y).1 ^ 2 + dist (e x).2 (e y).2 ^ 2)
structure ProductSplittingData {X Γ : Type} [MetricSpace X] [Group Γ] (ρ : Γ →* (X ≃ᵢ X)) (L : Subgroup Γ) (Y : Set X) where
  Y' : Set X
  hY'_sub : Y' ⊆ Y
  hY'_min : IsMinimalCarrier (ρ.comp L.subtype) Y'
  m : ℕ
  k : ℕ
  factor : Fin k → Type
  factor_metric : ∀ i, MetricSpace (factor i)
  factor_cat0 : ∀ i, @CompleteCAT0Space (factor i) (factor_metric i)
  factor_proper : ∀ i, @ProperSpace (factor i) (factor_metric i).toPseudoMetricSpace
  factor_irred : ∀ i, @IsIrreducibleCAT0 (factor i) (factor_metric i)
  factor_unbounded : ∀ i, ¬ @Bornology.IsBounded (factor i) (factor_metric i).toPseudoMetricSpace.toBornology Set.univ
  factor_nonempty : ∀ i, Nonempty (factor i)
  splitEquiv : Y' ≃ EuclideanSpace ℝ (Fin m) × (∀ i : Fin k, factor i)
  split_isom : ∀ x y : Y', dist x.1 y.1 = Real.sqrt (dist (splitEquiv x).1 (splitEquiv y).1 ^ 2 + ∑ i : Fin k,
        (@dist (factor i) (factor_metric i).toDist ((splitEquiv x).2 i) ((splitEquiv y).2 i)) ^ 2)
  L₀ : Subgroup L
  L₀_finIdx : L₀.FiniteIndex
  projEuc : L₀ →* (EuclideanSpace ℝ (Fin m) ≃ᵢ EuclideanSpace ℝ (Fin m))
  projFac : ∀ i : Fin k, L₀ →* (@IsometryEquiv (factor i) (factor i) (factor_metric i).toPseudoEMetricSpace (factor_metric i).toPseudoEMetricSpace)
  proj_compat : ∀ (g : L₀) (y : Y'), splitEquiv ⟨ρ g.1.1 y.1, hY'_min.2.2.2.1 g.1 y.1 y.2⟩ = (projEuc g (splitEquiv y).1, fun i => projFac i g ((splitEquiv y).2 i))
  proj_cocompact : ∀ i : Fin k, @IsCocompactOn (factor i) L₀ (factor_metric i) _ (projFac i) Set.univ
  proj_minimal : ∀ i : Fin k, @IsMinimalCarrier (factor i) L₀ (factor_metric i) _ (projFac i) Set.univ
  proj_nofix_finIdx : ∀ i : Fin k, ∀ (M : Subgroup L₀), M.FiniteIndex → ∀ ξ : @VisualBoundary (factor i) (factor_metric i).toPseudoMetricSpace,
        ∃ g ∈ M, @isoActBoundary (factor i) (factor_metric i).toPseudoMetricSpace (projFac i g) ξ ≠ ξ
def GeodesicLine.posRay {X : Type*} [PseudoMetricSpace X] (c : GeodesicLine X) : GeodesicRay X where
  toFun := c.toFun
  isometric := fun s t _ _ => c.isometric s t
def GeodesicLine.negRay {X : Type*} [PseudoMetricSpace X] (c : GeodesicLine X) : GeodesicRay X where
  toFun := fun t => c.toFun (-t)
  isometric := fun s t _ _ => by rw [c.isometric (-s) (-t)]; ring_nf; rw [← abs_neg]; congr 1; ring
def GeodesicLine.posEndpoint {X : Type*} [PseudoMetricSpace X] (c : GeodesicLine X) : VisualBoundary X :=
  Quotient.mk (asymptoticSetoid X) c.posRay
def GeodesicLine.negEndpoint {X : Type*} [PseudoMetricSpace X] (c : GeodesicLine X) : VisualBoundary X :=
  Quotient.mk (asymptoticSetoid X) c.negRay
def IsDualBoundaryPair {X K : Type*} [MetricSpace X] [Group K] (ρ : K →* (X ≃ᵢ X)) (o : X) (ξ η : VisualBoundary X) : Prop := ∃ k : ℕ → K,
    Tendsto (fun n => (Sum.inl (ρ (k n) o) : VisualCompactification X)) atTop (@nhds _ (visualCompactTopology o) (Sum.inr ξ)) ∧
    Tendsto (fun n => (Sum.inl (ρ (k n)⁻¹ o) : VisualCompactification X)) atTop (@nhds _ (visualCompactTopology o) (Sum.inr η)) ∧
    Tendsto (fun n => dist o (ρ (k n) o)) atTop atTop
noncomputable def walkExpectedDist {W K : Type*} [MetricSpace W] [Group K] (act : K →* (W ≃ᵢ W)) (μ : SymmetricFinSuppGenProb K) (o_W : W) (n : ℕ) : ℝ :=
  ∑ w : Fin n → μ.support, (∏ j : Fin n, μ.prob (w j).1) * dist o_W (act ((List.ofFn (fun j : Fin n => (w j).1)).prod) o_W)
def HasZeroWalkDrift {W K : Type*} [MetricSpace W] [Group K] (act : K →* (W ≃ᵢ W)) (μ : SymmetricFinSuppGenProb K) (o_W : W) : Prop :=
  Tendsto (fun n : ℕ => walkExpectedDist act μ o_W n / (n : ℝ)) atTop (𝓝 0)
structure Bal95VisibilityInput {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y] [ProperSpace Y] (o : Y) : Prop where
  north_south : ∀ (g : Y ≃ᵢ Y) (c : GeodesicLine Y) (τ : ℝ), 0 < τ → (∀ t, g (c.toFun t) = c.toFun (t + τ)) → ¬ BoundsFlatHalfPlane c →
      (∀ η : VisualBoundary Y, η ≠ c.posEndpoint → Tendsto (fun n : ℕ => isoActBoundary (g⁻¹ ^ n) η) atTop (@nhds _ (visualBoundaryTopology o) c.negEndpoint)) ∧
      (∀ η : VisualBoundary Y, η ≠ c.negEndpoint → Tendsto (fun n : ℕ => isoActBoundary (g ^ n) η) atTop (@nhds _ (visualBoundaryTopology o) c.posEndpoint)) ∧
      (∀ (m : ℤ), m ≠ 0 → ∀ z : VisualBoundary Y, isoActBoundary (g ^ m) z = z → z = c.posEndpoint ∨ z = c.negEndpoint)
  visibility_gt_pi : ∀ ξ η : VisualBoundary Y, ENNReal.ofReal Real.pi < titsDist o ξ η → ∃ c : GeodesicLine Y, c.posEndpoint = ξ ∧ c.negEndpoint = η
structure AB98CapraceInput {X Γ : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group Γ] (ρ : Γ →* (X ≃ᵢ X)) : Prop where
  virtuallyAbelian_of_amenable : Nonempty X → IsGeometricAction ρ → ∀ H : Subgroup Γ, IsAmenable H → IsVirtuallyAbelian H
structure TitsLinearInput : Prop where
  amenable_of_fg_no_F2_euc : ∀ (m : ℕ) (K : Type) [Group K] [Group.FG K] (ρ : K →* (EuclideanSpace ℝ (Fin m) ≃ᵢ EuclideanSpace ℝ (Fin m))),
      ¬ ContainsF2 K → IsAmenable (ρ.range)
structure WTA26CoreInput : Prop where
  closing_rankOne : ∀ (Y K : Type) [MetricSpace Y] [CompleteCAT0Space Y] [ProperSpace Y] [Group K] (ρ : K →* (Y ≃ᵢ Y)) (o : Y) (c : GeodesicLine Y),
      ¬ BoundsFlatHalfPlane c → IsDualBoundaryPair ρ o c.posEndpoint c.negEndpoint → ∃ k : K, IsRankOneIsometry (ρ k)
  freeSubgroup_of_rankOne_nofix : ∀ (Y K : Type) [MetricSpace Y] [CompleteCAT0Space Y] [ProperSpace Y] [Group K] (ρ : K →* (Y ≃ᵢ Y)), (∃ k : K, IsRankOneIsometry (ρ k)) →
      (∀ (M : Subgroup K), M.FiniteIndex → ∀ ξ : VisualBoundary Y, ∃ g ∈ M, isoActBoundary (ρ g) ξ ≠ ξ) → ContainsF2 K
  product_splitting : ∀ (X Γ : Type) [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group Γ] (ρ : Γ →* (X ≃ᵢ X)) (L : Subgroup Γ) (Y : Set X),
      IsGeometricAction ρ → Y.Nonempty → IsClosed Y → IsGeodConvex Y → (∀ g ∈ L, ∀ y ∈ Y, ρ g y ∈ Y) → IsCocompactOn (ρ.comp L.subtype) Y → ¬ Bornology.IsBounded Y →
      Nonempty (ProductSplittingData ρ L Y)
structure WTA26CLSRecognitionInput : Prop where
  admissible_of_no_rankOne : ∀ (Y G : Type) [MetricSpace Y] [CompleteCAT0Space Y] [ProperSpace Y] [Group G] (ρ : G →* (Y ≃ᵢ Y)) (o : Y),
      IsIrreducibleCAT0 Y → ¬ Bornology.IsBounded (Set.univ : Set Y) → IsCocompactOn ρ Set.univ → IsMinimalCarrier ρ Set.univ →
      (∀ ξ : VisualBoundary Y, ∃ g : G, isoActBoundary (ρ g) ξ ≠ ξ) → (∀ g : G, ¬ IsRankOneIsometry (ρ g)) →
      ∀ C : Set (VisualBoundary Y), IsTitsComponent o C → HasTitsDiamGePi o C → IsAdmissibleTitsComponent o C
structure ProductReductionState {m k : ℕ} (factor : Fin k → Type) (fm : ∀ i, MetricSpace (factor i))
    {Γ₀ : Type} [Group Γ₀] (projEuc : Γ₀ →* (EuclideanSpace ℝ (Fin m) ≃ᵢ EuclideanSpace ℝ (Fin m))) (projFac : ∀ i : Fin k, Γ₀ →* (@IsometryEquiv (factor i) (factor i)
      (fm i).toPseudoEMetricSpace (fm i).toPseudoEMetricSpace)) (I_B : Set (Fin k)) (K₁ : Subgroup Γ₀) (d_fac : Fin k → ℕ) : Type 1 where
  δ : Γ₀
  K' : Subgroup Γ₀
  hK'_sub : K' ≤ K₁.map (MulAut.conj δ).toMonoidHom
  hK'_fg : Group.FG K'
  hK'_nonamen : ¬ IsAmenable K'
  hK'_fixEuc : ∃ o'₀ : EuclideanSpace ℝ (Fin m), ∀ g ∈ K', projEuc g o'₀ = o'₀
  hK'_fixIR : ∀ r : Fin k, r ∉ I_B → ∃ x'_r : factor r, ∀ g ∈ K', projFac r g x'_r = x'_r
  flatDim : Fin k → ℕ
  P_set : ∀ i : Fin k, Set (factor i)
  W_type : Fin k → Type
  W_metric : ∀ i, MetricSpace (W_type i)
  W_cat0 : ∀ i, @CompleteCAT0Space (W_type i) (W_metric i)
  W_proper : ∀ i, @ProperSpace (W_type i) (W_metric i).toPseudoMetricSpace
  W_nonempty : ∀ i, Nonempty (W_type i)
  P_closed : ∀ i ∈ I_B, @IsClosed (factor i) (fm i).toUniformSpace.toTopologicalSpace (P_set i)
  P_conv : ∀ i ∈ I_B, @IsGeodConvex (factor i) (fm i).toPseudoMetricSpace (P_set i)
  P_inv : ∀ i ∈ I_B, ∀ g ∈ K', ∀ x ∈ P_set i, projFac i g x ∈ P_set i
  P_split : ∀ i ∈ I_B, (P_set i) ≃ EuclideanSpace ℝ (Fin (flatDim i)) × W_type i
  P_isom : ∀ (i : Fin k) (hi : i ∈ I_B) (x y : P_set i), @dist (factor i) (fm i).toDist x.1 y.1 = Real.sqrt (dist (P_split i hi x).1 (P_split i hi y).1 ^ 2 +
        (@dist (W_type i) (W_metric i).toDist (P_split i hi x).2 (P_split i hi y).2) ^ 2)
  W_act : ∀ (i : Fin k), i ∈ I_B → K' →* (@IsometryEquiv (W_type i) (W_type i) (W_metric i).toPseudoEMetricSpace (W_metric i).toPseudoEMetricSpace)
  P_act_triv_euc : ∀ (i : Fin k) (hi : i ∈ I_B) (g : K') (x : P_set i), P_split i hi ⟨projFac i g.1 x.1, P_inv i hi g.1 g.2 x.1 x.2⟩ =
      ((P_split i hi x).1, W_act i hi g (P_split i hi x).2)
  W_dichot : ∀ i ∈ I_B, Subsingleton (W_type i) ∨ ¬ @Bornology.IsBounded (W_type i) (W_metric i).toPseudoMetricSpace.toBornology Set.univ
  P_eq_univ_of_r0 : ∀ i ∈ I_B, flatDim i = 0 → (¬ @Bornology.IsBounded (W_type i) (W_metric i).toPseudoMetricSpace.toBornology Set.univ) → P_set i = Set.univ
  flatDim_le : ∀ i ∈ I_B, (¬ @Bornology.IsBounded (W_type i) (W_metric i).toPseudoMetricSpace.toBornology Set.univ) → flatDim i ≤ d_fac i
def ProductReductionState.isUnbdd {m k : ℕ} {factor : Fin k → Type}
    {fm : ∀ i, MetricSpace (factor i)} {Γ₀ : Type} [Group Γ₀]
    {projEuc : Γ₀ →* (EuclideanSpace ℝ (Fin m) ≃ᵢ EuclideanSpace ℝ (Fin m))}
    {projFac : ∀ i : Fin k, Γ₀ →* (@IsometryEquiv (factor i) (factor i) (fm i).toPseudoEMetricSpace (fm i).toPseudoEMetricSpace)}
    {I_B : Set (Fin k)} {K₁ : Subgroup Γ₀} {d_fac : Fin k → ℕ}
    (st : ProductReductionState factor fm projEuc projFac I_B K₁ d_fac) (i : Fin k) : Prop :=
  ¬ @Bornology.IsBounded (st.W_type i) (st.W_metric i).toPseudoMetricSpace.toBornology Set.univ
def ProductReductionState.hasBdryFix {m k : ℕ} {factor : Fin k → Type}
    {fm : ∀ i, MetricSpace (factor i)} {Γ₀ : Type} [Group Γ₀]
    {projEuc : Γ₀ →* (EuclideanSpace ℝ (Fin m) ≃ᵢ EuclideanSpace ℝ (Fin m))}
    {projFac : ∀ i : Fin k, Γ₀ →* (@IsometryEquiv (factor i) (factor i) (fm i).toPseudoEMetricSpace (fm i).toPseudoEMetricSpace)}
    {I_B : Set (Fin k)} {K₁ : Subgroup Γ₀} {d_fac : Fin k → ℕ}
    (st : ProductReductionState factor fm projEuc projFac I_B K₁ d_fac) (i : Fin k) (hi : i ∈ I_B) : Prop :=
  ∃ ξ : @VisualBoundary (st.W_type i) (st.W_metric i).toPseudoMetricSpace, ∀ g : st.K',
      @isoActBoundary (st.W_type i) (st.W_metric i).toPseudoMetricSpace (st.W_act i hi g) ξ = ξ
noncomputable def ProductReductionState.complexity {m k : ℕ} {factor : Fin k → Type}
    {fm : ∀ i, MetricSpace (factor i)} {Γ₀ : Type} [Group Γ₀]
    {projEuc : Γ₀ →* (EuclideanSpace ℝ (Fin m) ≃ᵢ EuclideanSpace ℝ (Fin m))}
    {projFac : ∀ i : Fin k, Γ₀ →* (@IsometryEquiv (factor i) (factor i) (fm i).toPseudoEMetricSpace (fm i).toPseudoEMetricSpace)}
    {I_B : Set (Fin k)} {K₁ : Subgroup Γ₀} {d_fac : Fin k → ℕ}
    (st : ProductReductionState factor fm projEuc projFac I_B K₁ d_fac) : ℕ := ∑ i : Fin k, if i ∈ I_B ∧ st.isUnbdd i then d_fac i + 1 - st.flatDim i else 0
structure GeometricProductSetup {m k : ℕ} (factor : Fin k → Type) (fm : ∀ i, MetricSpace (factor i)) (Γ₀ : Type) [Group Γ₀]
    (projEuc : Γ₀ →* (EuclideanSpace ℝ (Fin m) ≃ᵢ EuclideanSpace ℝ (Fin m))) (projFac : ∀ i : Fin k, Γ₀ →* (@IsometryEquiv (factor i) (factor i)
      (fm i).toPseudoEMetricSpace (fm i).toPseudoEMetricSpace)) : Type 1 where
  Y' : Type
  instMetric : MetricSpace Y'
  instCAT0 : @CompleteCAT0Space Y' instMetric
  instProper : @ProperSpace Y' instMetric.toPseudoMetricSpace
  ρ' : Γ₀ →* (@IsometryEquiv Y' Y' instMetric.toPseudoEMetricSpace instMetric.toPseudoEMetricSpace)
  hρ'_geom : @IsGeometricAction Y' Γ₀ instMetric _ ρ'
  splitEquiv : Y' ≃ EuclideanSpace ℝ (Fin m) × (∀ i : Fin k, factor i)
  split_isom : ∀ x y : Y', @dist Y' instMetric.toDist x y = Real.sqrt (dist (splitEquiv x).1 (splitEquiv y).1 ^ 2 + ∑ i : Fin k,
          (@dist (factor i) (fm i).toDist ((splitEquiv x).2 i) ((splitEquiv y).2 i)) ^ 2)
  proj_compat : ∀ (g : Γ₀) (y : Y'), splitEquiv (ρ' g y) = (projEuc g (splitEquiv y).1, fun i => projFac i g ((splitEquiv y).2 i))
structure MCF26ProductEngineInput : Prop where
  cocompact_finite_geomTitsDim : ∀ (Y G : Type) [MetricSpace Y] [CompleteCAT0Space Y] [ProperSpace Y] [Group G] (ρ : G →* (Y ≃ᵢ Y)) (o : Y),
      IsCocompactOn ρ Set.univ → ∃ d : ℕ, HasGeomTitsDimLE o Set.univ d
  case2_bdryFix_drop : ∀ {m k : ℕ} {factor : Fin k → Type}
      {fm : ∀ i, MetricSpace (factor i)}
      (_ : ∀ i, @CompleteCAT0Space (factor i) (fm i)) (_ : ∀ i, @ProperSpace (factor i) (fm i).toPseudoMetricSpace)
      {Γ₀ : Type} [Group Γ₀]
      {projEuc : Γ₀ →* (EuclideanSpace ℝ (Fin m) ≃ᵢ EuclideanSpace ℝ (Fin m))}
      {projFac : ∀ i : Fin k, Γ₀ →* (@IsometryEquiv (factor i) (factor i) (fm i).toPseudoEMetricSpace (fm i).toPseudoEMetricSpace)}
      (_ : GeometricProductSetup factor fm Γ₀ projEuc projFac)
      {I_B : Set (Fin k)} {o_fac : ∀ i : Fin k, factor i}
      {K₁ : Subgroup Γ₀} {d_fac : Fin k → ℕ}, (∀ i ∈ I_B, @HasGeomTitsDimLE (factor i) (fm i) (o_fac i) Set.univ (d_fac i)) →
      ∀ (st : ProductReductionState factor fm projEuc projFac I_B K₁ d_fac), ¬ ContainsF2 st.K' → (∃ (j : Fin k) (hj : j ∈ I_B), st.isUnbdd j ∧ st.hasBdryFix j hj) →
        ∃ st' : ProductReductionState factor fm projEuc projFac I_B K₁ d_fac, st'.complexity < st.complexity
  case3_zeroDrift_drop : ∀ {m k : ℕ} {factor : Fin k → Type}
      {fm : ∀ i, MetricSpace (factor i)}
      (_ : ∀ i, @CompleteCAT0Space (factor i) (fm i)) (_ : ∀ i, @ProperSpace (factor i) (fm i).toPseudoMetricSpace)
      {Γ₀ : Type} [Group Γ₀]
      {projEuc : Γ₀ →* (EuclideanSpace ℝ (Fin m) ≃ᵢ EuclideanSpace ℝ (Fin m))}
      {projFac : ∀ i : Fin k, Γ₀ →* (@IsometryEquiv (factor i) (factor i) (fm i).toPseudoEMetricSpace (fm i).toPseudoEMetricSpace)}
      (_ : GeometricProductSetup factor fm Γ₀ projEuc projFac)
      {I_B : Set (Fin k)} {o_fac : ∀ i : Fin k, factor i}
      {K₁ : Subgroup Γ₀} {d_fac : Fin k → ℕ}, (∀ i ∈ I_B, @HasGeomTitsDimLE (factor i) (fm i) (o_fac i) Set.univ (d_fac i)) →
      ∀ (st : ProductReductionState factor fm projEuc projFac I_B K₁ d_fac) (μ : SymmetricFinSuppGenProb st.K'), ¬ ContainsF2 st.K' →
        (∀ (i : Fin k) (hi : i ∈ I_B), st.isUnbdd i → ¬ st.hasBdryFix i hi) → (∃ (j : Fin k) (hj : j ∈ I_B), st.isUnbdd j ∧ ∃ o_W : st.W_type j,
            @HasZeroWalkDrift (st.W_type j) st.K' (st.W_metric j) _ (st.W_act j hj) μ o_W) → ∃ st' : ProductReductionState factor fm projEuc projFac I_B K₁ d_fac,
          st'.complexity < st.complexity
  terminal_five_class : ∀ {m k : ℕ} {factor : Fin k → Type}
      {fm : ∀ i, MetricSpace (factor i)}
      (_ : ∀ i, @CompleteCAT0Space (factor i) (fm i)) (_ : ∀ i, @ProperSpace (factor i) (fm i).toPseudoMetricSpace) (_ : ∀ i, @IsIrreducibleCAT0 (factor i) (fm i))
      {Γ₀ : Type} [Group Γ₀]
      {projEuc : Γ₀ →* (EuclideanSpace ℝ (Fin m) ≃ᵢ EuclideanSpace ℝ (Fin m))}
      {projFac : ∀ i : Fin k, Γ₀ →* (@IsometryEquiv (factor i) (factor i) (fm i).toPseudoEMetricSpace (fm i).toPseudoEMetricSpace)}
      (_ : GeometricProductSetup factor fm Γ₀ projEuc projFac)
      {I_B : Set (Fin k)} {o_fac : ∀ i : Fin k, factor i}
      {K₁ : Subgroup Γ₀} {d_fac : Fin k → ℕ}, (∀ i ∈ I_B, @HasGeomTitsDimLE (factor i) (fm i) (o_fac i) Set.univ (d_fac i)) →
      (∀ i ∈ I_B, ∀ C : Set (@VisualBoundary (factor i) (fm i).toPseudoMetricSpace), @IsTitsComponent (factor i) (fm i) (o_fac i) C →
        @HasTitsDiamGePi (factor i) (fm i) (o_fac i) C → @IsAdmissibleTitsComponent (factor i) (fm i) (o_fac i) C) →
      ∀ (st : ProductReductionState factor fm projEuc projFac I_B K₁ d_fac) (μ : SymmetricFinSuppGenProb st.K'), 0 < st.complexity →
        (∀ (i : Fin k) (hi : i ∈ I_B), st.isUnbdd i → ¬ st.hasBdryFix i hi ∧ ∀ o_W : st.W_type i,
            ¬ @HasZeroWalkDrift (st.W_type i) st.K' (st.W_metric i) _ (st.W_act i hi) μ o_W) → ContainsF2 st.K' ∨
          ∃ st' : ProductReductionState factor fm projEuc projFac I_B K₁ d_fac, st'.complexity < st.complexity

-- Theorem 1.3(1) external-input interfaces
structure STA26bNoFiniteOrbitRank3Input {X Γ : Type} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] [Group Γ] (ρ : Γ →* (X ≃ᵢ X)) : Prop where
  no_finite_orbit :
    IsGeometricAction ρ → HasFlatRankLE X 3 →
    ∀ (H : Subgroup Γ), Group.FG H → ¬ IsAmenable H → ¬ ContainsF2 H →
      ∀ ξ : VisualBoundary X, ¬ (Set.range (fun h : H => isoActBoundary (ρ h.1) ξ)).Finite
structure MCF26LowRankCarrierInput {X Γ : Type} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] [Group Γ] (ρ : Γ →* (X ≃ᵢ X)) : Prop where
  tits_of_coneDim_le_two :
    IsGeometricAction ρ →
    ∀ (H : Subgroup Γ) (W : Set X),
      W.Nonempty → IsClosed W → IsGeodConvex W → (∀ h ∈ H, ∀ w ∈ W, ρ h w ∈ W) →
      (∀ (v : ℕ → W) (s : ℕ → ℝ) (ω : Ultrafilter ℕ) (hs : ∀ n, 0 < s n),
        Tendsto s atTop atTop → IsNonPrincipal ω →
        HasCompactCoveringDimLE (AsymptoticCone v s ω hs) 2) →
      IsVirtuallyAbelian H ∨ ContainsF2 H

/-! ## Theorem 1.1 — Sub-commensurated subgroups of CAT(0) groups -/
/-- **Theorem 1.1(2)** (`[CLS26a, CLS26b]`-free and `[KL20]`-free mixed-factor version, version 1):
for a geometric action `ρ` of a group `Γ` on a proper complete CAT(0) space `X`, a subgroup `L ≤ Γ`
acting cocompactly on a nonempty closed geodesically convex `L`-invariant unbounded subset `Y ⊆ X`
equipped with `S : ProductSplittingData ρ L Y` (with factor basepoints `o_fac`) such that in every
factor where `S.L₀` has no rank-one isometry every Tits component of Tits diameter `≥ π` is
admissible (`hAdm`), and any subgroup `H ≤ Γ` connected to `L` by a finite commensurated chain
(`IsCommensuratedChain H L`), given `Bal95VisibilityInput` on each factor, `AB98CapraceInput ρ`,
`TitsLinearInput`, `WTA26CoreInput`, and `MCF26ProductEngineInput`, `H` is virtually abelian or
contains `F₂`. -/
theorem theorem_1_1_part2
    {X Γ : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group Γ] (ρ : Γ →* (X ≃ᵢ X)) (hgeom : IsGeometricAction ρ) (L : Subgroup Γ) (Y : Set X)
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hY_conv : IsGeodConvex Y) (hY_inv : ∀ g ∈ L, ∀ y ∈ Y, ρ g y ∈ Y)
    (hY_coc : IsCocompactOn (ρ.comp L.subtype) Y) (hY_unbdd : ¬ Bornology.IsBounded Y) (S : ProductSplittingData ρ L Y) (o_fac : ∀ i : Fin S.k, S.factor i)
    (hAdm : ∀ i : Fin S.k, (∀ g : S.L₀, ¬ @IsRankOneIsometry (S.factor i) (S.factor_metric i) (S.projFac i g)) →
      ∀ C : Set (@VisualBoundary (S.factor i) (S.factor_metric i).toPseudoMetricSpace), @IsTitsComponent (S.factor i) (S.factor_metric i) (o_fac i) C →
        @HasTitsDiamGePi (S.factor i) (S.factor_metric i) (o_fac i) C → @IsAdmissibleTitsComponent (S.factor i) (S.factor_metric i) (o_fac i) C)
    (H : Subgroup Γ) (hchain : IsCommensuratedChain H L) (hBal : ∀ i : Fin S.k,
      @Bal95VisibilityInput (S.factor i) (S.factor_metric i) (S.factor_cat0 i) (S.factor_proper i) (o_fac i)) (hAB : AB98CapraceInput ρ)
    (hTit : TitsLinearInput) (hWTA : WTA26CoreInput) (hMCF : MCF26ProductEngineInput) : IsVirtuallyAbelian H ∨ ContainsF2 H := by
  sorry
/-- **Theorem 1.1(1)** (Unrestricted arbitrary-rank strong Tits alternative for sub-commensurated
subgroups, version 1): for a geometric action `ρ` of a group `Γ` on a proper complete CAT(0) space
`X`, any convex-cocompact subgroup `L ≤ Γ` (`IsConvexCocompact ρ L`), and any subgroup `H ≤ Γ`
(not assumed finitely generated) connected to `L` by a finite commensurated chain
(`IsCommensuratedChain H L`), given `Bal95VisibilityInput`, `AB98CapraceInput ρ`, `TitsLinearInput`,
`WTA26CoreInput`, `WTA26CLSRecognitionInput`, and `MCF26ProductEngineInput`, `H` is virtually
abelian or contains `F₂`. -/
theorem theorem_1_1_part1
    {X Γ : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group Γ] (ρ : Γ →* (X ≃ᵢ X)) (hgeom : IsGeometricAction ρ)
    (L : Subgroup Γ) (hL_cc : IsConvexCocompact ρ L) (H : Subgroup Γ) (hchain : IsCommensuratedChain H L)
    (hBal : ∀ (Y : Type) [MetricSpace Y] [CompleteCAT0Space Y] [ProperSpace Y] (o : Y), Bal95VisibilityInput o) (hAB : AB98CapraceInput ρ)
    (hTit : TitsLinearInput) (hWTA : WTA26CoreInput) (hCLS : WTA26CLSRecognitionInput) (hMCF : MCF26ProductEngineInput) :
    IsVirtuallyAbelian H ∨ ContainsF2 H := by
  sorry
/-! ## Theorem 1.2 — Stationary Busemann rigidity and half-line splitting -/
/-- **Theorem 1.2(1)** (Stationary Busemann rigidity and half-line splitting, version 1): for an
isometric action `ρ` of a group `H` on a proper complete CAT(0) space `X`, a symmetric finitely
supported generating probability measure `μ` on `H`, a minimal closed convex `H`-invariant carrier
`V ⊆ X` containing basepoint `o ∈ V` of finite geometric Tits dimension with no `H`-fixed ideal
boundary point, a visually compact `H`-invariant pairwise angularly antipodal subset `K ⊆ ∂X`, and
a nonatomic `μ`-stationary visual-Borel probability measure `λ` on `K`, given `BH99TitsCAT1Input o`,
`MCF26JungCenterInput o V`, and `HurewiczWallmanInput`: the averaged Busemann drift is nonnegative,
vanishes iff `b_{w,o}` vanishes identically on `V` for all `w ∈ supp(λ)`, and zero drift implies
for every `w ∈ supp(λ)` an exact `L²` isometric half-line embedding `V × [0, ∞) ↪ X`, a
moving-basepoint asymptotic cone embedding (for any positive scales `s → +∞` and nonprincipal
ultrafilter `ω`), and whenever the ambient moving-basepoint asymptotic cone of `X` has compact
covering dimension `≤ D`, `1 ≤ D` and the moving-basepoint asymptotic cone of `V` has compact
covering dimension `≤ D - 1`. -/
theorem theorem_1_2_part1
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H] (ρ : H →* (X ≃ᵢ X)) (μ : SymmetricFinSuppGenProb H)
    (V : Set X) (o : X) (ho : o ∈ V) (hV_min : IsMinimalCarrier ρ V) (hV_dim : HasFiniteGeomTitsDim o V)
    (hV_nofix : ∀ ξ ∈ idealBoundary V, ∃ h : H, isoActBoundary (ρ h) ξ ≠ ξ) (K : Set (VisualBoundary X)) (hK_comp : @IsCompact _ (visualBoundaryTopology o) K)
    (hK_inv : ∀ h : H, ∀ w ∈ K, isoActBoundary (ρ h) w ∈ K) (hK_anti : PairwiseAntipodal o K)
    (lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o))) (hlam_stat : IsStationaryProbOn ρ o μ K lam)
    (hlam_nonatom : IsNonatomicMeasure o lam) (hBH99 : BH99TitsCAT1Input o) (hJung : MCF26JungCenterInput o V) (hHW : HurewiczWallmanInput.{0}) :
    0 ≤ avgBusemannDrift ρ o μ lam ∧ (avgBusemannDrift ρ o μ lam = 0 ↔ ∀ w ∈ topSupport o lam, ∀ x ∈ V, busemann o w x = 0) ∧ (avgBusemannDrift ρ o μ lam = 0 →
      ∀ w ∈ topSupport o lam, (∀ x ∈ V, ∀ y ∈ V, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (rayFrom x w s) (rayFrom y w t) = Real.sqrt (dist x y ^ 2 + (s - t) ^ 2)) ∧
        ∀ (v : ℕ → V) (s : ℕ → ℝ) (ω : Ultrafilter ℕ) (hs : ∀ n, 0 < s n), Tendsto s atTop atTop → IsNonPrincipal ω →
          (∃ Φ : AsymptoticCone v s ω hs → Set.Ici (0 : ℝ) → AsymptoticCone (fun n => (v n).1) s ω hs, ∀ p q : AsymptoticCone v s ω hs, ∀ a b : Set.Ici (0 : ℝ),
              dist (Φ p a) (Φ q b) = Real.sqrt (dist p q ^ 2 + (a.1 - b.1) ^ 2)) ∧
          ∀ D : ℕ, HasCompactCoveringDimLE (AsymptoticCone (fun n => (v n).1) s ω hs) D →
            1 ≤ D ∧ HasCompactCoveringDimLE (AsymptoticCone v s ω hs) (D - 1)) := by
  sorry
/-- **Theorem 1.2(2)** (Automatic orthogonality and unconditional half-line splitting, version 1):
for an isometric action `ρ` of a group `H` on a proper complete CAT(0) space `X`, a symmetric
finitely supported generating probability measure `μ` on `H`, a minimal closed convex `H`-invariant
carrier `V ⊆ X` containing `o ∈ V` of finite geometric Tits dimension with no `H`-fixed ideal
boundary point, and a nonempty visually compact `H`-invariant pairwise angularly antipodal subset
`K ⊆ ∂X` with no finite `H`-orbit, given `BH99TitsCAT1Input o`, `MCF26JungCenterInput o V`, and
`HurewiczWallmanInput`: either `H` contains `F₂`, or else `Λ(H) ⊆ K^⊥` (`angDist = π / 2`),
uniform orbit-relative Busemann sublinearity holds on `K`, a `μ`-stationary visual-Borel
probability measure on `K` exists, and every such measure `λ` is nonatomic with zero drift, and for every `w ∈ supp(λ)`, identical
vanishing of `b_{w,o}` on `V`, exact `L²` half-line splitting, moving-cone embedding (for any
positive scales `s → +∞` and nonprincipal ultrafilter `ω`), and compact covering dimension
drop `≤ D - 1` whenever the ambient moving-basepoint cone of `X` has compact covering dimension
`≤ D`. -/
theorem theorem_1_2_part2
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H] (ρ : H →* (X ≃ᵢ X)) (μ : SymmetricFinSuppGenProb H)
    (V : Set X) (o : X) (ho : o ∈ V) (hV_min : IsMinimalCarrier ρ V) (hV_dim : HasFiniteGeomTitsDim o V)
    (hV_nofix : ∀ ξ ∈ idealBoundary V, ∃ h : H, isoActBoundary (ρ h) ξ ≠ ξ) (K : Set (VisualBoundary X)) (hK_ne : K.Nonempty)
    (hK_comp : @IsCompact _ (visualBoundaryTopology o) K) (hK_inv : ∀ h : H, ∀ w ∈ K, isoActBoundary (ρ h) w ∈ K) (hK_anti : PairwiseAntipodal o K)
    (hK_nofin : ∀ w ∈ K, ¬ (Set.range (fun h : H => isoActBoundary (ρ h) w)).Finite) (hBH99 : BH99TitsCAT1Input o) (hJung : MCF26JungCenterInput o V)
    (hHW : HurewiczWallmanInput.{0}) : ContainsF2 H ∨ ((∀ ξ ∈ visualLimitSet ρ o, ∀ w ∈ K, angDist o ξ w = Real.pi / 2) ∧
     (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ h : H, ∀ w ∈ K,
       |busemann o w (ρ h o)| ≤ ε * dist o (ρ h o) + R) ∧ (∃ lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)),
       IsStationaryProbOn ρ o μ K lam) ∧ (∀ lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)), IsStationaryProbOn ρ o μ K lam →
       IsNonatomicMeasure o lam ∧ avgBusemannDrift ρ o μ lam = 0 ∧ (∀ w ∈ topSupport o lam, ∀ x ∈ V, busemann o w x = 0) ∧ (∀ w ∈ topSupport o lam,
         (∀ x ∈ V, ∀ y ∈ V, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (rayFrom x w s) (rayFrom y w t) = Real.sqrt (dist x y ^ 2 + (s - t) ^ 2)) ∧
         ∀ (v : ℕ → V) (s : ℕ → ℝ) (ω : Ultrafilter ℕ) (hs : ∀ n, 0 < s n), Tendsto s atTop atTop → IsNonPrincipal ω →
           (∃ Φ : AsymptoticCone v s ω hs → Set.Ici (0 : ℝ) → AsymptoticCone (fun n => (v n).1) s ω hs,
             ∀ p q : AsymptoticCone v s ω hs, ∀ a b : Set.Ici (0 : ℝ), dist (Φ p a) (Φ q b) = Real.sqrt (dist p q ^ 2 + (a.1 - b.1) ^ 2)) ∧
           ∀ D : ℕ, HasCompactCoveringDimLE (AsymptoticCone (fun n => (v n).1) s ω hs) D →
             1 ≤ D ∧ HasCompactCoveringDimLE (AsymptoticCone v s ω hs) (D - 1)))) := by
  sorry
/-- **Theorem 1.2(1), cocompact flat-rank specialization** (version 1): for an isometric action
`ρ` of `H` on a proper complete CAT(0) space `X` with cocompact full isometry group and flat rank
`≤ D`, a symmetric finitely supported generating probability measure `μ` on `H`, a minimal closed
convex `H`-invariant carrier `V ⊆ X` containing `o ∈ V` with no `H`-fixed ideal boundary point, a
visually compact `H`-invariant pairwise antipodal set `K ⊆ ∂X`, and a nonatomic `μ`-stationary
visual-Borel probability measure `λ` on `K` with zero averaged Busemann drift, given
`BH99TitsCAT1Input o`, `MCF26JungCenterInput o V`, `HurewiczWallmanInput`, and
`KleinerFlatRankInput o D`: for every moving basepoint sequence `v : ℕ → V`, positive
scales `s → +∞`, and nonprincipal ultrafilter `ω`, `1 ≤ D` and `AsymptoticCone v s ω hs` has compact
covering dimension `≤ D - 1`. -/
theorem theorem_1_2_part1_cocompact_flatRank
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H] (ρ : H →* (X ≃ᵢ X)) (μ : SymmetricFinSuppGenProb H)
    (V : Set X) (o : X) (ho : o ∈ V) (D : ℕ) (hV_min : IsMinimalCarrier ρ V) (hV_nofix : ∀ ξ ∈ idealBoundary V, ∃ h : H, isoActBoundary (ρ h) ξ ≠ ξ)
    (hCoc : IsCocompactFullIso X) (hRank : HasFlatRankLE X D) (K : Set (VisualBoundary X)) (hK_comp : @IsCompact _ (visualBoundaryTopology o) K)
    (hK_inv : ∀ h : H, ∀ w ∈ K, isoActBoundary (ρ h) w ∈ K) (hK_anti : PairwiseAntipodal o K)
    (lam : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o))) (hlam_stat : IsStationaryProbOn ρ o μ K lam)
    (hlam_nonatom : IsNonatomicMeasure o lam) (hBH99 : BH99TitsCAT1Input o) (hJung : MCF26JungCenterInput o V) (hHW : HurewiczWallmanInput.{0})
    (hKle : KleinerFlatRankInput o D) (hdrift : avgBusemannDrift ρ o μ lam = 0) : ∀ (v : ℕ → V) (s : ℕ → ℝ) (ω : Ultrafilter ℕ) (hs : ∀ n, 0 < s n),
      Tendsto s atTop atTop → IsNonPrincipal ω → 1 ≤ D ∧ HasCompactCoveringDimLE (AsymptoticCone v s ω hs) (D - 1) := by
  sorry
/-- **Theorem 1.2(2), cocompact flat-rank specialization** (version 1): for an isometric action
`ρ` of `H` on a proper complete CAT(0) space `X` with cocompact full isometry group and flat rank
`≤ D`, a symmetric finitely supported generating probability measure `μ` on `H`, a minimal closed
convex `H`-invariant carrier `V ⊆ X` containing `o ∈ V` with no `H`-fixed ideal boundary point, and
a nonempty visually compact `H`-invariant pairwise antipodal set `K ⊆ ∂X` with no finite `H`-orbit,
given `BH99TitsCAT1Input o`, `MCF26JungCenterInput o V`, `HurewiczWallmanInput`, and
`KleinerFlatRankInput o D`: either `H` contains `F₂`, or for every moving basepoint sequence
`v : ℕ → V`, positive scales `s → +∞`, and nonprincipal ultrafilter `ω`, `1 ≤ D` and
`AsymptoticCone v s ω hs` has compact covering dimension `≤ D - 1`. -/
theorem theorem_1_2_part2_cocompact_flatRank
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H] (ρ : H →* (X ≃ᵢ X)) (μ : SymmetricFinSuppGenProb H)
    (V : Set X) (o : X) (ho : o ∈ V) (D : ℕ) (hV_min : IsMinimalCarrier ρ V) (hV_nofix : ∀ ξ ∈ idealBoundary V, ∃ h : H, isoActBoundary (ρ h) ξ ≠ ξ)
    (hCoc : IsCocompactFullIso X) (hRank : HasFlatRankLE X D) (K : Set (VisualBoundary X)) (hK_ne : K.Nonempty)
    (hK_comp : @IsCompact _ (visualBoundaryTopology o) K) (hK_inv : ∀ h : H, ∀ w ∈ K, isoActBoundary (ρ h) w ∈ K) (hK_anti : PairwiseAntipodal o K)
    (hK_nofin : ∀ w ∈ K, ¬ (Set.range (fun h : H => isoActBoundary (ρ h) w)).Finite) (hBH99 : BH99TitsCAT1Input o) (hJung : MCF26JungCenterInput o V)
    (hHW : HurewiczWallmanInput.{0}) (hKle : KleinerFlatRankInput o D) : ContainsF2 H ∨ ∀ (v : ℕ → V) (s : ℕ → ℝ) (ω : Ultrafilter ℕ) (hs : ∀ n, 0 < s n),
      Tendsto s atTop atTop → IsNonPrincipal ω → 1 ≤ D ∧ HasCompactCoveringDimLE (AsymptoticCone v s ω hs) (D - 1) := by
  sorry
/-! ## Theorem 1.3 — Consequences in flat rank three and residual Branch (II) geometry -/
/-- **Theorem 1.3(1)** (Compact antipodal-set strong Tits alternative in flat rank `≤ 3`,
version 1): for a geometric action `ρ` of `Γ` on a proper complete CAT(0) space `X` of flat rank
`≤ 3` with basepoint `o : X`, and any subgroup `H ≤ Γ` (not assumed finitely generated) preserving
a nonempty visually compact `H`-invariant pairwise angularly antipodal subset `K ⊆ ∂X`, given
`BH99TitsCAT1Input o`, `MCF26JungCenterInput o`, `HurewiczWallmanInput`, `KleinerFlatRankInput o 3`,
`AB98CapraceInput ρ`, `STA26bNoFiniteOrbitRank3Input ρ`, and `MCF26LowRankCarrierInput ρ`, `H` is
virtually abelian or contains `F₂`. -/
theorem theorem_1_3_part1
    {X Γ : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group Γ] (ρ : Γ →* (X ≃ᵢ X)) (o : X)
    (hgeom : IsGeometricAction ρ) (hRank : HasFlatRankLE X 3) (H : Subgroup Γ) (K : Set (VisualBoundary X)) (hK_ne : K.Nonempty)
    (hK_comp : @IsCompact _ (visualBoundaryTopology o) K) (hK_inv : ∀ h ∈ H, ∀ w ∈ K, isoActBoundary (ρ h) w ∈ K) (hK_anti : PairwiseAntipodal o K)
    (hBH99 : BH99TitsCAT1Input o) (hJung : ∀ V : Set X, MCF26JungCenterInput o V) (hHW : HurewiczWallmanInput.{0}) (hKle : KleinerFlatRankInput o 3)
    (hAB : AB98CapraceInput ρ) (hNoFin : STA26bNoFiniteOrbitRank3Input ρ) (hLow : MCF26LowRankCarrierInput ρ) : IsVirtuallyAbelian H ∨ ContainsF2 H := by
  sorry

end CatZeroRigidity
