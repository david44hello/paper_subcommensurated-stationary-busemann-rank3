-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CatZeroRigidity.Defs.Subcomm

/-!
# Pure-Mathlib definitions and external-input interfaces for Theorem 1.3 (flat rank three)

Defines honestly in pure Mathlib:
- Equatorial-pole set `K₀(S)`, global angular circumradius `ρ_S`, `ν`-averaged Busemann potential
  `F_ν`, Markov operator `P_μ F`, asymptotic slope `s_ν(η)`, antipodal sublevel boundary `Z(ξ, ζ)`,
  center set `Z*(ξ, ζ)`, and canonical antipodal center predicate `IsCanonicalAntipodalCenter`.
- Rank-one joining line condition inside a carrier `V` (`BoundsFlatHalfPlaneIn V c`).
- Concrete finite-shape 2-dimensional CAT(1) spherical polyhedral complex model `Polyhedral2Model`
  with genuine 1-cell and 2-cell isometric charts, open edge strata modulo reflection, open model
  polygon quotients, chart coordinate map `τ` (NOT assumed visually continuous or visual-Borel!),
  strict internal vertices, full chartwise spherical circles, and finite saturated chartwise
  envelopes `IsFiniteSaturatedEnvelope`.
- Named external-input interfaces for `[STA26b]` (`(C3)`), `[MCF26, Thms 2.6, 5.3, 5.6]` (`(C4)(a)`, `(C5)`),
  and `[STA26]` random-walk convergence & constancy angle (`(C2)`), with genuine measurable i.i.d.
  increments (all own-paper expectation identities and envelope constructions proved internally).
-/

@[expose] public section

namespace CatZeroRigidity

open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators Classical

/-! ### 1. Equatorial-pole set, circumradius, potential, and sublevel boundaries -/

/-- Equatorial-pole set `K₀(S) = {w ∈ ∂X | ∀ η ∈ S, ∠_T(w, η) ≤ π / 2}`. -/
def equatorialPoleSet {X : Type*} [MetricSpace X] (o : X) (S : Set (VisualBoundary X)) :
    Set (VisualBoundary X) :=
  { w : VisualBoundary X | ∀ η ∈ S, angDist o w η ≤ Real.pi / 2 }

/-- Pointwise angular radius `r_S(w) = sup_{η ∈ S} ∠_T(w, η)`. -/
noncomputable def angSupRadius {X : Type*} [MetricSpace X] (o : X) (S : Set (VisualBoundary X))
    (w : VisualBoundary X) : ℝ :=
  ⨆ η : S, angDist o w η.1

/-- Global ambient angular circumradius `ρ_S = inf_{w ∈ ∂X} sup_{η ∈ S} ∠_T(w, η)`. -/
noncomputable def angCircumradius {X : Type*} [MetricSpace X] (o : X) (S : Set (VisualBoundary X)) :
    ℝ :=
  ⨅ w : VisualBoundary X, angSupRadius o S w

/-- A geodesic line `c` contained in `V` bounds a flat half-plane inside `V`. -/
def BoundsFlatHalfPlaneIn {X : Type*} [MetricSpace X] (V : Set X) (c : GeodesicLine X) : Prop :=
  ∃ f : ℝ → ℝ → X,
    (∀ t : ℝ, f t 0 = c.toFun t) ∧
    (∀ s t : ℝ, 0 ≤ t → f s t ∈ V) ∧
    (∀ s₁ s₂ t₁ t₂ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ →
      dist (f s₁ t₁) (f s₂ t₂) = Real.sqrt ((s₁ - s₂) ^ 2 + (t₁ - t₂) ^ 2))

/-- The `ν`-averaged Busemann potential `F_ν(x) = ∫ b_{w, o}(x) dν(w)`. -/
noncomputable def busemannPotential {X : Type*} [MetricSpace X] (o : X)
    (nu : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o))) (x : X) : ℝ :=
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  ∫ w : VisualBoundary X, busemann o w x ∂nu

/-- Markov averaging operator `(P_μ F)(x) = ∑_{g ∈ supp μ} μ(g) F(ρ g x)`. -/
noncomputable def markovAvg {X H : Type*} [MetricSpace X] [Group H] (ρ : H →* (X ≃ᵢ X))
    (μ : SymmetricFinSuppGenProb H) (F : X → ℝ) (x : X) : ℝ :=
  ∑ g ∈ μ.support, μ.prob g * F (ρ g x)

/-- Asymptotic slope `s_ν(η) = ∫ (-cos ∠_T(w, η)) dν(w)`. -/
noncomputable def potentialSlope {X : Type*} [MetricSpace X] (o : X)
    (nu : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)))
    (η : VisualBoundary X) : ℝ :=
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  ∫ w : VisualBoundary X, (-Real.cos (angDist o w η)) ∂nu

/-- Midpoint-arc ideal boundary set `Z(ξ, ζ) = {η ∈ ∂_∞ V | ∠_T(η, ξ) + ∠_T(η, ζ) = π}`. -/
def antipodalSublevelBoundary {X : Type*} [MetricSpace X] (o : X) (V : Set X)
    (ξ ζ : VisualBoundary X) : Set (VisualBoundary X) :=
  { η : VisualBoundary X | η ∈ idealBoundary V ∧ angDist o η ξ + angDist o η ζ = Real.pi }

/-- Center set `Z*(ξ, ζ) = {α ∈ Z(ξ, ζ) | ∀ η ∈ Z(ξ, ζ), ∠_T(α, η) ≤ π / 2}`. -/
def antipodalCenterSet {X : Type*} [MetricSpace X] (o : X) (V : Set X)
    (ξ ζ : VisualBoundary X) : Set (VisualBoundary X) :=
  { α : VisualBoundary X |
    α ∈ antipodalSublevelBoundary o V ξ ζ ∧
    ∀ η ∈ antipodalSublevelBoundary o V ξ ζ, angDist o α η ≤ Real.pi / 2 }

/-- Predicate characterizing the unique canonical angular circumcenter `c ∈ Z*(ξ, ζ)` of
Proposition 4.3(2) / Theorem 1.3(3)(c), satisfying `∠_T(c, ξ) = ∠_T(c, ζ) = π / 2`. -/
def IsCanonicalAntipodalCenter {X : Type*} [MetricSpace X] (o : X) (V : Set X)
    (ξ ζ c : VisualBoundary X) : Prop :=
  c ∈ antipodalCenterSet o V ξ ζ ∧
  (∀ x ∈ antipodalCenterSet o V ξ ζ, ∀ r : ℝ,
    (∀ z ∈ antipodalCenterSet o V ξ ζ, angDist o x z ≤ r) →
    (∀ z ∈ antipodalCenterSet o V ξ ζ, angDist o c z ≤ r)) ∧
  angDist o c ξ = Real.pi / 2 ∧ angDist o c ζ = Real.pi / 2

/-! ### 2. Finite-shape 2-dimensional spherical polyhedral complex & chartwise circle envelopes -/

/-- The unit 2-sphere `S^2 ⊂ ℝ^3`. -/
abbrev Sphere2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Spherical circle `C_{a, r} = {v ∈ S^2 | ⟪a, v⟫ = cos r}` on `S^2`. -/
def sphericalCircle (a : Sphere2) (r : ℝ) : Set Sphere2 :=
  { v : Sphere2 | @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ a.1 v.1 = Real.cos r }

/-- Point at arc-length `t` along the unit-speed great circle on `S^2` starting at `p` with
initial unit tangent `q` (orthogonal to `p`). -/
noncomputable def greatCirclePt (p q : Sphere2)
    (h_orth : @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ p.1 q.1 = 0) (t : ℝ) : Sphere2 :=
  ⟨Real.cos t • p.1 + Real.sin t • q.1, by
    rw [Metric.mem_sphere, dist_zero_right]
    have hp : ‖p.1‖ = 1 := by simp
    have hq : ‖q.1‖ = 1 := by simp
    have hsq : ‖Real.cos t • p.1 + Real.sin t • q.1‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        hp, hq, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
        h_orth]
      nlinarith [Real.sin_sq_add_cos_sq t]
    nlinarith [norm_nonneg (Real.cos t • p.1 + Real.sin t • q.1)]⟩

/-- Reflection equivalence relation `t ~ ℓ - t` on the open model edge `(0, ℓ)`. -/
def edgeReflectionSetoid (ℓ : ℝ) : Setoid (Set.Ioo (0 : ℝ) ℓ) where
  r s t := s.1 = t.1 ∨ s.1 + t.1 = ℓ
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun heq => Or.inl heq.symm) (fun hsum => Or.inr (by linarith))
      trans := fun {a b c} h1 h2 => by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact Or.inl (h1.trans h2)
        · exact Or.inr (by linarith)
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith) }

/-- Finite-shape 2-dimensional CAT(1) spherical polyhedral complex model data on a Tits component
`C ⊆ ∂X`, carrying:
- finitely many model 1-cell lengths `ℓ_e ∈ (0, π)` and genuine isometric 1-cell charts into `C`,
- finitely many nonempty open model spherical polygons `Σ_j^∘ ⊂ S^2` with finite automorphism
  groups `Aut(Σ_j) ≤ O(3)` and genuine isometric 2-cell charts from `closure(Σ_j^∘)` into `C`,
- vertex set `C^(0) ⊆ C`, and
- the minimal-carrier-cell coordinate map `τ : C → SigmaMod` characterized on all three strata
  (in particular `τ q = Sum.inl () ↔ q ∈ C^(0)`).
Crucially, `τ` is a plain function — NEVER assumed visually continuous or visual-Borel measurable
(Example 4.6 of the paper). -/
structure Polyhedral2Model {X : Type*} [MetricSpace X] (o : X) (C : Set (VisualBoundary X)) where
  numEdges : ℕ
  numPolys : ℕ
  edgeLen : Fin numEdges → ℝ
  edgeLen_pos : ∀ e, 0 < edgeLen e
  edgeLen_lt_pi : ∀ e, edgeLen e < Real.pi
  polyInterior : Fin numPolys → Set Sphere2
  polyInterior_open : ∀ j, IsOpen (polyInterior j)
  polyInterior_nonempty : ∀ j, (polyInterior j).Nonempty
  polyAut : ∀ _ : Fin numPolys,
    Subgroup (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
  polyAut_finite : ∀ j, Finite (polyAut j)
  polyAut_preserves : ∀ (j : Fin numPolys) (α : polyAut j) (v : Sphere2),
    v ∈ polyInterior j →
      (⟨α.1 v.1, by simp⟩ : Sphere2) ∈ polyInterior j
  -- Vertex set `C^(0) ⊆ C`
  vertices : Set (VisualBoundary X)
  vertices_sub : vertices ⊆ C
  -- Genuine isometric 1-cell and 2-cell charts realizing the complex structure on `C`:
  edgeCharts : ∀ e : Fin numEdges, Set (Set.Icc (0 : ℝ) (edgeLen e) → C)
  edgeCharts_isom : ∀ (e : Fin numEdges) (γ : Set.Icc (0 : ℝ) (edgeLen e) → C),
    γ ∈ edgeCharts e →
    (∀ s t, titsDist o (γ s).1 (γ t).1 = ENNReal.ofReal |s.1 - t.1|) ∧
    (γ ⟨0, le_rfl, (edgeLen_pos e).le⟩).1 ∈ vertices ∧
    (γ ⟨edgeLen e, (edgeLen_pos e).le, le_rfl⟩).1 ∈ vertices ∧
    (∀ s : Set.Ioo (0 : ℝ) (edgeLen e), (γ ⟨s.1, s.2.1.le, s.2.2.le⟩).1 ∉ vertices)
  polyCharts : ∀ j : Fin numPolys, Set (closure (polyInterior j) → C)
  polyCharts_isom : ∀ (j : Fin numPolys) (φ : closure (polyInterior j) → C),
    φ ∈ polyCharts j →
    (∀ u v, titsDist o (φ u).1 (φ v).1 = ENNReal.ofReal (sphereAngleDist u.1 v.1)) ∧
    (∀ u : polyInterior j, (φ ⟨u.1, subset_closure u.2⟩).1 ∉ vertices)

/-- Open edge quotient stratum `(0, ℓ_e) / (t ~ ℓ_e - t)` modulo reflection (`paper.tex:728`). -/
def Polyhedral2Model.EdgeStratum {X : Type*} [MetricSpace X] {o : X}
    {C : Set (VisualBoundary X)} (P : Polyhedral2Model o C) (e : Fin P.numEdges) : Type :=
  Quotient (edgeReflectionSetoid (P.edgeLen e))

/-- Quotient projection `(0, ℓ_e) → EdgeStratum e`. -/
def Polyhedral2Model.edgeProj {X : Type*} [MetricSpace X] {o : X}
    {C : Set (VisualBoundary X)} (P : Polyhedral2Model o C) (e : Fin P.numEdges)
    (t : Set.Ioo (0 : ℝ) (P.edgeLen e)) : P.EdgeStratum e :=
  Quotient.mk (edgeReflectionSetoid (P.edgeLen e)) t

/-- Orbit equivalence relation on `polyInterior j` under the finite automorphism group `polyAut j`. -/
def Polyhedral2Model.polySetoid {X : Type*} [MetricSpace X] {o : X} {C : Set (VisualBoundary X)}
    (P : Polyhedral2Model o C) (j : Fin P.numPolys) : Setoid (P.polyInterior j) where
  r u v := ∃ α : P.polyAut j, α.1 u.1.1 = v.1.1
  iseqv :=
    { refl := fun u => ⟨1, by simp⟩
      symm := fun {u v} ⟨α, hα⟩ => ⟨α⁻¹, by simp [← hα]⟩
      trans := fun {u v w} ⟨α, hα⟩ ⟨β, hβ⟩ => ⟨β * α, by simp [hα, hβ]⟩ }

/-- Open model polygon quotient stratum `Σ_j^∘ / Aut(Σ_j)`. -/
def Polyhedral2Model.PolyStratum {X : Type*} [MetricSpace X] {o : X} {C : Set (VisualBoundary X)}
    (P : Polyhedral2Model o C) (j : Fin P.numPolys) : Type :=
  Quotient (P.polySetoid j)

/-- Quotient projection `π_j : Σ_j^∘ → Σ_j^∘ / Aut(Σ_j)`. -/
def Polyhedral2Model.polyProj {X : Type*} [MetricSpace X] {o : X} {C : Set (VisualBoundary X)}
    (P : Polyhedral2Model o C) (j : Fin P.numPolys) (u : P.polyInterior j) : P.PolyStratum j :=
  Quotient.mk (P.polySetoid j) u

/-- Disjoint union `Σ_mod` of vertex stratum, open edge strata modulo reflection, and open model
polygon quotients. -/
def Polyhedral2Model.SigmaMod {X : Type*} [MetricSpace X] {o : X} {C : Set (VisualBoundary X)}
    (P : Polyhedral2Model o C) : Type :=
  Unit ⊕ (Σ e : Fin P.numEdges, P.EdgeStratum e) ⊕ (Σ j : Fin P.numPolys, P.PolyStratum j)

/-- Minimal-carrier-cell coordinate compatibility for `τ : C → P.SigmaMod`:
`τ` sends vertices (and ONLY vertices!) to the vertex stratum, non-vertex 1-cell interior points
to their reflection-quotient edge coordinate in an isometric 1-cell chart, and non-vertex 2-cell
interior points to their `Aut(Σ_j)`-orbit coordinate in an isometric 2-cell chart.
NO visual continuity or visual-Borel measurability of `τ` is assumed. -/
def Polyhedral2Model.IsCompatibleChartMap {X : Type*} [MetricSpace X] {o : X}
    {C : Set (VisualBoundary X)} (P : Polyhedral2Model o C) (τ : C → P.SigmaMod) : Prop :=
  (∀ q : C, τ q = Sum.inl () ↔ q.1 ∈ P.vertices) ∧
  (∀ (q : C) (e : Fin P.numEdges) (t : P.EdgeStratum e),
    τ q = Sum.inr (Sum.inl ⟨e, t⟩) →
      q.1 ∉ P.vertices ∧
      ∃ γ ∈ P.edgeCharts e, ∃ s : Set.Ioo (0 : ℝ) (P.edgeLen e),
        P.edgeProj e s = t ∧ γ ⟨s.1, s.2.1.le, s.2.2.le⟩ = q) ∧
  (∀ (q : C) (j : Fin P.numPolys) (p : P.PolyStratum j),
    τ q = Sum.inr (Sum.inr ⟨j, p⟩) →
      q.1 ∉ P.vertices ∧
      ∃ φ ∈ P.polyCharts j, ∃ u : P.polyInterior j,
        P.polyProj j u = p ∧ φ ⟨u.1, subset_closure u.2⟩ = q)

/-- Strict internal vertex on a Tits geodesic between `x` and `q`:
a vertex `v ∈ P.vertices` strictly between `x` and `q` (`0 < d_T(x, v)` and `0 < d_T(v, q)`)
with `d_T(x, v) + d_T(v, q) = d_T(x, q)`. -/
def HasStrictInternalVertex {X : Type*} [MetricSpace X] (o : X)
    {C : Set (VisualBoundary X)} (P : Polyhedral2Model o C) (x q : VisualBoundary X) : Prop :=
  ∃ v ∈ P.vertices,
    0 < titsDist o x v ∧ 0 < titsDist o v q ∧
    titsDist o x v + titsDist o v q = titsDist o x q

/-- Full chartwise spherical circle `π_j(C_{a, r} ∩ Σ_j^∘)` inside `Σ_j^∘ / Aut(Σ_j)`. -/
def Polyhedral2Model.fullChartwiseCircle {X : Type*} [MetricSpace X] {o : X}
    {C : Set (VisualBoundary X)} (P : Polyhedral2Model o C) (j : Fin P.numPolys)
    (a : Sphere2) (r : ℝ) : Set (P.PolyStratum j) :=
  { p : P.PolyStratum j | ∃ u : P.polyInterior j, P.polyProj j u = p ∧ u.1 ∈ sphericalCircle a r }

/-- A subset `E ⊆ Σ_mod` is a **finite saturated chartwise envelope**:
contains the vertex stratum, on each open edge stratum modulo reflection is either finite or the
entire open edge stratum, and on each open polygon stratum `Σ_j^∘ / Aut(Σ_j)` is a finite union of
full chartwise spherical circles (`r ∈ (0, π)`) and a finite set. -/
def Polyhedral2Model.IsFiniteSaturatedEnvelope {X : Type*} [MetricSpace X] {o : X}
    {C : Set (VisualBoundary X)} (P : Polyhedral2Model o C) (E : Set P.SigmaMod) : Prop :=
  Sum.inl () ∈ E ∧
  (∀ e : Fin P.numEdges,
    ({ t : P.EdgeStratum e | Sum.inr (Sum.inl ⟨e, t⟩) ∈ E }.Finite ∨
     ∀ t : P.EdgeStratum e, Sum.inr (Sum.inl ⟨e, t⟩) ∈ E)) ∧
  (∀ j : Fin P.numPolys,
    ∃ (circs : Finset (Sphere2 × ℝ)) (pts : Finset (P.PolyStratum j)),
      (∀ ar ∈ circs, 0 < ar.2 ∧ ar.2 < Real.pi) ∧
      { p : P.PolyStratum j | Sum.inr (Sum.inr ⟨j, p⟩) ∈ E } =
        (⋃ ar ∈ circs, P.fullChartwiseCircle j ar.1 ar.2) ∪ (pts : Set (P.PolyStratum j)))

/-! ### 3. Named external-input interfaces for Theorem 1.3 (all `[KL20]`-free & `[CLS26a,b]`-free!) -/

/-- **Cited input (C2) (`[STA26, Sec. 3.1, Lemma 3.4(1)]`, `[STA26b, Lemma 2.1]`)**:
Random-walk convergence and constancy-angle data for a finitely generated nonamenable `H ≤ Γ`
without `F₂` with symmetric finite-support generating probability `μ` (decoupled from any carrier
`V`!):
- strictly positive linear drift `ℓ_μ > 0`,
- `μ`-stationary Borel probability hitting measure `ν` supported on `S = topSupport o ν ⊆ C`,
- almost-everywhere antipodality `(ν × ν)({(u, v) | ∠_T(u, v) = π}) = 1`,
- genuine measurable i.i.d. increments `step : ℕ → Ω → H` of law `μ` on a probability space `(Ω, P)`
  (all finite-prefix expectation identities, symmetry, block independence, and Markov-average
  identities are PROVED internally from `step_iid_law`!),
- almost-sure visual convergence `(Z_n o) → η_∞ ~ ν` and linear escape `d(o, Z_n o) / n → ℓ_μ`,
- minimal visually compact `H`-invariant `M ⊆ S` constancy angle `θ_M ∈ [π / 2, π]`. -/
structure STA26RandomWalkData {X H : Type} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] [Group H] (ρ : H →* (X ≃ᵢ X)) (o : X) (μ : SymmetricFinSuppGenProb H) where
  drift : ℝ
  drift_pos : 0 < drift
  nu : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o))
  C : Set (VisualBoundary X)
  hC_comp : IsTitsComponent o C
  hnu_stat : IsStationaryProbOn ρ o μ Set.univ nu
  hS_sub_C : topSupport o nu ⊆ C
  -- Almost-everywhere antipodality: for ν-a.e. u, ν-a.e. v has angDist o u v = π
  hnu_antipodal :
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
    letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
    ∀ᵐ u ∂nu, ∀ᵐ v ∂nu, angDist o u v = Real.pi
  -- Genuine i.i.d. probability space `(Ω, P)` with measurable `μ`-distributed increments:
  Ω : Type
  instMeasΩ : MeasurableSpace Ω
  P : @Measure Ω instMeasΩ
  hP_prob : @IsProbabilityMeasure Ω instMeasΩ P
  step : ℕ → Ω → H
  step_mem : ∀ n ω, step n ω ∈ μ.support
  step_measurable : ∀ (n : ℕ) (a : H),
    @MeasurableSet Ω instMeasΩ { ω : Ω | step n ω = a }
  step_iid_law : ∀ (n : ℕ) (a : Fin n → H),
    P { ω : Ω | ∀ i : Fin n, step i ω = a i } =
      ∏ i : Fin n, ENNReal.ofReal (μ.prob (a i))
  -- Almost-sure visual convergence and linear escape of the right random walk `Z_n`:
  walk_tendsto_ae :
    letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
    letI : MeasurableSpace Ω := instMeasΩ
    let Z (k : ℕ) (ω : Ω) : H := (List.range k).foldl (fun acc i => acc * step i ω) 1
    ∃ η_inf : Ω → VisualBoundary X,
      @Measurable Ω (VisualBoundary X) instMeasΩ (@borel _ (visualBoundaryTopology o)) η_inf ∧
      (∀ᵐ ω ∂P, Tendsto (fun n => (Sum.inl (ρ (Z n ω) o) : VisualCompactification X)) atTop
        (𝓝 (Sum.inr (η_inf ω)))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => dist o (ρ (Z n ω) o) / (n : ℝ)) atTop (𝓝 drift)) ∧
      (∀ (B : Set (VisualBoundary X)), @MeasurableSet _ (@borel _ (visualBoundaryTopology o)) B →
        P (η_inf ⁻¹' B) = nu B)
  -- Constancy angle on a minimal visually compact H-invariant M ⊆ S:
  constancy_angle :
    ∀ M : Set (VisualBoundary X), M.Nonempty → M ⊆ topSupport o nu →
      @IsCompact _ (visualBoundaryTopology o) M →
      (∀ h : H, ∀ w ∈ M, isoActBoundary (ρ h) w ∈ M) →
      (∀ M' ⊆ M, M'.Nonempty → @IsClosed _ (visualBoundaryTopology o) M' →
        (∀ h : H, ∀ w ∈ M', isoActBoundary (ρ h) w ∈ M') → M' = M) →
      ∃ θ : ℝ, Real.pi / 2 ≤ θ ∧ θ ≤ Real.pi ∧
        ∀ p ∈ M,
          letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
          letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
          nu { x ∈ topSupport o nu | angDist o p x ≠ θ } = 0

/-- **Cited input (C5) part 1 (`[MCF26, Theorem 5.3]`)**:
In flat rank `≤ 3`, for a finitely generated nonamenable `H ≤ Γ` without `F₂` and its hitting
support `S = supp ν`, if `K₀(S) ≠ ∅` then `K₀(S)` is visually compact, `H`-invariant, and
pairwise angularly antipodal. -/
structure MCF26EquatorialPoleInput {X Γ : Type} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] [Group Γ] (ρ : Γ →* (X ≃ᵢ X)) (o : X)
    (H : Subgroup Γ) (μ : SymmetricFinSuppGenProb H)
    (rwData : STA26RandomWalkData (ρ.comp H.subtype) o μ) : Prop where
  equatorialPole_compact_antipodal :
    IsGeometricAction ρ → HasFlatRankLE X 3 →
    Group.FG H → ¬ IsAmenable H → ¬ ContainsF2 H →
    (equatorialPoleSet o (topSupport o rwData.nu)).Nonempty →
    @IsCompact _ (visualBoundaryTopology o) (equatorialPoleSet o (topSupport o rwData.nu)) ∧
    (∀ h : H, ∀ w ∈ equatorialPoleSet o (topSupport o rwData.nu),
      isoActBoundary (ρ h.1) w ∈ equatorialPoleSet o (topSupport o rwData.nu)) ∧
    PairwiseAntipodal o (equatorialPoleSet o (topSupport o rwData.nu))

/-- **Cited input (C5) part 2 (`[MCF26, Theorem 5.6]`)**:
Finite-shape 2-dimensional CAT(1) spherical polyhedral complex bounds on `C`:
- exact cellular compatibility of `τ : C → P.SigmaMod` (still NOT assumed visually continuous or
  visual-Borel!),
- finite vertex-distance set `{a : ℝ≥0∞ | a < π ∧ ∃ v ∈ C^(0), d_T(x, v) = a}` for every `x ∈ C`
  (in `ℝ≥0∞`, avoiding negative-real default traps!),
- uniform internal-vertex count bound `M_0(𝒮)`: every geodesic of length in `(0, π)` decomposes
  at `m ≤ M_0(𝒮)` strict internal vertices into `m + 1` vertex-free segments,
- finite combinatorial gallery library `GalleryType` (length `≤ C_0(𝒮)`) giving straight
  spherical development of every **vertex-free** geodesic segment `[x, q]` of length in `(0, π)`
  into `S^2`: developed starting point `devStart γ (τ x) ∈ S^2`, developed vertex endpoint
  `devVertEnd γ ∈ S^2`, and unit-speed great-circle arc `(devEdgeStart γ e, devEdgeDir γ e)`
  for each model open edge `e`.
(The spherical-circle / great-circle finite-or-whole-edge dichotomy, the chartwise circle
envelope `E_{θ_M}(x)`, the last-internal-vertex decomposition, the finite-witness criterion,
and the finite angular distance spectrum are ALL PROVED internally from these bounds!) -/
structure MCF26FiniteShapePolyhedralInput {X : Type*} [MetricSpace X] (o : X)
    {C : Set (VisualBoundary X)} (P : Polyhedral2Model o C) (τ : C → P.SigmaMod) : Type 1 where
  tau_compat : P.IsCompatibleChartMap τ
  finite_vertex_dists : ∀ x ∈ C,
    { a : ℝ≥0∞ | a < ENNReal.ofReal Real.pi ∧
      ∃ v ∈ P.vertices, titsDist o x v = a }.Finite
  maxInternalVertices : ℕ
  vertex_decomposition :
    ∀ (x q : C), 0 < titsDist o x.1 q.1 → titsDist o x.1 q.1 < ENNReal.ofReal Real.pi →
      ∃ (m : ℕ) (_ : m ≤ maxInternalVertices) (vs : Fin m → C),
        (∀ i : Fin m, (vs i).1 ∈ P.vertices) ∧
        let pt : Fin (m + 2) → C := fun k =>
          if h0 : k.1 = 0 then x
          else if hm : k.1 ≤ m then vs ⟨k.1 - 1, by omega⟩
          else q
        (∀ i : Fin (m + 1),
          0 < titsDist o (pt i.castSucc).1 (pt i.succ).1 ∧
          ¬ HasStrictInternalVertex o P (pt i.castSucc).1 (pt i.succ).1) ∧
        titsDist o x.1 q.1 = ∑ i : Fin (m + 1), titsDist o (pt i.castSucc).1 (pt i.succ).1
  GalleryType : Type
  galleryType_finite : Finite GalleryType
  devStart : GalleryType → P.SigmaMod → Sphere2
  devVertEnd : GalleryType → Sphere2
  devEdgeStart : GalleryType → Fin P.numEdges → Sphere2
  devEdgeDir : GalleryType → Fin P.numEdges → Sphere2
  devEdge_orth : ∀ (γ : GalleryType) (e : Fin P.numEdges),
    @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ (devEdgeStart γ e).1 (devEdgeDir γ e).1 = 0
  vertex_free_develop :
    ∀ (x q : C), 0 < titsDist o x.1 q.1 → titsDist o x.1 q.1 < ENNReal.ofReal Real.pi →
      ¬ HasStrictInternalVertex o P x.1 q.1 →
      ∃ γ : GalleryType,
        match τ q with
        | Sum.inl () =>
            titsDist o x.1 q.1 =
              ENNReal.ofReal (sphereAngleDist (devStart γ (τ x)) (devVertEnd γ))
        | Sum.inr (Sum.inl ⟨e, t⟩) =>
            ∃ u : Set.Ioo (0 : ℝ) (P.edgeLen e), P.edgeProj e u = t ∧
              titsDist o x.1 q.1 =
                ENNReal.ofReal (sphereAngleDist (devStart γ (τ x))
                  (greatCirclePt (devEdgeStart γ e) (devEdgeDir γ e) (devEdge_orth γ e) u.1))
        | Sum.inr (Sum.inr ⟨j, p⟩) =>
            ∃ u : P.polyInterior j, P.polyProj j u = p ∧
              titsDist o x.1 q.1 =
                ENNReal.ofReal (sphereAngleDist (devStart γ (τ x)) u.1)

end CatZeroRigidity
