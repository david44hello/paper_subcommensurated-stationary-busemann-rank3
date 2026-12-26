-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CatZeroRigidity.Defs.Rank3
public import CatZeroRigidity.Proofs.Theorem13Geom
public import CatZeroRigidity.Proofs.Theorem13DualPoly

/-!
# Theorem 1.3 and Proposition 4.5(1)–(3)

Exact Lean 4 statements and complete proofs (complete proofs, Lean's three standard axioms only) of:
- `theorem_1_3_part1`: Compact antipodal-set strong Tits alternative in flat rank `≤ 3`.
- `theorem_1_3_part2`: Elimination of Branch (I) (`K₀ = ∅`) and strict attained global angular
  circumradius gap `ρ_S > π / 2` in `C` (decoupled from any carrier `V`).
- `theorem_1_3_part3a` (Proposition 4.1): Full support duality and exclusion of rank-one joining
  lines in `V`.
- `theorem_1_3_part3b` (Proposition 4.2): Exact drift `(P_μ F_ν)(x) = F_ν(x) + ℓ_μ`, asymptotic
  slope formula, uniform positive minimum slope `δ > 0`, properness, and exact compact convex
  minimum locus (deriving `K₀ = ∅` internally from Theorem 1.3(2)).
- `theorem_1_3_part3c` (Proposition 4.3): Exact sublevel boundary `Z(ξ, ζ)` (with basepoint
  independence, symmetry, and `H`-equivariance), nonattainment of infimum, and unique canonical
  `H`-equivariant center `c(ξ, ζ) ∈ Z*(ξ, ζ)` with `∠_T(c, ξ) = ∠_T(c, ζ) = π / 2`.
- `theorem_1_3_part3d_and_prop_4_5` (Proposition 4.5(1)–(3)): Finite saturated broken-development
  circle envelope `E_{θ_M}(x)`, full-measure support envelope, finite-witness criterion, and finite
  angular distance spectrum — without assuming visual continuity or visual-Borel measurability of `τ`.
- `theorem_1_3_parts2_and_3`: Combined Theorem 1.3(2)–(3) bundling Part (2) (decoupled from `V`),
  minimal-carrier existence via Lemma 3.1 (`exists_minimalCarrier_of_nofix`), Parts (3)(a)–(c)
  (quantified over every minimal carrier `V` with `o ∈ V`), and Part (3)(d) & Proposition 4.5(1)–(3).
-/

@[expose] public section

namespace CatZeroRigidity

open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators

/-- **Theorem 1.3(1)** (Compact antipodal-set strong Tits alternative in flat rank `≤ 3`, version 1). -/
theorem theorem_1_3_part1
    {X Γ : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group Γ]
    (ρ : Γ →* (X ≃ᵢ X)) (o : X)
    (hgeom : IsGeometricAction ρ) (hRank : HasFlatRankLE X 3)
    (H : Subgroup Γ)
    (K : Set (VisualBoundary X))
    (hK_ne : K.Nonempty)
    (hK_comp : @IsCompact _ (visualBoundaryTopology o) K)
    (hK_inv : ∀ h ∈ H, ∀ w ∈ K, isoActBoundary (ρ h) w ∈ K)
    (hK_anti : PairwiseAntipodal o K)
    (hBH99 : BH99TitsCAT1Input o)
    (hJung : ∀ V : Set X, MCF26JungCenterInput o V)
    (hHW : HurewiczWallmanInput.{0})
    (hKle : KleinerFlatRankInput o 3)
    (hAB : AB98CapraceInput ρ)
    (hNoFin : STA26bNoFiniteOrbitRank3Input ρ)
    (hLow : MCF26LowRankCarrierInput ρ) :
    IsVirtuallyAbelian H ∨ ContainsF2 H :=
  theorem_1_3_part1_proved ρ o hgeom hRank H K hK_ne hK_comp hK_inv hK_anti hBH99 hJung hHW hKle
    hAB hNoFin hLow

/-- **Theorem 1.3(2)** (Complete elimination of Branch (I) and strict angular circumradius gap,
version 1; decoupled from any carrier `V`). -/
theorem theorem_1_3_part2
    {X Γ : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group Γ]
    (ρ : Γ →* (X ≃ᵢ X)) (o : X)
    (hgeom : IsGeometricAction ρ) (hRank : HasFlatRankLE X 3)
    (H : Subgroup Γ) (hH_fg : Group.FG H) (hH_nonamen : ¬ IsAmenable H) (hH_noF2 : ¬ ContainsF2 H)
    (μ : SymmetricFinSuppGenProb H)
    (rwData : STA26RandomWalkData (ρ.comp H.subtype) o μ)
    (hBH99 : BH99TitsCAT1Input o)
    (hJung : ∀ W : Set X, MCF26JungCenterInput o W)
    (hHW : HurewiczWallmanInput.{0})
    (hKle : KleinerFlatRankInput o 3)
    (hAB : AB98CapraceInput ρ)
    (hNoFin : STA26bNoFiniteOrbitRank3Input ρ)
    (hLow : MCF26LowRankCarrierInput ρ)
    (hEqPole : MCF26EquatorialPoleInput ρ o H μ rwData) :
    equatorialPoleSet o (topSupport o rwData.nu) = ∅ ∧
    Real.pi / 2 < angCircumradius o (topSupport o rwData.nu) ∧
    ∃ wStar ∈ rwData.C,
      angSupRadius o (topSupport o rwData.nu) wStar = angCircumradius o (topSupport o rwData.nu) :=
  theorem_1_3_part2_proved ρ o hgeom hRank H hH_fg hH_nonamen hH_noF2 μ rwData hBH99 hJung hHW
    hKle hAB hNoFin hLow hEqPole

/-- **Theorem 1.3(3)(a)** (Full support duality and exclusion of rank-one joining lines in `V`,
version 1). -/
theorem theorem_1_3_part3a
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
      BoundsFlatHalfPlaneIn V c) :=
  theorem_1_3_part3a_proved ρ o hgeom hRank H hH_fg hH_nonamen hH_noF2 μ V ho hV_min rwData
    hNoFin hWTA

/-- **Theorem 1.3(3)(b)** (Exact drift, asymptotic slope formula, uniformly positive slope,
properness, and compact convex minimum locus of `F_ν`, version 1). -/
theorem theorem_1_3_part3b
    {X Γ : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group Γ]
    (ρ : Γ →* (X ≃ᵢ X)) (o : X)
    (hgeom : IsGeometricAction ρ) (hRank : HasFlatRankLE X 3)
    (H : Subgroup Γ) (hH_fg : Group.FG H) (hH_nonamen : ¬ IsAmenable H) (hH_noF2 : ¬ ContainsF2 H)
    (μ : SymmetricFinSuppGenProb H)
    (V : Set X) (ho : o ∈ V) (hV_min : IsMinimalCarrier (ρ.comp H.subtype) V)
    (rwData : STA26RandomWalkData (ρ.comp H.subtype) o μ)
    (hBH99 : BH99TitsCAT1Input o)
    (hJung : ∀ W : Set X, MCF26JungCenterInput o W)
    (hHW : HurewiczWallmanInput.{0})
    (hKle : KleinerFlatRankInput o 3)
    (hAB : AB98CapraceInput ρ)
    (hNoFin : STA26bNoFiniteOrbitRank3Input ρ)
    (hLow : MCF26LowRankCarrierInput ρ)
    (hEqPole : MCF26EquatorialPoleInput ρ o H μ rwData) :
    (∀ x y : X, |busemannPotential o rwData.nu x - busemannPotential o rwData.nu y| ≤ dist x y) ∧
    (∀ x y b : X, ∀ u ∈ Set.Icc (0 : ℝ) 1, IsPointAt x y u b →
      busemannPotential o rwData.nu b ≤
        (1 - u) * busemannPotential o rwData.nu x + u * busemannPotential o rwData.nu y) ∧
    (∀ x ∈ V, markovAvg (ρ.comp H.subtype) μ (busemannPotential o rwData.nu) x =
      busemannPotential o rwData.nu x + rwData.drift) ∧
    (∀ η ∈ idealBoundary V,
      Tendsto (fun t : ℝ => busemannPotential o rwData.nu (rayFrom o η t) / t) atTop
        (𝓝 (potentialSlope o rwData.nu η))) ∧
    (∃ δ : ℝ, 0 < δ ∧
      (∀ η ∈ idealBoundary V, δ ≤ potentialSlope o rwData.nu η) ∧
      (∃ η₀ ∈ idealBoundary V, potentialSlope o rwData.nu η₀ = δ) ∧
      (∃ R : ℝ, ∀ x ∈ V, R ≤ dist o x → (δ / 2) * dist o x ≤ busemannPotential o rwData.nu x) ∧
      (∀ C : ℝ, IsCompact { x ∈ V | busemannPotential o rwData.nu x ≤ C }) ∧
      let M_min : Set X := { x ∈ V | ∀ y ∈ V, busemannPotential o rwData.nu x ≤ busemannPotential o rwData.nu y }
      M_min.Nonempty ∧ IsCompact M_min ∧ IsGeodConvex M_min) :=
  theorem_1_3_part3b_proved ρ o hgeom hRank H hH_fg hH_nonamen hH_noF2 μ V ho hV_min rwData
    hBH99 hJung hHW hKle hAB hNoFin hLow hEqPole

/-- **Theorem 1.3(3)(c) & Proposition 4.3** (Exact sublevel boundary `Z(ξ, ζ)` with symmetry,
basepoint independence, and `H`-equivariance, nonattainment of infimum, and unique canonical
`H`-equivariant midpoint `c(ξ, ζ) ∈ Z*(ξ, ζ)` for non-joined antipodal pairs, version 1). -/
theorem theorem_1_3_part3c
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    (ρ : H →* (X ≃ᵢ X)) (o : X)
    (V : Set X) (ho : o ∈ V)
    (hV_closed : IsClosed V) (hV_conv : IsGeodConvex V)
    (hV_inv : ∀ h : H, ∀ v ∈ V, ρ h v ∈ V)
    (hV_dim : HasFiniteGeomTitsDim o V)
    (hBH99 : BH99TitsCAT1Input o)
    (hJung : MCF26JungCenterInput o V)
    (ξ ζ : VisualBoundary X)
    (hξ : ξ ∈ idealBoundary V) (hζ : ζ ∈ idealBoundary V)
    (hanti : angDist o ξ ζ = Real.pi) :
    (∀ t : ℝ, ({ x ∈ V | busemann o ξ x + busemann o ζ x ≤ t }).Nonempty →
      idealBoundary { x ∈ V | busemann o ξ x + busemann o ζ x ≤ t } =
        antipodalSublevelBoundary o V ξ ζ) ∧
    (∀ o' : X, antipodalSublevelBoundary o' V ξ ζ = antipodalSublevelBoundary o V ξ ζ) ∧
    (antipodalSublevelBoundary o V ξ ζ = antipodalSublevelBoundary o V ζ ξ) ∧
    (∀ h : H, antipodalSublevelBoundary o V (isoActBoundary (ρ h) ξ) (isoActBoundary (ρ h) ζ) =
      isoActBoundary (ρ h) '' antipodalSublevelBoundary o V ξ ζ) ∧
    ((¬ ∃ c : GeodesicLine X, (∀ t : ℝ, c.toFun t ∈ V) ∧
        c.posEndpoint = ξ ∧ c.negEndpoint = ζ) →
      (¬ ∃ x₀ ∈ V, ∀ y ∈ V, busemann o ξ x₀ + busemann o ζ x₀ ≤ busemann o ξ y + busemann o ζ y) ∧
      ∃! c : VisualBoundary X,
        IsCanonicalAntipodalCenter o V ξ ζ c ∧
        ∀ h : H, IsCanonicalAntipodalCenter o V
          (isoActBoundary (ρ h) ξ) (isoActBoundary (ρ h) ζ) (isoActBoundary (ρ h) c)) :=
  theorem_1_3_part3c_proved ρ o V ho hV_closed hV_conv hV_inv hV_dim hBH99 hJung ξ ζ hξ hζ hanti

/-- **Theorem 1.3(3)(d) & Proposition 4.5(1)–(3)** (Broken-development circle envelope,
finite-witness criterion, and finite angular distance spectrum in finite-shape 2-dimensional
spherical polyhedral components, version 1; without assuming visual continuity or visual-Borel
measurability of `τ`). -/
theorem theorem_1_3_part3d_and_prop_4_5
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
          ({ a : ℝ | ∃ x ∈ S', ∃ z ∈ S', angDist o x z = a }).Finite) :=
  theorem_1_3_part3d_and_prop_4_5_proved ρ o μ rwData P τ hPoly hBH99 M hM_ne hM_sub θ_M hθ_lo
    hθ_hi hθ_const

/-- **Theorem 1.3(2)–(3)** (Combined elimination of Branch (I), existence of a minimal carrier via
Lemma 3.1, and full residual Branch (II) geometry: Parts (2), (3)(a), (3)(b), (3)(c), and (3)(d) &
Proposition 4.5(1)–(3), version 1; decoupled from any assumed minimal carrier `V` before the colon). -/
theorem theorem_1_3_parts2_and_3
    {X Γ : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group Γ]
    (ρ : Γ →* (X ≃ᵢ X)) (o : X)
    (hgeom : IsGeometricAction ρ) (hRank : HasFlatRankLE X 3)
    (H : Subgroup Γ) (hH_fg : Group.FG H) (hH_nonamen : ¬ IsAmenable H) (hH_noF2 : ¬ ContainsF2 H)
    (μ : SymmetricFinSuppGenProb H)
    (rwData : STA26RandomWalkData (ρ.comp H.subtype) o μ)
    (hBH99 : BH99TitsCAT1Input o)
    (hJung : ∀ W : Set X, MCF26JungCenterInput o W)
    (hHW : HurewiczWallmanInput.{0})
    (hKle : KleinerFlatRankInput o 3)
    (hAB : AB98CapraceInput ρ)
    (hNoFin : STA26bNoFiniteOrbitRank3Input ρ)
    (hLow : MCF26LowRankCarrierInput ρ)
    (hWTA : WTA26CoreInput)
    (hEqPole : MCF26EquatorialPoleInput ρ o H μ rwData) :
    (equatorialPoleSet o (topSupport o rwData.nu) = ∅ ∧
     Real.pi / 2 < angCircumradius o (topSupport o rwData.nu) ∧
     ∃ wStar ∈ rwData.C,
       angSupRadius o (topSupport o rwData.nu) wStar = angCircumradius o (topSupport o rwData.nu)) ∧
    (∃ V : Set X, IsMinimalCarrier (ρ.comp H.subtype) V) ∧
    (∀ (V : Set X), o ∈ V → IsMinimalCarrier (ρ.comp H.subtype) V →
      ((∀ ξ ∈ topSupport o rwData.nu, ∀ ζ ∈ topSupport o rwData.nu,
          IsDualBoundaryPair (ρ.comp H.subtype) o ξ ζ) ∧
       (∀ c : GeodesicLine X, (∀ t : ℝ, c.toFun t ∈ V) →
          c.posEndpoint ∈ topSupport o rwData.nu → c.negEndpoint ∈ topSupport o rwData.nu →
          BoundsFlatHalfPlaneIn V c)) ∧
      ((∀ x y : X, |busemannPotential o rwData.nu x - busemannPotential o rwData.nu y| ≤ dist x y) ∧
       (∀ x y b : X, ∀ u ∈ Set.Icc (0 : ℝ) 1, IsPointAt x y u b →
          busemannPotential o rwData.nu b ≤
            (1 - u) * busemannPotential o rwData.nu x + u * busemannPotential o rwData.nu y) ∧
       (∀ x ∈ V, markovAvg (ρ.comp H.subtype) μ (busemannPotential o rwData.nu) x =
          busemannPotential o rwData.nu x + rwData.drift) ∧
       (∀ η ∈ idealBoundary V,
          Tendsto (fun t : ℝ => busemannPotential o rwData.nu (rayFrom o η t) / t) atTop
            (𝓝 (potentialSlope o rwData.nu η))) ∧
       (∃ δ : ℝ, 0 < δ ∧
          (∀ η ∈ idealBoundary V, δ ≤ potentialSlope o rwData.nu η) ∧
          (∃ η₀ ∈ idealBoundary V, potentialSlope o rwData.nu η₀ = δ) ∧
          (∃ R : ℝ, ∀ x ∈ V, R ≤ dist o x → (δ / 2) * dist o x ≤ busemannPotential o rwData.nu x) ∧
          (∀ C : ℝ, IsCompact { x ∈ V | busemannPotential o rwData.nu x ≤ C }) ∧
          let M_min : Set X := { x ∈ V | ∀ y ∈ V, busemannPotential o rwData.nu x ≤ busemannPotential o rwData.nu y }
          M_min.Nonempty ∧ IsCompact M_min ∧ IsGeodConvex M_min)) ∧
      (∀ ξ ∈ idealBoundary V, ∀ ζ ∈ idealBoundary V, angDist o ξ ζ = Real.pi →
        (∀ t : ℝ, ({ x ∈ V | busemann o ξ x + busemann o ζ x ≤ t }).Nonempty →
          idealBoundary { x ∈ V | busemann o ξ x + busemann o ζ x ≤ t } =
            antipodalSublevelBoundary o V ξ ζ) ∧
        (∀ o' : X, antipodalSublevelBoundary o' V ξ ζ = antipodalSublevelBoundary o V ξ ζ) ∧
        (antipodalSublevelBoundary o V ξ ζ = antipodalSublevelBoundary o V ζ ξ) ∧
        (∀ h : H, antipodalSublevelBoundary o V (isoActBoundary (ρ h.1) ξ) (isoActBoundary (ρ h.1) ζ) =
          isoActBoundary (ρ h.1) '' antipodalSublevelBoundary o V ξ ζ) ∧
        ((¬ ∃ c : GeodesicLine X, (∀ t : ℝ, c.toFun t ∈ V) ∧
            c.posEndpoint = ξ ∧ c.negEndpoint = ζ) →
          (¬ ∃ x₀ ∈ V, ∀ y ∈ V, busemann o ξ x₀ + busemann o ζ x₀ ≤ busemann o ξ y + busemann o ζ y) ∧
          ∃! c : VisualBoundary X,
            IsCanonicalAntipodalCenter o V ξ ζ c ∧
            ∀ h : H, IsCanonicalAntipodalCenter o V
              (isoActBoundary (ρ h.1) ξ) (isoActBoundary (ρ h.1) ζ) (isoActBoundary (ρ h.1) c)))) ∧
    (∀ (P : Polyhedral2Model o rwData.C) (τ : rwData.C → P.SigmaMod),
      MCF26FiniteShapePolyhedralInput o P τ →
      ∀ (M : Set (VisualBoundary X)), M.Nonempty → M ⊆ topSupport o rwData.nu →
      ∀ (θ_M : ℝ), Real.arccos (-1 / 3) ≤ θ_M → θ_M < Real.pi →
      (∀ q ∈ M,
        letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
        letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
        rwData.nu { x ∈ topSupport o rwData.nu | angDist o q x ≠ θ_M } = 0) →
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
            ({ a : ℝ | ∃ x ∈ S', ∃ z ∈ S', angDist o x z = a }).Finite)) := by
  have : Nonempty X := ⟨o⟩
  have hH_nofin : ∀ ξ : VisualBoundary X,
      ¬ (Set.range (fun h : H => isoActBoundary (ρ h.1) ξ)).Finite :=
    hNoFin.no_finite_orbit hgeom hRank H hH_fg hH_nonamen hH_noF2
  have hH_nofix : ∀ ξ : VisualBoundary X, ∃ h : H, isoActBoundary (ρ h.1) ξ ≠ ξ := by
    intro ξ
    by_contra hfix
    have hall : ∀ h : H, isoActBoundary (ρ h.1) ξ = ξ := fun h =>
      Classical.byContradiction fun hne => hfix ⟨h, hne⟩
    apply hH_nofin ξ
    refine (Set.finite_singleton ξ).subset ?_
    rintro _ ⟨h, rfl⟩
    exact Set.mem_singleton_iff.mpr (hall h)
  have hV_exists : ∃ V : Set X, IsMinimalCarrier (ρ.comp H.subtype) V :=
    exists_minimalCarrier_of_nofix (ρ.comp H.subtype) hH_nofix
  have hCoc : IsCocompactFullIso X := by
    rcases hgeom.2 with ⟨K, -, hKcomp, hKcov⟩
    exact ⟨K, hKcomp, fun x => let ⟨g, hg⟩ := hKcov x trivial; ⟨ρ g, hg⟩⟩
  exact ⟨theorem_1_3_part2 ρ o hgeom hRank H hH_fg hH_nonamen hH_noF2 μ rwData hBH99 hJung hHW
      hKle hAB hNoFin hLow hEqPole,
    hV_exists,
    fun V ho hV_min => by
      have hV_dim : HasFiniteGeomTitsDim o V :=
        hKle.geomTitsDim_finite hCoc hRank V hV_min.2.1 hV_min.2.2.1
      exact ⟨theorem_1_3_part3a ρ o hgeom hRank H hH_fg hH_nonamen hH_noF2 μ V ho hV_min rwData
          hNoFin hWTA,
        theorem_1_3_part3b ρ o hgeom hRank H hH_fg hH_nonamen hH_noF2 μ V ho hV_min rwData hBH99
          hJung hHW hKle hAB hNoFin hLow hEqPole,
        fun ξ hξ ζ hζ hanti =>
          theorem_1_3_part3c (ρ.comp H.subtype) o V ho hV_min.2.1 hV_min.2.2.1 hV_min.2.2.2.1 hV_dim
            hBH99 (hJung V) ξ ζ hξ hζ hanti⟩,
    fun P τ hPoly M hM_ne hM_sub θ_M hθ_lo hθ_hi hθ_const =>
      theorem_1_3_part3d_and_prop_4_5 (ρ.comp H.subtype) o μ rwData P τ hPoly hBH99 M hM_ne hM_sub
        θ_M hθ_lo hθ_hi hθ_const⟩

end CatZeroRigidity
