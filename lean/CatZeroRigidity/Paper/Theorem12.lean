-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CatZeroRigidity.Defs.Core
public import CatZeroRigidity.Proofs.Theorem12Core

/-!
# Theorem 1.2 (Stationary Busemann rigidity and exact half-line splitting in arbitrary flat rank)

Exact Lean 4 statements and complete proofs (complete proofs, Lean's three standard axioms only) of:
- `theorem_1_2_part1`: Nonnegative drift, zero-drift Busemann vanishing iff, exact L² half-line
  embedding `V × [0, ∞) ↪ X`, moving-basepoint asymptotic cone embedding `V_ω × [0, ∞) ↪ X_ω`,
  and compact covering dimension drop `≤ D - 1`.
- `theorem_1_2_part2`: Automatic orthogonality `Λ(H) ⊥ K`, uniform orbit-relative Busemann
  sublinearity, stationary measure existence, and unconditional half-line splitting (with
  moving-sequence `π`-convergence proved directly in `Proofs/Busemann.lean`).
- `theorem_1_2_part1_cocompact_flatRank` and `theorem_1_2_part2_cocompact_flatRank`: cocompact
  flat-rank-`D` specializations via moving-basepoint recentering.
-/

@[expose] public section

namespace CatZeroRigidity

open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators

/-- **Theorem 1.2(1)** (Nonnegative drift and zero-drift rigidity, version 1). -/
theorem theorem_1_2_part1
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
            1 ≤ D ∧ HasCompactCoveringDimLE (AsymptoticCone v s ω hs) (D - 1)) :=
  theorem_1_2_part1_proved ρ μ V o ho hV_min hV_dim hV_nofix K hK_comp hK_inv hK_anti
    lam hlam_stat hlam_nonatom hBH99 hJung hHW

/-- **Theorem 1.2(2)** (Automatic orthogonality and unconditional half-line splitting, version 1). -/
theorem theorem_1_2_part2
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
             1 ≤ D ∧ HasCompactCoveringDimLE (AsymptoticCone v s ω hs) (D - 1)))) :=
  theorem_1_2_part2_proved ρ μ V o ho hV_min hV_dim hV_nofix K hK_ne hK_comp hK_inv hK_anti
    hK_nofin hBH99 hJung hHW

/-- **Theorem 1.2(1), cocompact flat-rank specialization** (version 1). -/
theorem theorem_1_2_part1_cocompact_flatRank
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
      1 ≤ D ∧ HasCompactCoveringDimLE (AsymptoticCone v s ω hs) (D - 1) :=
  theorem_1_2_part1_cocompact_flatRank_proved ρ μ V o ho D hV_min hV_nofix hCoc hRank K
    hK_comp hK_inv hK_anti lam hlam_stat hlam_nonatom hBH99 hJung hHW hKle hdrift

/-- **Theorem 1.2(2), cocompact flat-rank specialization** (version 1). -/
theorem theorem_1_2_part2_cocompact_flatRank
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
      1 ≤ D ∧ HasCompactCoveringDimLE (AsymptoticCone v s ω hs) (D - 1) :=
  theorem_1_2_part2_cocompact_flatRank_proved ρ μ V o ho D hV_min hV_nofix hCoc hRank K
    hK_ne hK_comp hK_inv hK_anti hK_nofin hBH99 hJung hHW hKle

end CatZeroRigidity
