-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CatZeroRigidity.Defs.Subcomm
public import CatZeroRigidity.Proofs.Theorem11Core

/-!
# Theorem 1.1 and Corollary 2.5(1)–(3)

Exact Lean 4 statements and complete proofs (complete proofs, Lean's three standard axioms only) of:
- `theorem_1_1_part2`: `[CLS26a, CLS26b]`-free and `[KL20]`-free mixed-factor strong Tits
  alternative for sub-commensurated subgroups in arbitrary flat rank.
- `theorem_1_1_part1`: Unrestricted arbitrary-rank strong Tits alternative for sub-commensurated
  subgroups of CAT(0) groups.
- `cor_2_5_centralizer_convexCocompact`, `cor_2_5_centralizer_chain`, and
  `cor_2_5_part2_and_3`: full Corollary 2.5(1)–(3).
-/

@[expose] public section

namespace CatZeroRigidity

open Set Filter Topology
open scoped ENNReal BigOperators

/-- Centralizer subgroup `C_Γ(F) = {g ∈ Γ | ∀ s ∈ F, g * s = s * g}` of a finite subset `F ⊆ Γ`. -/
def centralizerFinset {Γ : Type*} [Group Γ] (F : Finset Γ) : Subgroup Γ where
  carrier := { g : Γ | ∀ s ∈ F, g * s = s * g }
  mul_mem' := fun ha hb s hs => by rw [mul_assoc, hb s hs, ← mul_assoc, ha s hs, mul_assoc]
  one_mem' := fun s _ => by simp
  inv_mem' := fun {a} ha s hs => by
    have h := ha s hs
    calc a⁻¹ * s = a⁻¹ * (s * a) * a⁻¹ := by group
      _ = a⁻¹ * (a * s) * a⁻¹ := by rw [← h]
      _ = s * a⁻¹ := by group

/-- Two subgroups `H, H' ≤ Γ` are commensurable if `H ∩ H'` has finite index in both `H` and `H'`. -/
def AreCommensurable {Γ : Type*} [Group Γ] (H H' : Subgroup Γ) : Prop :=
  ((H ⊓ H').subgroupOf H).FiniteIndex ∧ ((H ⊓ H').subgroupOf H').FiniteIndex

/-- **Theorem 1.1(2)** (`[CLS26a, CLS26b]`-free and `[KL20]`-free mixed-factor version, version 1). -/
theorem theorem_1_1_part2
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
    IsVirtuallyAbelian H ∨ ContainsF2 H :=
  theorem_1_1_part2_proved ρ hgeom L Y hY_ne hY_closed hY_conv hY_inv hY_coc hY_unbdd S o_fac
    hAdm H hchain hBal hAB hTit hWTA hMCF

/-- **Theorem 1.1(1)** (Unrestricted arbitrary-rank strong Tits alternative for sub-commensurated
subgroups, version 1). -/
theorem theorem_1_1_part1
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
    IsVirtuallyAbelian H ∨ ContainsF2 H :=
  theorem_1_1_part1_proved ρ hgeom L hL_cc H hchain hBal hAB hTit hWTA hCLS hMCF

/-- **Corollary 2.5(1)** (Centralizers of finite sets are convex-cocompact, version 1). -/
theorem cor_2_5_centralizer_convexCocompact
    {X Γ : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Nonempty X] [Group Γ]
    (ρ : Γ →* (X ≃ᵢ X)) (hgeom : IsGeometricAction ρ)
    (F : Finset Γ) :
    IsConvexCocompact ρ (centralizerFinset F) :=
  cor_2_5_centralizer_convexCocompact_proved ρ hgeom F

/-- **Corollary 2.5(1), second sentence** (Strong Tits alternative for every subgroup connected
by a finite commensurated chain to the centralizer of a finite set `F ⊆ Γ`). -/
theorem cor_2_5_centralizer_chain
    {X Γ : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Nonempty X] [Group Γ]
    (ρ : Γ →* (X ≃ᵢ X)) (hgeom : IsGeometricAction ρ)
    (F : Finset Γ) (H : Subgroup Γ) (hchain : IsCommensuratedChain H (centralizerFinset F))
    (hBal : ∀ (Y : Type) [MetricSpace Y] [CompleteCAT0Space Y] [ProperSpace Y] (o : Y),
      Bal95VisibilityInput o)
    (hAB : AB98CapraceInput ρ)
    (hTit : TitsLinearInput)
    (hWTA : WTA26CoreInput)
    (hCLS : WTA26CLSRecognitionInput)
    (hMCF : MCF26ProductEngineInput) :
    IsVirtuallyAbelian H ∨ ContainsF2 H :=
  theorem_1_1_part1 ρ hgeom (centralizerFinset F)
    (cor_2_5_centralizer_convexCocompact ρ hgeom F) H hchain hBal hAB hTit hWTA hCLS hMCF

/-- **Corollary 2.5(2)–(3)** (Normalizers, commensurators, commensurability, overgroups, and
amenable sub-commensurated subgroups). -/
theorem cor_2_5_part2_and_3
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
      AreCommensurable H H' → IsVirtuallyAbelian H ∨ ContainsF2 H) ∧
    (∀ (H N L : Subgroup Γ), IsConvexCocompact ρ L → IsCommensuratedChain N L →
      N ≤ H → ¬ IsVirtuallyAbelian N → ContainsF2 H) ∧
    (∀ (H L : Subgroup Γ), IsConvexCocompact ρ L → IsCommensuratedChain H L →
      IsAmenable H → IsVirtuallyAbelian H) :=
  cor_2_5_part2_and_3_proved ρ hgeom hBal hAB hTit hWTA hCLS hMCF

end CatZeroRigidity
