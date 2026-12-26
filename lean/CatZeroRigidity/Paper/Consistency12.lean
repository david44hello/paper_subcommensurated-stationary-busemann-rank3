-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CatZeroRigidity.Defs.Core

/-!
# Joint consistency witness for Theorem 1.2 geometric carrier & cited boundary inputs

This file proves, from Lean's three standard axioms only, that `X = ℝ` equipped with the standard
action of the infinite dihedral group `D_∞` (acting by translations and reflection on `V = Set.univ`,
basepoint `o = 0`) simultaneously satisfies:
- `CompleteCAT0Space ℝ`, `ProperSpace ℝ`,
- `IsMinimalCarrier ρ Set.univ`, `HasFiniteGeomTitsDim 0 Set.univ`,
- no `D_∞`-fixed point in `idealBoundary Set.univ`,
- `SymmetricFinSuppGenProb InfDihedral`,
- `BH99TitsCAT1Input (0 : ℝ)`, and
- `MCF26JungCenterInput (0 : ℝ) Set.univ`.
(Note: since `∂ℝ = {+∞, -∞}` is finite, this model specifically witnesses compatibility of the
ambient CAT(0) carrier, generating probability, and cited Tits/Jung boundary inputs.)
-/

@[expose] public section

namespace CatZeroRigidity.Consistency12

open Set Filter Topology
open scoped ENNReal BigOperators Classical

/-- `ℝ` is a complete CAT(0) space. -/
instance realCompleteCAT0Space : CompleteCAT0Space ℝ where
  exists_mid x v := ⟨(x + v) / 2, fun z => by
    simp only [Real.dist_eq]
    nlinarith [sq_abs (z - (x + v) / 2), sq_abs (z - x), sq_abs (z - v), sq_abs (x - v)]⟩

/-- Positive ray `t ↦ t` on `ℝ`. -/
def posRay : GeodesicRay ℝ where
  toFun := fun t => t
  isometric := fun s t _ _ => by simp [Real.dist_eq]

/-- Negative ray `t ↦ -t` on `ℝ`. -/
def negRay : GeodesicRay ℝ where
  toFun := fun t => -t
  isometric := fun s t _ _ => by
    simp only [Real.dist_eq]
    rw [show -s - -t = -(s - t) by ring, abs_neg]

/-- Positive boundary point `+∞ ∈ ∂ℝ`. -/
def posInf : VisualBoundary ℝ := Quotient.mk (asymptoticSetoid ℝ) posRay

/-- Negative boundary point `-∞ ∈ ∂ℝ`. -/
def negInf : VisualBoundary ℝ := Quotient.mk (asymptoticSetoid ℝ) negRay

theorem posInf_ne_negInf : posInf ≠ negInf := by
  intro h
  have hEq : IsAsymptotic posRay negRay := Quotient.exact h
  rcases hEq with ⟨C, hC⟩
  have h1 := hC (max 0 C + 1) (by linarith [le_max_left (0 : ℝ) C])
  simp only [posRay, negRay, Real.dist_eq] at h1
  have h2 : |max 0 C + 1 - -(max 0 C + 1)| = 2 * (max 0 C + 1) := by
    rw [show max 0 C + 1 - -(max 0 C + 1) = 2 * (max 0 C + 1) by ring]
    exact abs_of_nonneg (by linarith [le_max_left (0 : ℝ) C])
  linarith [le_max_left (0 : ℝ) C, le_max_right (0 : ℝ) C]

/-- Every geodesic ray in `ℝ` is `t ↦ r(0) + t` or `t ↦ r(0) - t`. -/
theorem real_ray_trichotomy (r : GeodesicRay ℝ) :
    (∀ t : ℝ, 0 ≤ t → r.toFun t = r.toFun 0 + t) ∨
    (∀ t : ℝ, 0 ≤ t → r.toFun t = r.toFun 0 - t) := by
  have h1 := r.isometric 1 0 zero_le_one le_rfl
  simp only [Real.dist_eq, sub_zero, abs_one] at h1
  rcases eq_or_eq_neg_of_abs_eq h1 with hpos | hneg
  · left
    intro t ht
    have ht0 := r.isometric t 0 ht le_rfl
    have ht1 := r.isometric t 1 ht zero_le_one
    simp only [Real.dist_eq, sub_zero] at ht0 ht1
    rw [abs_of_nonneg ht] at ht0
    rcases eq_or_eq_neg_of_abs_eq ht0 with hA | hB
    · linarith
    · have hsub : r.toFun t - r.toFun 1 = -(t + 1) := by linarith
      rw [hsub, abs_neg, abs_of_nonneg (by linarith)] at ht1
      have hle : |t - 1| ≤ t + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rcases le_or_gt t 1 with ht_le | ht_gt
      · rw [abs_of_nonpos (by linarith)] at ht1; linarith
      · rw [abs_of_pos (by linarith)] at ht1; linarith
  · right
    intro t ht
    have ht0 := r.isometric t 0 ht le_rfl
    have ht1 := r.isometric t 1 ht zero_le_one
    simp only [Real.dist_eq, sub_zero] at ht0 ht1
    rw [abs_of_nonneg ht] at ht0
    rcases eq_or_eq_neg_of_abs_eq ht0 with hA | hB
    · have hsub : r.toFun t - r.toFun 1 = t + 1 := by linarith
      rw [hsub, abs_of_nonneg (by linarith)] at ht1
      rcases le_or_gt t 1 with ht_le | ht_gt
      · rw [abs_of_nonpos (by linarith)] at ht1; linarith
      · rw [abs_of_pos (by linarith)] at ht1; linarith
    · linarith

theorem real_boundary_eq (ξ : VisualBoundary ℝ) : ξ = posInf ∨ ξ = negInf := by
  refine Quotient.inductionOn ξ fun r => ?_
  rcases real_ray_trichotomy r with hpos | hneg
  · left
    exact Quotient.sound ⟨|r.toFun 0|, fun t ht => by
      simp only [posRay, Real.dist_eq, hpos t ht, add_sub_cancel_right, le_refl]⟩
  · right
    exact Quotient.sound ⟨|r.toFun 0|, fun t ht => by
      simp only [negRay, Real.dist_eq, hneg t ht]
      rw [show r.toFun 0 - t - -t = r.toFun 0 by ring]⟩

theorem rayFrom_real_pos (t : ℝ) (ht : 0 ≤ t) : rayFrom (0 : ℝ) posInf t = t := by
  have hex : ∃ r : GeodesicRay ℝ, r.toFun 0 = 0 ∧ Quotient.mk (asymptoticSetoid ℝ) r = posInf :=
    ⟨posRay, rfl, rfl⟩
  unfold rayFrom
  rw [dif_pos hex]
  have h0 := hex.choose_spec.1
  have hq := hex.choose_spec.2
  rcases real_ray_trichotomy hex.choose with hpos | hneg
  · rw [hpos t ht, h0, zero_add]
  · exfalso
    have : Quotient.mk (asymptoticSetoid ℝ) hex.choose = negInf :=
      Quotient.sound ⟨0, fun s hs => by
        simp only [negRay, Real.dist_eq, hneg s hs, h0, zero_sub, sub_self, abs_zero, le_refl]⟩
    exact posInf_ne_negInf (hq.symm.trans this)

theorem rayFrom_real_neg (t : ℝ) (ht : 0 ≤ t) : rayFrom (0 : ℝ) negInf t = -t := by
  have hex : ∃ r : GeodesicRay ℝ, r.toFun 0 = 0 ∧ Quotient.mk (asymptoticSetoid ℝ) r = negInf :=
    ⟨negRay, neg_zero, rfl⟩
  unfold rayFrom
  rw [dif_pos hex]
  have h0 := hex.choose_spec.1
  have hq := hex.choose_spec.2
  rcases real_ray_trichotomy hex.choose with hpos | hneg
  · exfalso
    have : Quotient.mk (asymptoticSetoid ℝ) hex.choose = posInf :=
      Quotient.sound ⟨0, fun s hs => by
        simp only [posRay, Real.dist_eq, hpos s hs, h0, zero_add, sub_self, abs_zero, le_refl]⟩
    exact posInf_ne_negInf (this.symm.trans hq)
  · rw [hneg t ht, h0, zero_sub]

theorem angDist_real_self (ξ : VisualBoundary ℝ) : angDist (0 : ℝ) ξ ξ = 0 := by
  unfold angDist
  have hval : ∀ t : Set.Ioi (0 : ℝ), compAngle (0 : ℝ) (rayFrom 0 ξ t.1) (rayFrom 0 ξ t.1) = 0 := by
    intro t
    unfold compAngle
    split_ifs with h0
    · rfl
    · have hd : dist (0 : ℝ) (rayFrom 0 ξ t.1) ≠ 0 := fun h => h0 (Or.inl h)
      rw [dist_self, show (0 : ℝ) ^ 2 = 0 by norm_num, sub_zero]
      have hnum : (dist (0 : ℝ) (rayFrom 0 ξ t.1) ^ 2 + dist (0 : ℝ) (rayFrom 0 ξ t.1) ^ 2) /
          (2 * dist (0 : ℝ) (rayFrom 0 ξ t.1) * dist (0 : ℝ) (rayFrom 0 ξ t.1)) = 1 := by
        field_simp [hd]; ring
      rw [hnum, Real.arccos_one]
  simp only [hval, ciSup_const]

theorem angDist_real_pos_neg : angDist (0 : ℝ) posInf negInf = Real.pi := by
  unfold angDist
  have hval : ∀ t : Set.Ioi (0 : ℝ),
      compAngle (0 : ℝ) (rayFrom 0 posInf t.1) (rayFrom 0 negInf t.1) = Real.pi := by
    intro t
    have ht : 0 < t.1 := t.2
    rw [rayFrom_real_pos t.1 ht.le, rayFrom_real_neg t.1 ht.le]
    unfold compAngle
    have h1 : dist (0 : ℝ) t.1 = t.1 := by simp [Real.dist_eq, abs_of_pos ht]
    have h2 : dist (0 : ℝ) (-t.1) = t.1 := by simp [Real.dist_eq, abs_of_pos ht]
    have h3 : dist t.1 (-t.1) = 2 * t.1 := by
      rw [Real.dist_eq, show t.1 - -t.1 = 2 * t.1 by ring, abs_of_pos (by linarith)]
    rw [h1, h2, h3, if_neg (by intro h; rcases h with h | h <;> exact ht.ne' h)]
    have hnum : (t.1 ^ 2 + t.1 ^ 2 - (2 * t.1) ^ 2) / (2 * t.1 * t.1) = -1 := by
      field_simp [ht.ne']; ring
    rw [hnum, Real.arccos_neg_one]
  simp only [hval, ciSup_const]

theorem angDist_real_neg_pos : angDist (0 : ℝ) negInf posInf = Real.pi := by
  unfold angDist
  have hval : ∀ t : Set.Ioi (0 : ℝ),
      compAngle (0 : ℝ) (rayFrom 0 negInf t.1) (rayFrom 0 posInf t.1) = Real.pi := by
    intro t
    have ht : 0 < t.1 := t.2
    rw [rayFrom_real_pos t.1 ht.le, rayFrom_real_neg t.1 ht.le]
    unfold compAngle
    have h1 : dist (0 : ℝ) t.1 = t.1 := by simp [Real.dist_eq, abs_of_pos ht]
    have h2 : dist (0 : ℝ) (-t.1) = t.1 := by simp [Real.dist_eq, abs_of_pos ht]
    have h3 : dist (-t.1) t.1 = 2 * t.1 := by
      rw [dist_comm, Real.dist_eq, show t.1 - -t.1 = 2 * t.1 by ring, abs_of_pos (by linarith)]
    rw [h1, h2, h3, if_neg (by intro h; rcases h with h | h <;> exact ht.ne' h)]
    have hnum : (t.1 ^ 2 + t.1 ^ 2 - (2 * t.1) ^ 2) / (2 * t.1 * t.1) = -1 := by
      field_simp [ht.ne']; ring
    rw [hnum, Real.arccos_neg_one]
  simp only [hval, ciSup_const]

theorem titsDist_real_self (ξ : VisualBoundary ℝ) : titsDist (0 : ℝ) ξ ξ = 0 := by
  unfold titsDist
  refine le_antisymm (sInf_le ?_) bot_le
  refine ⟨fun _ => ξ, rfl, rfl, fun _ ε hε => ⟨1, one_pos, fun _ _ => by rw [angDist_real_self]; exact hε⟩, ?_⟩
  unfold angCurveLength
  simp only [angDist_real_self, ENNReal.ofReal_zero, Finset.sum_const_zero, ite_self, ciSup_const, le_refl]

theorem titsDist_real_ne {ξ η : VisualBoundary ℝ} (hne : ξ ≠ η) :
    titsDist (0 : ℝ) ξ η = ⊤ := by
  unfold titsDist
  rw [sInf_eq_top]
  intro L ⟨γ, h0, h1, hcont, _⟩
  exfalso
  have hne_pi : ∀ a b : VisualBoundary ℝ, a ≠ b → angDist (0 : ℝ) a b = Real.pi := by
    intro a b hab
    rcases real_boundary_eq a with rfl | rfl <;> rcases real_boundary_eq b with rfl | rfl
    · exact absurd rfl hab
    · exact angDist_real_pos_neg
    · exact angDist_real_neg_pos
    · exact absurd rfl hab
  have hloc : ∀ t : Set.Icc (0 : ℝ) 1, ∃ δ : ℝ, 0 < δ ∧
      ∀ s : Set.Icc (0 : ℝ) 1, |s.1 - t.1| < δ → γ s = γ t := by
    intro t
    rcases hcont t Real.pi Real.pi_pos with ⟨δ, hδ, hBall⟩
    refine ⟨δ, hδ, fun s hs => ?_⟩
    by_contra hne_s
    have hlt := hBall s hs
    rw [hne_pi (γ s) (γ t) hne_s] at hlt
    exact lt_irrefl _ hlt
  set S : Set ℝ := { t : ℝ | ∃ ht : t ∈ Set.Icc (0 : ℝ) 1, ∀ s : Set.Icc (0 : ℝ) 1, s.1 ≤ t → γ s = ξ }
  have h0S : (0 : ℝ) ∈ S := ⟨left_mem_Icc.mpr zero_le_one, fun s hs => by
    have hs0 : s = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext (le_antisymm hs s.2.1)
    rw [hs0, h0]⟩
  have hS_bdd : BddAbove S := ⟨1, fun t ⟨ht, _⟩ => ht.2⟩
  set t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_csSup hS_bdd h0S, csSup_le ⟨0, h0S⟩ (fun t ⟨ht, _⟩ => ht.2)⟩
  rcases hloc ⟨t₀, ht₀_mem⟩ with ⟨δ, hδ, hBall⟩
  have hγt₀ : γ ⟨t₀, ht₀_mem⟩ = ξ := by
    rcases exists_lt_of_lt_csSup ⟨0, h0S⟩ (sub_lt_self t₀ hδ) with ⟨u, ⟨hu_icc, hu_eq⟩, hu_gt⟩
    have hlt_u : |u - t₀| < δ := by
      rw [abs_lt]
      exact ⟨by linarith, by linarith [le_csSup hS_bdd ⟨hu_icc, hu_eq⟩]⟩
    have h1' := hBall ⟨u, hu_icc⟩ hlt_u
    rw [hu_eq ⟨u, hu_icc⟩ le_rfl] at h1'
    exact h1'.symm
  by_cases ht1 : t₀ = 1
  · have hEq : (⟨t₀, ht₀_mem⟩ : Set.Icc (0 : ℝ) 1) = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext ht1
    rw [hEq, h1] at hγt₀
    exact hne hγt₀.symm
  · have ht_lt : t₀ < 1 := lt_of_le_of_ne ht₀_mem.2 ht1
    set t₁ : ℝ := min 1 (t₀ + δ / 2)
    have ht₁_gt : t₀ < t₁ := lt_min ht_lt (by linarith)
    have ht₁_icc : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht₀_mem.1], min_le_left _ _⟩
    have ht₁_S : t₁ ∈ S := by
      refine ⟨ht₁_icc, fun s hs => ?_⟩
      by_cases hst : s.1 < t₀
      · rcases exists_lt_of_lt_csSup ⟨0, h0S⟩ hst with ⟨u, ⟨_, hu_eq⟩, hu_gt⟩
        exact hu_eq s hu_gt.le
      · push_neg at hst
        have habs : |s.1 - t₀| < δ := by
          rw [abs_of_nonneg (by linarith)]
          linarith [min_le_right (1 : ℝ) (t₀ + δ / 2)]
        rw [hBall s habs, hγt₀]
    linarith [le_csSup hS_bdd ht₁_S]

/-- The infinite dihedral group `D_∞ = ℤ ⋊ (ℤ/2ℤ)` acting by isometries on `ℝ`. -/
@[ext]
structure InfDihedral where
  shift : ℤ
  flip : Bool
  deriving DecidableEq

def InfDihedral.mul (a b : InfDihedral) : InfDihedral :=
  ⟨a.shift + if a.flip then -b.shift else b.shift, xor a.flip b.flip⟩

def InfDihedral.inv (a : InfDihedral) : InfDihedral :=
  ⟨if a.flip then a.shift else -a.shift, a.flip⟩

instance : Mul InfDihedral := ⟨InfDihedral.mul⟩
instance : One InfDihedral := ⟨⟨0, false⟩⟩
instance : Inv InfDihedral := ⟨InfDihedral.inv⟩

instance : Group InfDihedral where
  mul_assoc a b c := by
    cases a with | mk k1 s1 => cases b with | mk k2 s2 => cases c with | mk k3 s3 =>
    cases s1 <;> cases s2 <;> cases s3 <;>
      ext <;> simp [HMul.hMul, Mul.mul, InfDihedral.mul] <;> omega
  one_mul a := by
    cases a with | mk k s => cases s <;>
      ext <;> simp [HMul.hMul, Mul.mul, OfNat.ofNat, One.one, InfDihedral.mul]
  mul_one a := by
    cases a with | mk k s => cases s <;>
      ext <;> simp [HMul.hMul, Mul.mul, OfNat.ofNat, One.one, InfDihedral.mul] <;> rfl
  inv_mul_cancel a := by
    cases a with | mk k s => cases s <;>
      ext <;> simp [HMul.hMul, Mul.mul, Inv.inv, OfNat.ofNat, One.one, InfDihedral.mul, InfDihedral.inv]

/-- Isometric action of `InfDihedral` on `ℝ`: `(k, s) • x = (±x) + k`. -/
def infDihedralIso (g : InfDihedral) : ℝ ≃ᵢ ℝ where
  toFun x := (if g.flip then -x else x) + (g.shift : ℝ)
  invFun x := if g.flip then (g.shift : ℝ) - x else x - (g.shift : ℝ)
  left_inv x := by cases g.flip <;> simp <;> ring
  right_inv x := by cases g.flip <;> simp <;> ring
  isometry_toFun := by
    intro x y
    cases g.flip <;> simp [edist_dist, Real.dist_eq]

def infDihedralAct : InfDihedral →* (ℝ ≃ᵢ ℝ) where
  toFun := infDihedralIso
  map_one' := by
    ext x
    change (if false then -x else x) + ((0 : ℤ) : ℝ) = x
    simp
  map_mul' a b := by
    ext x
    change infDihedralIso (InfDihedral.mul a b) x = infDihedralIso a (infDihedralIso b x)
    cases a with | mk k1 s1 => cases b with | mk k2 s2 =>
    cases s1 <;> cases s2 <;> simp [infDihedralIso, InfDihedral.mul] <;> ring

/-- Uniform symmetric probability measure on the 3 generators `{(1, false), (-1, false), (0, true)}`. -/
noncomputable def infDihedralProb : SymmetricFinSuppGenProb InfDihedral where
  prob g := if g ∈ ({⟨1, false⟩, ⟨-1, false⟩, ⟨0, true⟩} : Finset InfDihedral) then (1 / 3 : ℝ) else 0
  support := {⟨1, false⟩, ⟨-1, false⟩, ⟨0, true⟩}
  prob_nonneg g := by split_ifs <;> norm_num
  mem_support_iff g := by split_ifs with h <;> simp [h] <;> norm_num
  sum_eq_one := by
    have h1 : (⟨1, false⟩ : InfDihedral) ≠ ⟨-1, false⟩ := by decide
    have h2 : (⟨1, false⟩ : InfDihedral) ≠ ⟨0, true⟩ := by decide
    have h3 : (⟨-1, false⟩ : InfDihedral) ≠ ⟨0, true⟩ := by decide
    simp [Finset.sum_insert, h1, h2, h3]
    norm_num
  symm g := by
    by_cases h1 : g = ⟨1, false⟩
    · subst h1; simp [Inv.inv, InfDihedral.inv]
    by_cases h2 : g = ⟨-1, false⟩
    · subst h2; simp [Inv.inv, InfDihedral.inv]
    by_cases h3 : g = ⟨0, true⟩
    · subst h3; simp [Inv.inv, InfDihedral.inv]
    have hinv : g⁻¹ ∉ ({⟨1, false⟩, ⟨-1, false⟩, ⟨0, true⟩} : Finset InfDihedral) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => h2 ?_, fun h => h1 ?_, fun h => h3 ?_⟩
      · rw [← inv_inv g, h]; rfl
      · rw [← inv_inv g, h]; rfl
      · rw [← inv_inv g, h]; rfl
    have hg : g ∉ ({⟨1, false⟩, ⟨-1, false⟩, ⟨0, true⟩} : Finset InfDihedral) := by
      simp [h1, h2, h3]
    simp [hg, hinv]
  generates := by
    rw [eq_top_iff]
    intro g _
    have hgen1 : (⟨1, false⟩ : InfDihedral) ∈
        Subgroup.closure (({⟨1, false⟩, ⟨-1, false⟩, ⟨0, true⟩} : Finset InfDihedral) : Set InfDihedral) :=
      Subgroup.subset_closure (Finset.mem_coe.mpr (by simp))
    have hgenf : (⟨0, true⟩ : InfDihedral) ∈
        Subgroup.closure (({⟨1, false⟩, ⟨-1, false⟩, ⟨0, true⟩} : Finset InfDihedral) : Set InfDihedral) :=
      Subgroup.subset_closure (Finset.mem_coe.mpr (by simp))
    have hpow : ∀ n : ℤ, (⟨n, false⟩ : InfDihedral) ∈
        Subgroup.closure (({⟨1, false⟩, ⟨-1, false⟩, ⟨0, true⟩} : Finset InfDihedral) : Set InfDihedral) := by
      intro n
      have hEq : (⟨1, false⟩ : InfDihedral) ^ n = ⟨n, false⟩ := by
        induction n using Int.induction_on with
        | zero => rfl
        | succ k ih =>
          rw [zpow_add_one, ih]
          simp [HMul.hMul, Mul.mul, InfDihedral.mul]
        | pred k ih =>
          rw [zpow_sub_one, ih]
          simp [HMul.hMul, Mul.mul, InfDihedral.mul, Inv.inv, InfDihedral.inv]
          omega
      rw [← hEq]
      exact Subgroup.zpow_mem _ hgen1 n
    cases g with | mk k s =>
    cases s
    · exact hpow k
    · have : (⟨k, true⟩ : InfDihedral) = ⟨k, false⟩ * ⟨0, true⟩ := by
        simp [HMul.hMul, Mul.mul, InfDihedral.mul]
      rw [this]
      exact Subgroup.mul_mem _ (hpow k) hgenf

/-- Joint consistency theorem: `ℝ` with `D_∞` satisfies the carrier, finite Tits dimension,
no-fixed-point, BH99 Tits CAT(1), and MCF26 Jung center inputs simultaneously (zero custom axioms). -/
theorem consistency_witness_theorem_1_2 :
    IsMinimalCarrier infDihedralAct (Set.univ : Set ℝ) ∧
    HasFiniteGeomTitsDim (0 : ℝ) (Set.univ : Set ℝ) ∧
    (∀ ξ ∈ idealBoundary (Set.univ : Set ℝ), ∃ h : InfDihedral,
      isoActBoundary (infDihedralAct h) ξ ≠ ξ) ∧
    BH99TitsCAT1Input (0 : ℝ) ∧
    MCF26JungCenterInput (0 : ℝ) (Set.univ : Set ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- IsMinimalCarrier
    refine ⟨⟨0, trivial⟩, isClosed_univ, fun _ _ _ _ _ _ _ _ => trivial, fun _ _ _ => trivial, ?_⟩
    intro W _ ⟨x₀, hx₀⟩ _ hWconv hWinv
    ext y
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    set k : ℤ := ⌊y - x₀⌋
    have hk1 : x₀ + (k : ℝ) ≤ y := by linarith [Int.floor_le (y - x₀)]
    have hk2 : y ≤ x₀ + ((k + 1 : ℤ) : ℝ) := by
      push_cast; linarith [Int.lt_floor_add_one (y - x₀)]
    have ha : x₀ + (k : ℝ) ∈ W := by
      simpa [infDihedralAct, infDihedralIso] using hWinv ⟨k, false⟩ x₀ hx₀
    have hb : x₀ + ((k + 1 : ℤ) : ℝ) ∈ W := by
      simpa [infDihedralAct, infDihedralIso] using hWinv ⟨k + 1, false⟩ x₀ hx₀
    set t : ℝ := y - (x₀ + (k : ℝ))
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t ≤ 1 := by push_cast at hk2; linarith
    refine hWconv (x₀ + k) ha (x₀ + (k + 1 : ℤ)) hb t ⟨ht0, ht1⟩ y ?_
    intro z
    simp only [Real.dist_eq]
    have hdiff : x₀ + (k : ℝ) - (x₀ + ((k + 1 : ℤ) : ℝ)) = -1 := by push_cast; ring
    have hzy : z - y = (1 - t) * (z - (x₀ + (k : ℝ))) + t * (z - (x₀ + ((k + 1 : ℤ) : ℝ))) := by
      push_cast; dsimp [t]; ring
    rw [hdiff, abs_neg, abs_one]
    nlinarith [sq_abs (z - y), sq_abs (z - (x₀ + (k : ℝ))), sq_abs (z - (x₀ + ((k + 1 : ℤ) : ℝ))),
      sq_nonneg ((z - (x₀ + (k : ℝ))) - (z - (x₀ + ((k + 1 : ℤ) : ℝ))))]
  · -- HasFiniteGeomTitsDim (D = 0, discrete 2-point boundary)
    refine ⟨0, fun Q _ _ m U hU hcov => ?_⟩
    have hopen_sing : ∀ ξ : VisualBoundary ℝ, @IsOpen _ (titsTopology (0 : ℝ)) {ξ} := by
      intro ξ
      refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨ξ, 1, one_pos, ?_⟩
      ext η
      simp only [mem_singleton_iff, mem_setOf_eq]
      constructor
      · intro h; subst h; rw [titsDist_real_self]; exact ENNReal.ofReal_pos.mpr one_pos
      · intro h
        by_contra hne
        rw [titsDist_real_ne (Ne.symm hne)] at h
        exact not_lt_of_ge le_top h
    letI : TopologicalSpace (VisualBoundary ℝ) := titsTopology (0 : ℝ)
    by_cases hQne : Q.Nonempty
    · rcases hQne with ⟨q0, hq0⟩
      rcases hcov ⟨q0, hq0⟩ with ⟨i0, _⟩
      refine ⟨2, fun j => if j = 0 then {q : Q | q.1 = posInf} else {q : Q | q.1 = negInf}, ?_, ?_, ?_, ?_⟩
      · intro j
        fin_cases j
        · exact (hopen_sing posInf).preimage continuous_subtype_val
        · exact (hopen_sing negInf).preimage continuous_subtype_val
      · intro ⟨q, _⟩
        rcases real_boundary_eq q with hq | hq
        · exact ⟨0, by simp [hq]⟩
        · exact ⟨1, by simp [hq]⟩
      · intro j
        fin_cases j
        · by_cases hp : posInf ∈ Q
          · rcases hcov ⟨posInf, hp⟩ with ⟨i, hi⟩
            exact ⟨i, fun ⟨q, hq⟩ h => by simp at h; subst h; exact hi⟩
          · exact ⟨i0, fun ⟨q, hq⟩ h => by simp at h; subst h; exact absurd hq hp⟩
        · by_cases hn : negInf ∈ Q
          · rcases hcov ⟨negInf, hn⟩ with ⟨i, hi⟩
            exact ⟨i, fun ⟨q, hq⟩ h => by simp at h; subst h; exact hi⟩
          · exact ⟨i0, fun ⟨q, hq⟩ h => by simp at h; subst h; exact absurd hq hn⟩
      · intro ⟨q, hqmem⟩
        rcases real_boundary_eq q with hq | hq
        · have : (Finset.univ.filter (fun j : Fin 2 => (⟨q, hqmem⟩ : Q) ∈
              if j = 0 then {x : Q | x.1 = posInf} else {x : Q | x.1 = negInf})) ⊆ {0} := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hj ⊢
            fin_cases j
            · rfl
            · exfalso; simp [hq] at hj; exact posInf_ne_negInf hj
          exact (Finset.card_le_card this).trans (by simp)
        · have : (Finset.univ.filter (fun j : Fin 2 => (⟨q, hqmem⟩ : Q) ∈
              if j = 0 then {x : Q | x.1 = posInf} else {x : Q | x.1 = negInf})) ⊆ {1} := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hj ⊢
            fin_cases j
            · exfalso; simp [hq] at hj; exact posInf_ne_negInf hj.symm
            · rfl
          exact (Finset.card_le_card this).trans (by simp)
    · refine ⟨0, Fin.elim0, fun j => Fin.elim0 j, fun ⟨q, hq⟩ => absurd ⟨q, hq⟩ hQne,
        fun j => Fin.elim0 j, fun ⟨q, hq⟩ => absurd ⟨q, hq⟩ hQne⟩
  · -- No fixed point in idealBoundary univ
    intro ξ _
    refine ⟨⟨0, true⟩, ?_⟩
    rcases real_boundary_eq ξ with hξ | hξ
    · rw [hξ]
      have hact : isoActBoundary (infDihedralAct ⟨0, true⟩) posInf = negInf :=
        Quotient.sound ⟨0, fun t _ => by
          simp [GeodesicRay.mapIso, infDihedralAct, infDihedralIso, posRay, negRay]⟩
      rw [hact]
      exact posInf_ne_negInf.symm
    · rw [hξ]
      have hact : isoActBoundary (infDihedralAct ⟨0, true⟩) negInf = posInf :=
        Quotient.sound ⟨0, fun t _ => by
          simp [GeodesicRay.mapIso, infDihedralAct, infDihedralIso, posRay, negRay]⟩
      rw [hact]
      exact posInf_ne_negInf
  · -- BH99TitsCAT1Input on ℝ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ξ η ζ
      rcases real_boundary_eq ξ with rfl | rfl <;>
      rcases real_boundary_eq η with rfl | rfl <;>
      rcases real_boundary_eq ζ with rfl | rfl <;>
      simp [angDist_real_self, angDist_real_pos_neg, angDist_real_neg_pos] <;>
      linarith [Real.pi_pos]
    · intro ξ η hlt
      rcases real_boundary_eq ξ with rfl | rfl <;>
      rcases real_boundary_eq η with rfl | rfl
      · simp [angDist_real_self, titsDist_real_self]
      · rw [angDist_real_pos_neg] at hlt; exact absurd hlt (lt_irrefl _)
      · rw [angDist_real_neg_pos] at hlt; exact absurd hlt (lt_irrefl _)
      · simp [angDist_real_self, titsDist_real_self]
    · intro ξ η hlt γ₁ γ₂ h10 _ _ h20 _ _ t ht
      have hEq : ξ = η := by
        by_contra hne
        rw [titsDist_real_ne hne] at hlt
        exact not_lt_of_ge le_top hlt
      subst hEq
      rw [titsDist_real_self] at ht
      simp only [ENNReal.toReal_zero, mem_Icc] at ht
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      rw [ht0, h10, h20]
    · intro C _ _ ξ hξ η hη hlt
      have hEq : ξ = η := by
        by_contra hne
        rw [titsDist_real_ne hne] at hlt
        exact not_lt_of_ge le_top hlt
      subst hEq
      refine ⟨fun _ => ξ, rfl, rfl, fun _ _ => hξ, fun s hs t ht => ?_⟩
      rw [titsDist_real_self] at hs ht ⊢
      simp only [ENNReal.toReal_zero, mem_Icc] at hs ht
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      simp [hs0, ht0]
    · intro η ξ hξ ζ hζ hlt
      have hEq : ξ = ζ := by
        by_contra hne
        rw [titsDist_real_ne hne] at hlt
        exact not_lt_of_ge le_top hlt
      subst hEq
      refine ⟨fun _ => ξ, rfl, rfl, fun _ _ => hξ, fun s hs t ht => ?_⟩
      rw [titsDist_real_self] at hs ht ⊢
      simp only [ENNReal.toReal_zero, mem_Icc] at hs ht
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      simp [hs0, ht0]
    · intro u _ hcauchy
      rcases hcauchy 1 one_pos with ⟨N, hN⟩
      refine ⟨u N, trivial, fun ε hε => ⟨N, fun n hn => ?_⟩⟩
      have hlt := hN n hn N le_rfl
      have hEq : u n = u N := by
        by_contra hne
        rw [titsDist_real_ne hne] at hlt
        exact not_lt_of_ge le_top hlt
      rw [hEq, titsDist_real_self]
      exact ENNReal.ofReal_pos.mpr hε
    · intro u z htits
      rcases htits 1 one_pos with ⟨N, hN⟩
      have hev : ∀ᶠ (n : ℕ) in atTop, u n = z := by
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        by_contra hne
        have hlt := hN n hn
        rw [titsDist_real_ne hne] at hlt
        exact not_lt_of_ge le_top hlt
      letI : TopologicalSpace (VisualBoundary ℝ) := visualBoundaryTopology (0 : ℝ)
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  · -- MCF26JungCenterInput on ℝ
    refine ⟨fun _ _ _ Zstar ⟨z0, hz0⟩ _ _ _ hdiam => ?_⟩
    have hsing : ∀ z ∈ Zstar, z = z0 := by
      intro z hz
      by_contra hne
      have hle := hdiam z hz z0 hz0
      rw [titsDist_real_ne hne] at hle
      exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)
    refine ⟨z0, ⟨hz0, fun x hx r hr z hz => ?_⟩, ?_⟩
    · rw [hsing z hz]
      rw [hsing x hx] at hr
      exact hr z0 hz0
    intro c ⟨hc, _⟩
    exact hsing c hc

end CatZeroRigidity.Consistency12
