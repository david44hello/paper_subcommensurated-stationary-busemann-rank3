-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CatZeroRigidity.Defs.Rank3
public import CatZeroRigidity.Proofs.Theorem12Core
public import CatZeroRigidity.Proofs.RandomWalk
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Tendsto
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Proof of Theorem 1.3(1), Theorem 1.3(2), Theorem 1.3(3)(b) (Prop 4.2), and Theorem 1.3(3)(c) (Prop 4.3)

Proves from Lean's three standard axioms only (using `Theorem12Core.lean`, `RandomWalk.lean`,
`Busemann.lean`, `MinimalCarrier.lean`, and `Boundary.lean`):
- `theorem_1_3_part1_proved`: Compact antipodal-set strong Tits alternative in flat rank `≤ 3`.
- `theorem_1_3_part2_proved`: Elimination of Branch (I) (`K₀ = ∅`) and attained strict global
  angular circumradius gap `ρ_S > π / 2` in `C` (decoupled from any carrier `V`).
- `theorem_1_3_part3b_proved` (Proposition 4.2 + Theorem 1.3(3)(b)): Exact drift
  `(P_μ F_ν)(x) = F_ν(x) + ℓ_μ`, asymptotic slope formula `lim_{t → ∞} F_ν(r_{o,η}(t))/t = s_ν(η)`,
  uniformly positive slope `δ = min_{η ∈ ∂V} s_ν(η) > 0`, properness of `F_ν`, and exact compact
  convex minimum locus (deriving `K₀ = ∅` internally from `theorem_1_3_part2_proved`!).
- `theorem_1_3_part3c_proved` (Proposition 4.3 + Theorem 1.3(3)(c)): Exact sublevel boundary
  `Z(ξ, ζ)` (with basepoint independence, symmetry, and `H`-equivariance), nonattainment of
  infimum, and unique canonical `H`-equivariant center `c(ξ, ζ) ∈ Z*(ξ, ζ)` with
  `∠_T(c, ξ) = ∠_T(c, ζ) = π / 2`.
-/

@[expose] public section

namespace CatZeroRigidity

open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators Classical

/-! ### Core/Bridge adapter lemmas (to be discharged using `Defs/Core.lean` and `Proofs/Bridge.lean`) -/

private lemma isAmenable_of_comm {A : Type*} [inst : Group A]
    (hcomm : ∀ x y : A, x * y = y * x) : IsAmenable A := by
  letI : CommGroup A := { inst with mul_comm := hcomm }
  let box : Finset A → ℕ → (A → ℝ) → ℝ := fun F N f =>
    (∑ c : F → Fin (N + 1), f (∏ x : F, x.1 ^ (c x).1)) / (((N + 1 : ℕ) : ℝ) ^ F.card)
  have hden_pos : ∀ (F : Finset A) (N : ℕ), (0 : ℝ) < (((N + 1 : ℕ) : ℝ) ^ F.card) :=
    fun F N => pow_pos (Nat.cast_pos.mpr (Nat.succ_pos N)) F.card
  have hcard : ∀ (F : Finset A) (N : ℕ),
      (Fintype.card (F → Fin (N + 1)) : ℝ) = ((N + 1 : ℕ) : ℝ) ^ F.card := fun F N => by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow]
  have hbox_one : ∀ (F : Finset A) (N : ℕ), box F N (fun _ => 1) = 1 := fun F N => by
    simp only [box, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
    exact div_self (hden_pos F N).ne'
  have hbox_nonneg : ∀ (F : Finset A) (N : ℕ) (f : A → ℝ), (∀ a, 0 ≤ f a) → 0 ≤ box F N f :=
    fun F N f hf => div_nonneg (Finset.sum_nonneg fun _ _ => hf _) (hden_pos F N).le
  have hbox_lin : ∀ (F : Finset A) (N : ℕ) (α β : ℝ) (f₁ f₂ : A → ℝ),
      box F N (fun a => α * f₁ a + β * f₂ a) = α * box F N f₁ + β * box F N f₂ := by
    intro F N α β f₁ f₂
    simp only [box, Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
  have hbox_bound : ∀ (F : Finset A) (N : ℕ) (f : A → ℝ) (C : ℝ), (∀ a, |f a| ≤ C) →
      box F N f ∈ Set.Icc (-C) C := by
    intro F N f C hC
    have hpos := hden_pos F N
    have hsum_le : ∑ c : F → Fin (N + 1), f (∏ x : F, x.1 ^ (c x).1) ≤
        (((N + 1 : ℕ) : ℝ) ^ F.card) * C := by
      calc ∑ c : F → Fin (N + 1), f (∏ x : F, x.1 ^ (c x).1)
          ≤ ∑ _c : F → Fin (N + 1), C := Finset.sum_le_sum fun _ _ => (abs_le.mp (hC _)).2
        _ = (((N + 1 : ℕ) : ℝ) ^ F.card) * C := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    have hsum_ge : -((((N + 1 : ℕ) : ℝ) ^ F.card) * C) ≤
        ∑ c : F → Fin (N + 1), f (∏ x : F, x.1 ^ (c x).1) := by
      calc -((((N + 1 : ℕ) : ℝ) ^ F.card) * C)
          = ∑ _c : F → Fin (N + 1), (-C) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
        _ ≤ ∑ c : F → Fin (N + 1), f (∏ x : F, x.1 ^ (c x).1) :=
            Finset.sum_le_sum fun _ _ => (abs_le.mp (hC _)).1
    exact ⟨(le_div_iff₀ hpos).mpr (by linarith), (div_le_iff₀ hpos).mpr (by linarith)⟩
  have hbox_shift : ∀ (F : Finset A) (N : ℕ) (s : A), s ∈ F →
      ∀ (f : A → ℝ) (C : ℝ), (∀ a, |f a| ≤ C) →
        |box F N (fun a => f (s * a)) - box F N f| ≤ (2 * C) / ((N + 1 : ℕ) : ℝ) := by
    intro F N s hs f C hC
    let s₀ : F := ⟨s, hs⟩
    let shift (c : F → Fin (N + 1)) : F → Fin (N + 1) :=
      Function.update c s₀ ⟨((c s₀).1 + 1) % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩
    let unshift (c : F → Fin (N + 1)) : F → Fin (N + 1) :=
      Function.update c s₀ ⟨((c s₀).1 + N) % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩
    have hmod1 : ∀ k : ℕ, k < N + 1 → ((k + 1) % (N + 1) + N) % (N + 1) = k := by
      intro k hk
      by_cases hlt : k < N
      · rw [Nat.mod_eq_of_lt (by omega : k + 1 < N + 1)]
        have heq : k + 1 + N = k + (N + 1) := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      · have hkN : k = N := by omega
        rw [hkN, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self N)]
    have hmod2 : ∀ k : ℕ, k < N + 1 → ((k + N) % (N + 1) + 1) % (N + 1) = k := by
      intro k hk
      by_cases h0 : k = 0
      · subst h0
        rw [zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self N), Nat.mod_self]
      · have heq : k + N = (k - 1) + (N + 1) := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k - 1 < N + 1)]
        have heq2 : k - 1 + 1 = k := by omega
        rw [heq2, Nat.mod_eq_of_lt hk]
    have hunshift_shift : ∀ c : F → Fin (N + 1), unshift (shift c) = c := by
      intro c
      funext x
      apply Fin.ext
      by_cases hx : x = s₀
      · subst hx
        simp only [unshift, shift, Function.update, dif_pos rfl]
        exact hmod1 (c s₀).1 (c s₀).2
      · simp [unshift, shift, Function.update, hx]
    have hshift_unshift : ∀ c : F → Fin (N + 1), shift (unshift c) = c := by
      intro c
      funext x
      apply Fin.ext
      by_cases hx : x = s₀
      · subst hx
        simp only [unshift, shift, Function.update, dif_pos rfl]
        exact hmod2 (c s₀).1 (c s₀).2
      · simp [unshift, shift, Function.update, hx]
    have hsum_eq : ∑ c : F → Fin (N + 1), f (∏ x : F, x.1 ^ (c x).1) =
        ∑ c : F → Fin (N + 1), f (∏ x : F, x.1 ^ (shift c x).1) :=
      (Finset.sum_bij (fun c _ => shift c) (fun _ _ => Finset.mem_univ _)
        (fun c₁ _ c₂ _ heq => by
          have h := congrArg unshift heq
          rwa [hunshift_shift, hunshift_shift] at h)
        (fun c _ => ⟨unshift c, Finset.mem_univ _, hshift_unshift c⟩)
        (fun _ _ => rfl)).symm
    let B : Finset (F → Fin (N + 1)) :=
      Finset.univ.filter (fun c : F → Fin (N + 1) => (c s₀).1 = N)
    have hbi : ∀ k : Fin (N + 1),
        (Finset.univ.filter (fun c : F → Fin (N + 1) => c s₀ = k)).card = B.card := fun k => by
      refine Finset.card_bij (fun c _ => Function.update c s₀ ⟨N, Nat.lt_succ_self N⟩) ?_ ?_ ?_
      · intro c _
        simp [B, Function.update]
      · intro c₁ hc₁ c₂ hc₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
        funext x
        by_cases hx : x = s₀
        · subst hx; rw [hc₁, hc₂]
        · have := congrFun heq x
          simpa [Function.update, hx] using this
      · intro c hc
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        refine ⟨Function.update c s₀ k, by simp [Function.update], ?_⟩
        funext x
        by_cases hx : x = s₀
        · subst hx
          apply Fin.ext
          simp [Function.update, hc]
        · simp [Function.update, hx]
    have hfiber : (N + 1) * B.card = Fintype.card (F → Fin (N + 1)) := by
      calc (N + 1) * B.card
          = ∑ _k : Fin (N + 1), B.card := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ = ∑ k : Fin (N + 1), (Finset.univ.filter (fun c : F → Fin (N + 1) => c s₀ = k)).card :=
            Finset.sum_congr rfl fun k _ => (hbi k).symm
        _ = (Finset.univ.biUnion fun k : Fin (N + 1) =>
              Finset.univ.filter (fun c : F → Fin (N + 1) => c s₀ = k)).card := by
            rw [Finset.card_biUnion]
            intro i _ j _ hij
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro c hci hcj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hci hcj
            exact hij (hci.symm.trans hcj)
        _ = Fintype.card (F → Fin (N + 1)) := by
            rw [← Finset.card_univ]
            congr 1
            ext c
            simp
    have hterm_le : ∀ c : F → Fin (N + 1),
        |f (s * ∏ x : F, x.1 ^ (c x).1) - f (∏ x : F, x.1 ^ (shift c x).1)| ≤
          if (c s₀).1 = N then 2 * C else 0 := by
      intro c
      by_cases hcN : (c s₀).1 = N
      · rw [if_pos hcN]
        have h1 := abs_le.mp (hC (s * ∏ x : F, x.1 ^ (c x).1))
        have h2 := abs_le.mp (hC (∏ x : F, x.1 ^ (shift c x).1))
        rw [abs_le]
        constructor <;> linarith
      · rw [if_neg hcN]
        have hlt : (c s₀).1 < N := by have := (c s₀).2; omega
        have hprod_shift : ∏ x : F, x.1 ^ (shift c x).1 = s * ∏ x : F, x.1 ^ (c x).1 := by
          rw [← Finset.mul_prod_erase Finset.univ (fun x : F => x.1 ^ (shift c x).1) (Finset.mem_univ s₀)]
          rw [← Finset.mul_prod_erase Finset.univ (fun x : F => x.1 ^ (c x).1) (Finset.mem_univ s₀)]
          have hrest : ∏ x ∈ Finset.univ.erase s₀, x.1 ^ (shift c x).1 =
              ∏ x ∈ Finset.univ.erase s₀, x.1 ^ (c x).1 := by
            refine Finset.prod_congr rfl fun x hx => ?_
            have hne : x ≠ s₀ := (Finset.mem_erase.mp hx).1
            simp [shift, Function.update, hne]
          rw [hrest, ← mul_assoc]
          congr 1
          have hval : (shift c s₀).1 = (c s₀).1 + 1 := by
            simp only [shift, Function.update, dif_pos rfl]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hval, pow_succ, mul_comm]
        rw [hprod_shift, sub_self, abs_zero]
    have hsum_ite : ∑ c : F → Fin (N + 1), (if (c s₀).1 = N then (2 * C : ℝ) else 0) =
        (B.card : ℝ) * (2 * C) := by
      rw [← Finset.sum_filter]
      change ∑ _c ∈ B, (2 * C : ℝ) = (B.card : ℝ) * (2 * C)
      rw [Finset.sum_const, nsmul_eq_mul]
    have hsum_abs : |∑ c : F → Fin (N + 1),
        (f (s * ∏ x : F, x.1 ^ (c x).1) - f (∏ x : F, x.1 ^ (shift c x).1))| ≤
        (B.card : ℝ) * (2 * C) := by
      rw [abs_le]
      constructor
      · have h1 : -(∑ c : F → Fin (N + 1), (if (c s₀).1 = N then (2 * C : ℝ) else 0)) ≤
            ∑ c : F → Fin (N + 1),
              (f (s * ∏ x : F, x.1 ^ (c x).1) - f (∏ x : F, x.1 ^ (shift c x).1)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun c _ => ?_
          have h := (abs_le.mp (hterm_le c)).1
          linarith
        linarith
      · have h2 : ∑ c : F → Fin (N + 1),
              (f (s * ∏ x : F, x.1 ^ (c x).1) - f (∏ x : F, x.1 ^ (shift c x).1)) ≤
            ∑ c : F → Fin (N + 1), (if (c s₀).1 = N then (2 * C : ℝ) else 0) :=
          Finset.sum_le_sum fun c _ => (abs_le.mp (hterm_le c)).2
        linarith
    have hcard_eq : ((N + 1 : ℕ) : ℝ) * (B.card : ℝ) = ((N + 1 : ℕ) : ℝ) ^ F.card := by
      rw [← hcard F N, ← Nat.cast_mul, hfiber]
    have hdiff : box F N (fun a => f (s * a)) - box F N f =
        (∑ c : F → Fin (N + 1),
          (f (s * ∏ x : F, x.1 ^ (c x).1) - f (∏ x : F, x.1 ^ (shift c x).1))) /
          (((N + 1 : ℕ) : ℝ) ^ F.card) := by
      simp only [box]
      rw [hsum_eq, ← sub_div, ← Finset.sum_sub_distrib]
    rw [hdiff, abs_div, abs_of_pos (hden_pos F N)]
    calc |∑ c : F → Fin (N + 1),
            (f (s * ∏ x : F, x.1 ^ (c x).1) - f (∏ x : F, x.1 ^ (shift c x).1))| /
            (((N + 1 : ℕ) : ℝ) ^ F.card)
        ≤ ((B.card : ℝ) * (2 * C)) / (((N + 1 : ℕ) : ℝ) ^ F.card) :=
          div_le_div_of_nonneg_right hsum_abs (hden_pos F N).le
      _ = ((B.card : ℝ) * (2 * C)) / (((N + 1 : ℕ) : ℝ) * (B.card : ℝ)) := by rw [hcard_eq]
      _ = (2 * C) / ((N + 1 : ℕ) : ℝ) := by
          have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
          have hB_pos : (0 : ℝ) < (B.card : ℝ) := by
            have hprod_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) * (B.card : ℝ) := by
              rw [hcard_eq]; exact hden_pos F N
            nlinarith
          rw [mul_comm ((N + 1 : ℕ) : ℝ) (B.card : ℝ), mul_div_mul_left _ _ hB_pos.ne']
  let F0 : Filter (Finset A × ℕ) := (atTop : Filter (Finset A)) ×ˢ (atTop : Filter ℕ)
  let U : Ultrafilter (Finset A × ℕ) := Ultrafilter.of F0
  have hU_le : (U : Filter (Finset A × ℕ)) ≤ F0 := Ultrafilter.of_le F0
  let m : (A → ℝ) → ℝ := fun f =>
    Filter.limUnder (U : Filter (Finset A × ℕ)) (fun p => box p.1 p.2 f)
  have hm_tendsto : ∀ (f : A → ℝ), (∃ C, ∀ a, |f a| ≤ C) →
      Tendsto (fun p : Finset A × ℕ => box p.1 p.2 f) (U : Filter (Finset A × ℕ)) (𝓝 (m f)) := by
    rintro f ⟨C, hC⟩
    have hmem : (U.map (fun p : Finset A × ℕ => box p.1 p.2 f) : Filter ℝ) ≤ 𝓟 (Set.Icc (-C) C) := by
      rw [Ultrafilter.coe_map]
      exact Filter.tendsto_principal.mpr (Filter.Eventually.of_forall fun p => hbox_bound p.1 p.2 f C hC)
    obtain ⟨L, _, hL⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc
      (U.map (fun p : Finset A × ℕ => box p.1 p.2 f)) hmem
    rw [Ultrafilter.coe_map] at hL
    have htend : Tendsto (fun p : Finset A × ℕ => box p.1 p.2 f) (U : Filter (Finset A × ℕ)) (𝓝 L) := hL
    have heq : m f = L := htend.limUnder_eq
    rwa [heq]
  refine ⟨m, ?_, ?_, ?_, ?_⟩
  · intro f hf hbdd
    exact ge_of_tendsto (hm_tendsto f hbdd)
      (Filter.Eventually.of_forall fun p => hbox_nonneg p.1 p.2 f hf)
  · have hconst : (fun p : Finset A × ℕ => box p.1 p.2 (fun _ => 1)) = fun _ => (1 : ℝ) := by
      ext p; exact hbox_one p.1 p.2
    change Filter.limUnder (U : Filter (Finset A × ℕ)) (fun p => box p.1 p.2 (fun _ => 1)) = 1
    rw [hconst]
    exact tendsto_const_nhds.limUnder_eq
  · intro a b f₁ f₂ ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
    have h1 := hm_tendsto f₁ ⟨C₁, hC₁⟩
    have h2 := hm_tendsto f₂ ⟨C₂, hC₂⟩
    have hcomb : Tendsto (fun p : Finset A × ℕ => box p.1 p.2 (fun g => a * f₁ g + b * f₂ g))
        (U : Filter (Finset A × ℕ)) (𝓝 (a * m f₁ + b * m f₂)) := by
      have h := (h1.const_mul a).add (h2.const_mul b)
      exact h.congr fun p => (hbox_lin p.1 p.2 a b f₁ f₂).symm
    exact hcomb.limUnder_eq
  · intro s f ⟨C, hC⟩
    have h1 := hm_tendsto f ⟨C, hC⟩
    have h2 := hm_tendsto (fun a => f (s * a)) ⟨C, fun a => hC (s * a)⟩
    have habs_le : ∀ ε : ℝ, 0 < ε → |m (fun a => f (s * a)) - m f| ≤ ε := by
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * C / ε)
      have hF : ∀ᶠ F : Finset A in (atTop : Filter (Finset A)), s ∈ F :=
        Filter.eventually_atTop.mpr ⟨{s}, fun F hF => hF (Finset.mem_singleton_self s)⟩
      have hN : ∀ᶠ N : ℕ in (atTop : Filter ℕ), N₀ ≤ N := Filter.eventually_ge_atTop N₀
      have hmem : ({F : Finset A | s ∈ F} ×ˢ {N : ℕ | N₀ ≤ N}) ∈ F0 :=
        Filter.prod_mem_prod hF hN
      have hev' : ∀ᶠ p : Finset A × ℕ in (U : Filter (Finset A × ℕ)), s ∈ p.1 ∧ N₀ ≤ p.2 :=
        hU_le hmem
      have hev : ∀ᶠ p : Finset A × ℕ in (U : Filter (Finset A × ℕ)),
          |box p.1 p.2 (fun a => f (s * a)) - box p.1 p.2 f| ≤ ε := by
        refine hev'.mono fun p ⟨hsF, hNp⟩ => ?_
        have hle := hbox_shift p.1 p.2 s hsF f C hC
        have hN_pos : (0 : ℝ) < ((p.2 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos p.2)
        have hN_gt : 2 * C / ε < ((p.2 + 1 : ℕ) : ℝ) := by
          have hle1 : (N₀ : ℝ) ≤ (p.2 : ℝ) := Nat.cast_le.mpr hNp
          rw [Nat.cast_succ]
          linarith
        have hdiv : 2 * C / ((p.2 + 1 : ℕ) : ℝ) ≤ ε := by
          rw [div_le_iff₀ hN_pos]
          have hmul := (div_lt_iff₀ hε).mp hN_gt
          linarith
        exact hle.trans hdiv
      exact le_of_tendsto ((continuous_abs.continuousAt.tendsto).comp (h2.sub h1)) hev
    by_contra hne
    have hpos : 0 < |m (fun a => f (s * a)) - m f| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have h := habs_le (|m (fun a => f (s * a)) - m f| / 2) (half_pos hpos)
    linarith

private lemma isAmenable_of_finiteIndex {G : Type*} [Group G] (A : Subgroup G)
    (hfin : A.FiniteIndex) (hA : IsAmenable A) : IsAmenable G := by
  haveI : A.FiniteIndex := hfin
  haveI : Finite (G ⧸ A) := inferInstance
  haveI : Fintype (G ⧸ A) := Fintype.ofFinite (G ⧸ A)
  haveI : Nonempty (G ⧸ A) := ⟨QuotientGroup.mk 1⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card (G ⧸ A) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨mA, hmA_nn, hmA_one, hmA_lin, hmA_inv⟩ := hA
  let m : (G → ℝ) → ℝ := fun f =>
    (∑ q : G ⧸ A, mA (fun a : A => f (Quotient.out q * a.1))) / (Fintype.card (G ⧸ A) : ℝ)
  refine ⟨m, ?_, ?_, ?_, ?_⟩
  · intro f hf ⟨C, hC⟩
    exact div_nonneg
      (Finset.sum_nonneg fun q _ => hmA_nn _ (fun a => hf _) ⟨C, fun a => hC _⟩)
      hcard_pos.le
  · simp only [m, hmA_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self hcard_pos.ne'
  · intro a b f₁ f₂ ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
    have hterm : ∀ q : G ⧸ A,
        mA (fun x : A => a * f₁ (Quotient.out q * x.1) + b * f₂ (Quotient.out q * x.1)) =
          a * mA (fun x : A => f₁ (Quotient.out q * x.1)) +
            b * mA (fun x : A => f₂ (Quotient.out q * x.1)) :=
      fun q => hmA_lin a b (fun x : A => f₁ (Quotient.out q * x.1))
        (fun x : A => f₂ (Quotient.out q * x.1)) ⟨C₁, fun x => hC₁ _⟩ ⟨C₂, fun x => hC₂ _⟩
    simp only [m, hterm, Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
  · intro g₀ f ⟨C, hC⟩
    let act (g : G) (q : G ⧸ A) : G ⧸ A :=
      Quotient.liftOn q (fun x : G => (QuotientGroup.mk (g * x) : G ⧸ A)) fun x y hxy => by
        have h1 : (QuotientGroup.mk x : G ⧸ A) = QuotientGroup.mk y := Quotient.sound hxy
        have hx : x⁻¹ * y ∈ A := QuotientGroup.eq.mp h1
        apply QuotientGroup.eq.mpr
        have heq : (g * x)⁻¹ * (g * y) = x⁻¹ * y := by
          rw [mul_inv_rev, mul_assoc, ← mul_assoc g⁻¹, inv_mul_cancel, one_mul]
        rwa [heq]
    have hact_inv : ∀ g q, act g⁻¹ (act g q) = q := fun g q =>
      Quotient.inductionOn q fun x => by
        change (QuotientGroup.mk (g⁻¹ * (g * x)) : G ⧸ A) = QuotientGroup.mk x
        rw [← mul_assoc, inv_mul_cancel, one_mul]
    have hact_mul_inv : ∀ g q, act g (act g⁻¹ q) = q := fun g q =>
      Quotient.inductionOn q fun x => by
        change (QuotientGroup.mk (g * (g⁻¹ * x)) : G ⧸ A) = QuotientGroup.mk x
        rw [← mul_assoc, mul_inv_cancel, one_mul]
    have hterm : ∀ q : G ⧸ A,
        mA (fun a : A => f (g₀ * (Quotient.out q * a.1))) =
          mA (fun a : A => f (Quotient.out (act g₀ q) * a.1)) := by
      intro q
      set q' := act g₀ q
      have hq_eq : (QuotientGroup.mk (Quotient.out q') : G ⧸ A) =
          QuotientGroup.mk (g₀ * Quotient.out q) := by
        have h1 : (QuotientGroup.mk (Quotient.out q') : G ⧸ A) = q' := Quotient.out_eq q'
        have h2 : (QuotientGroup.mk (Quotient.out q) : G ⧸ A) = q := Quotient.out_eq q
        calc (QuotientGroup.mk (Quotient.out q') : G ⧸ A)
            = act g₀ q := h1
          _ = act g₀ (QuotientGroup.mk (Quotient.out q)) := congrArg (act g₀) h2.symm
          _ = QuotientGroup.mk (g₀ * Quotient.out q) := rfl
      have hmem : (Quotient.out q')⁻¹ * (g₀ * Quotient.out q) ∈ A := QuotientGroup.eq.mp hq_eq
      let aq : A := ⟨(Quotient.out q')⁻¹ * (g₀ * Quotient.out q), hmem⟩
      have hfun : (fun a : A => f (g₀ * (Quotient.out q * a.1))) =
          (fun a : A => f (Quotient.out q' * (aq * a).1)) := by
        ext a
        congr 1
        change g₀ * (Quotient.out q * a.1) =
          Quotient.out q' * (((Quotient.out q')⁻¹ * (g₀ * Quotient.out q)) * a.1)
        rw [← mul_assoc (Quotient.out q'), ← mul_assoc (Quotient.out q'), mul_inv_cancel,
          one_mul, mul_assoc]
      rw [hfun]
      exact hmA_inv aq (fun a : A => f (Quotient.out q' * a.1)) ⟨C, fun a => hC _⟩
    calc (∑ q : G ⧸ A, mA (fun a : A => f (g₀ * (Quotient.out q * a.1)))) / (Fintype.card (G ⧸ A) : ℝ)
        = (∑ q : G ⧸ A, mA (fun a : A => f (Quotient.out (act g₀ q) * a.1))) / (Fintype.card (G ⧸ A) : ℝ) := by
          congr 1
          exact Finset.sum_congr rfl fun q _ => hterm q
      _ = (∑ q : G ⧸ A, mA (fun a : A => f (Quotient.out q * a.1))) / (Fintype.card (G ⧸ A) : ℝ) := by
          congr 1
          refine Finset.sum_bij (fun q _ => act g₀ q) (fun _ _ => Finset.mem_univ _)
            (fun q₁ _ q₂ _ heq => by
              have h := congrArg (act g₀⁻¹) heq
              rwa [hact_inv, hact_inv] at h)
            (fun q _ => ⟨act g₀⁻¹ q, Finset.mem_univ _, hact_mul_inv g₀ q⟩)
            (fun _ _ => rfl)

private lemma isAmenable_of_isVirtuallyAbelian {G : Type*} [Group G]
    (h : IsVirtuallyAbelian G) : IsAmenable G := by
  obtain ⟨A, hfin, hcomm⟩ := h
  exact isAmenable_of_finiteIndex A hfin (isAmenable_of_comm hcomm)

private lemma containsF2_mono {Γ : Type*} [Group Γ] {H₁ H₂ : Subgroup Γ}
    (hle : H₁ ≤ H₂) (h : ContainsF2 H₁) : ContainsF2 H₂ := by
  obtain ⟨f, hf⟩ := h
  refine ⟨{ toFun := fun w => ⟨(f w).1, hle (f w).2⟩
            map_one' := Subtype.ext (congrArg (Subtype.val : H₁ → Γ) f.map_one)
            map_mul' := fun x y =>
              Subtype.ext (congrArg (Subtype.val : H₁ → Γ) (f.map_mul x y)) },
    fun x y hxy => hf (Subtype.ext (congrArg (Subtype.val : H₂ → Γ) hxy))⟩

private lemma exists_fg_nonamenable_le {Γ : Type*} [Group Γ] {H : Subgroup Γ}
    (h : ¬ IsAmenable H) :
    ∃ H' : Subgroup Γ, H' ≤ H ∧ Group.FG H' ∧ ¬ IsAmenable H' := by
  by_contra hall
  apply h
  have hfg_amen : ∀ H' : Subgroup Γ, H' ≤ H → Group.FG H' → IsAmenable H' := by
    intro H' hle hfg
    by_contra hna
    exact hall ⟨H', hle, hfg, hna⟩
  let T₀ : Finset H → Finset H := fun F => insert 1 (F ∪ F.image Inv.inv)
  have hT₀_inv : ∀ (F : Finset H) (x : H), x ∈ T₀ F → x⁻¹ ∈ T₀ F := by
    intro F x hx
    simp only [T₀, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx ⊢
    rcases hx with rfl | hxF | ⟨y, hyF, rfl⟩
    · left; exact inv_one
    · right; right; exact ⟨x, hxF, rfl⟩
    · right; left; rwa [inv_inv]
  let K₀ : Finset H → Subgroup H := fun F =>
    { carrier := { g : H | ∃ l : List H, (∀ x ∈ l, x ∈ T₀ F) ∧ l.prod = g }
      one_mem' := ⟨[], by simp, rfl⟩
      mul_mem' := by
        rintro a b ⟨l₁, h₁, rfl⟩ ⟨l₂, h₂, rfl⟩
        refine ⟨l₁ ++ l₂, fun x hx => ?_, List.prod_append⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact h₁ x hx
        · exact h₂ x hx
      inv_mem' := by
        rintro a ⟨l, hl, rfl⟩
        refine ⟨(l.map Inv.inv).reverse, ?_, ?_⟩
        · intro x hx
          rw [List.mem_reverse, List.mem_map] at hx
          obtain ⟨y, hy, rfl⟩ := hx
          exact hT₀_inv F y (hl y hy)
        · clear hl
          induction l with
          | nil => simp
          | cons b t ih =>
            simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
              List.prod_nil, mul_one, mul_inv_rev, ih] }
  let K : Finset H → Subgroup Γ := fun F => (K₀ F).map H.subtype
  have hK_le : ∀ F : Finset H, K F ≤ H := by
    intro F
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have hK_mem : ∀ (F : Finset H) (g : H), g ∈ F → g.1 ∈ K F := by
    intro F g hg
    refine ⟨g, ⟨[g], ?_, by simp⟩, rfl⟩
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hg)
  have hK_fg : ∀ F : Finset H, Group.FG (K F) := by
    intro F
    have hT₀_memK : ∀ x : H, x ∈ T₀ F → x.1 ∈ K F := fun x hx =>
      ⟨x, ⟨[x], fun y hy => by rwa [List.mem_singleton.mp hy], by simp⟩, rfl⟩
    let S : Finset (K F) := (T₀ F).attach.image fun x => ⟨x.1.1, hT₀_memK x.1 x.2⟩
    refine ⟨⟨S, eq_top_iff.mpr ?_⟩⟩
    rintro ⟨y, ⟨x, ⟨l, hl, rfl⟩, rfl⟩⟩ _
    have hlist : ∀ (l : List H) (hl : ∀ a ∈ l, a ∈ T₀ F),
        (⟨l.prod.1, ⟨l.prod, ⟨l, hl, rfl⟩, rfl⟩⟩ : K F) ∈ Subsemigroup.closure (S : Set (K F)) := by
      intro l
      induction l with
      | nil =>
        intro _
        apply Subsemigroup.subset_closure
        refine Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨⟨1, Finset.mem_insert_self 1 _⟩, Finset.mem_attach _ _, ?_⟩)
        exact Subtype.ext rfl
      | cons a t ih =>
        intro hl
        have haT : a ∈ T₀ F := hl a (List.mem_cons.mpr (Or.inl rfl))
        have htT : ∀ b ∈ t, b ∈ T₀ F := fun b hb => hl b (List.mem_cons.mpr (Or.inr hb))
        have ha_mem : (⟨a.1, hT₀_memK a haT⟩ : K F) ∈ Subsemigroup.closure (S : Set (K F)) := by
          apply Subsemigroup.subset_closure
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨a, haT⟩, Finset.mem_attach _ _, rfl⟩)
        have hmul := (Subsemigroup.closure (S : Set (K F))).mul_mem ha_mem (ih htT)
        have heq : (⟨(a :: t).prod.1, ⟨(a :: t).prod, ⟨a :: t, hl, rfl⟩, rfl⟩⟩ : K F) =
            (⟨a.1, hT₀_memK a haT⟩ : K F) * (⟨t.prod.1, ⟨t.prod, ⟨t, htT, rfl⟩, rfl⟩⟩ : K F) := by
          apply Subtype.ext
          change (a * t.prod).1 = a.1 * t.prod.1
          rfl
        rwa [heq]
    exact hlist l hl
  choose mK hmK using fun F => hfg_amen (K F) (hK_le F) (hK_fg F)
  let M : Finset H → (H → ℝ) → ℝ := fun F f => mK F (fun k : K F => f ⟨k.1, hK_le F k.2⟩)
  have hM_bound : ∀ (F : Finset H) (f : H → ℝ) (C : ℝ), (∀ g : H, |f g| ≤ C) →
      M F f ∈ Set.Icc (-C) C := by
    intro F f C hC
    have hC0 : 0 ≤ C := (abs_nonneg (f 1)).trans (hC 1)
    have hf_bdd : ∃ C', ∀ k : K F, |f ⟨k.1, hK_le F k.2⟩| ≤ C' := ⟨C, fun k => hC _⟩
    have h1_bdd : ∃ C', ∀ _k : K F, |(1 : ℝ)| ≤ C' := ⟨1, fun _ => by simp⟩
    have hupper : 0 ≤ C - M F f := by
      have hlin := (hmK F).2.2.1 C (-1) (fun _ => 1) (fun k : K F => f ⟨k.1, hK_le F k.2⟩)
        h1_bdd hf_bdd
      have hnn : 0 ≤ mK F (fun k : K F => C * 1 + (-1) * f ⟨k.1, hK_le F k.2⟩) := by
        apply (hmK F).1
        · intro k; have := (abs_le.mp (hC ⟨k.1, hK_le F k.2⟩)).2; linarith
        · refine ⟨2 * C, fun k => ?_⟩
          have hk := abs_le.mp (hC ⟨k.1, hK_le F k.2⟩)
          rw [abs_le]
          constructor <;> linarith
      rw [hlin, (hmK F).2.1] at hnn
      linarith
    have hlower : 0 ≤ C + M F f := by
      have hlin := (hmK F).2.2.1 C 1 (fun _ => 1) (fun k : K F => f ⟨k.1, hK_le F k.2⟩)
        h1_bdd hf_bdd
      have hnn : 0 ≤ mK F (fun k : K F => C * 1 + 1 * f ⟨k.1, hK_le F k.2⟩) := by
        apply (hmK F).1
        · intro k; have := (abs_le.mp (hC ⟨k.1, hK_le F k.2⟩)).1; linarith
        · refine ⟨2 * C, fun k => ?_⟩
          have hk := abs_le.mp (hC ⟨k.1, hK_le F k.2⟩)
          rw [abs_le]
          constructor <;> linarith
      rw [hlin, (hmK F).2.1] at hnn
      linarith
    exact ⟨by linarith, by linarith⟩
  let U : Ultrafilter (Finset H) := Ultrafilter.of (atTop : Filter (Finset H))
  have hU_le : (U : Filter (Finset H)) ≤ atTop := Ultrafilter.of_le atTop
  let m : (H → ℝ) → ℝ := fun f => Filter.limUnder (U : Filter (Finset H)) (fun F => M F f)
  have hm_tendsto : ∀ (f : H → ℝ), (∃ C, ∀ g, |f g| ≤ C) →
      Tendsto (fun F => M F f) (U : Filter (Finset H)) (𝓝 (m f)) := by
    rintro f ⟨C, hC⟩
    have hmem : (U.map (fun F => M F f) : Filter ℝ) ≤ 𝓟 (Set.Icc (-C) C) := by
      rw [Ultrafilter.coe_map]
      exact Filter.tendsto_principal.mpr (Filter.Eventually.of_forall fun F => hM_bound F f C hC)
    obtain ⟨L, _, hL⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc
      (U.map (fun F => M F f)) hmem
    rw [Ultrafilter.coe_map] at hL
    have htend : Tendsto (fun F => M F f) (U : Filter (Finset H)) (𝓝 L) := hL
    have heq : m f = L := htend.limUnder_eq
    rwa [heq]
  refine ⟨m, ?_, ?_, ?_, ?_⟩
  · intro f hf hbdd
    exact ge_of_tendsto (hm_tendsto f hbdd) (Filter.Eventually.of_forall fun F =>
      (hmK F).1 (fun k => f ⟨k.1, hK_le F k.2⟩) (fun k => hf _)
        (let ⟨C, hC⟩ := hbdd; ⟨C, fun k => hC _⟩))
  · have hconst : (fun F : Finset H => M F (fun _ => 1)) = fun _ => (1 : ℝ) := by
      ext F; exact (hmK F).2.1
    change Filter.limUnder (U : Filter (Finset H)) (fun F => M F (fun _ => 1)) = 1
    rw [hconst]
    exact tendsto_const_nhds.limUnder_eq
  · intro a b f₁ f₂ ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
    have h1 := hm_tendsto f₁ ⟨C₁, hC₁⟩
    have h2 := hm_tendsto f₂ ⟨C₂, hC₂⟩
    have hcomb : Tendsto (fun F => M F (fun g => a * f₁ g + b * f₂ g))
        (U : Filter (Finset H)) (𝓝 (a * m f₁ + b * m f₂)) := by
      have h := (h1.const_mul a).add (h2.const_mul b)
      refine h.congr fun F => ?_
      exact ((hmK F).2.2.1 a b (fun k : K F => f₁ ⟨k.1, hK_le F k.2⟩)
        (fun k : K F => f₂ ⟨k.1, hK_le F k.2⟩)
        ⟨C₁, fun k => hC₁ _⟩ ⟨C₂, fun k => hC₂ _⟩).symm
    exact hcomb.limUnder_eq
  · intro g₀ f ⟨C, hC⟩
    have hf := hm_tendsto f ⟨C, hC⟩
    have hev : ∀ᶠ F : Finset H in (U : Filter (Finset H)),
        M F (fun g => f (g₀ * g)) = M F f := by
      refine hU_le (Filter.eventually_atTop.mpr ⟨{g₀}, fun F hF => ?_⟩)
      have hg₀F : g₀ ∈ F := hF (Finset.mem_singleton_self g₀)
      have hg₀K : g₀.1 ∈ K F := hK_mem F g₀ hg₀F
      exact (hmK F).2.2.2 ⟨g₀.1, hg₀K⟩ (fun k : K F => f ⟨k.1, hK_le F k.2⟩) ⟨C, fun k => hC _⟩
    have hshift : Tendsto (fun F => M F (fun g => f (g₀ * g)))
        (U : Filter (Finset H)) (𝓝 (m f)) :=
      hf.congr' (hev.mono fun _ h => h.symm)
    exact hshift.limUnder_eq

private lemma exists_symmFinSuppGenProb_of_fg {G : Type*} [Group G]
    (hfg : Group.FG G) : Nonempty (SymmetricFinSuppGenProb G) := by
  obtain ⟨S, hS⟩ := hfg.out
  let T : Finset G := insert 1 (S ∪ S.image Inv.inv)
  have h1T : (1 : G) ∈ T := Finset.mem_insert_self 1 _
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, h1T⟩)
  have hT_symm : ∀ g : G, g⁻¹ ∈ T ↔ g ∈ T := by
    have hdir : ∀ g : G, g ∈ T → g⁻¹ ∈ T := by
      intro g hg
      simp only [T, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hg ⊢
      rcases hg with rfl | hgS | ⟨s, hsS, rfl⟩
      · left; exact inv_one
      · right; right; exact ⟨g, hgS, rfl⟩
      · right; left; rwa [inv_inv]
    intro g
    exact ⟨fun h => by simpa [inv_inv] using hdir g⁻¹ h, hdir g⟩
  refine ⟨{
    prob := fun g => if g ∈ T then 1 / (T.card : ℝ) else 0
    support := T
    prob_nonneg := fun g => by
      split_ifs
      · exact div_nonneg zero_le_one hT_pos.le
      · exact le_rfl
    mem_support_iff := fun g => by
      by_cases hg : g ∈ T
      · have hTne : T.Nonempty := ⟨1, h1T⟩
        simp [hg, hTne]
      · simp [hg]
    sum_eq_one := by
      calc ∑ g ∈ T, (if g ∈ T then 1 / (T.card : ℝ) else 0)
          = ∑ _g ∈ T, (1 / (T.card : ℝ)) := Finset.sum_congr rfl fun g hg => if_pos hg
        _ = (T.card : ℝ) * (1 / (T.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := mul_one_div_cancel hT_pos.ne'
    symm := fun g => by
      by_cases hg : g ∈ T
      · rw [if_pos ((hT_symm g).mpr hg), if_pos hg]
      · rw [if_neg (mt (hT_symm g).mp hg), if_neg hg]
    generates := by
      rw [eq_top_iff]
      intro g _
      have hg : g ∈ Subsemigroup.closure (S : Set G) := by
        rw [hS]
        trivial
      exact Subsemigroup.closure_induction
        (p := fun x _ => x ∈ Subgroup.closure (T : Set G))
        (fun x hx => Subgroup.subset_closure
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_coe.mp hx)))))
        (fun _ _ _ _ hx hy => (Subgroup.closure (T : Set G)).mul_mem hx hy)
        hg
  }⟩

private lemma isCocompactFullIso_of_geometric {X Γ : Type} [MetricSpace X] [Group Γ]
    {ρ : Γ →* (X ≃ᵢ X)} (hgeom : IsGeometricAction ρ) : IsCocompactFullIso X := by
  first
  | ( first
      | (rcases hgeom with ⟨_, K, hK, _, hcov⟩; refine ⟨K, hK, ?_⟩)
      | (rcases hgeom with ⟨_, K, _, hK, hcov⟩; refine ⟨K, hK, ?_⟩)
      | (rcases hgeom with ⟨_, K, hK, hcov⟩; refine ⟨K, hK, ?_⟩)
      | (rcases hgeom with ⟨⟨K, hK, _, hcov⟩, _⟩; refine ⟨K, hK, ?_⟩)
      | (rcases hgeom with ⟨⟨K, _, hK, hcov⟩, _⟩; refine ⟨K, hK, ?_⟩)
      | (rcases hgeom with ⟨⟨K, hK, hcov⟩, _⟩; refine ⟨K, hK, ?_⟩)
      | (rcases hgeom with ⟨_, _, K, hK, _, hcov⟩; refine ⟨K, hK, ?_⟩)
      | (rcases hgeom with ⟨_, _, K, _, hK, hcov⟩; refine ⟨K, hK, ?_⟩)
      | (rcases hgeom with ⟨_, _, K, hK, hcov⟩; refine ⟨K, hK, ?_⟩)
      | (rcases hgeom with ⟨_, ⟨K, hK, hcov⟩, _⟩; refine ⟨K, hK, ?_⟩)
      | (rcases hgeom with ⟨K, hK, hcov, _⟩; refine ⟨K, hK, ?_⟩)
      | (rcases hgeom with ⟨K, hK, hcov⟩; refine ⟨K, hK, ?_⟩)
    )
    intro x
    ( first
      | (obtain ⟨g, hg⟩ := hcov x; exact ⟨ρ g, hg⟩)
      | (obtain ⟨g, hg⟩ := hcov x (Set.mem_univ x); exact ⟨ρ g, hg⟩)
      | (obtain ⟨g, hg⟩ := hcov x; exact ⟨ρ g⁻¹, hg⟩)
      | (obtain ⟨g, hg⟩ := hcov x (Set.mem_univ x); exact ⟨ρ g⁻¹, hg⟩)
      | (obtain ⟨g, hg⟩ := hcov x; exact ⟨(ρ g)⁻¹, hg⟩)
      | (obtain ⟨g, hg⟩ := hcov x (Set.mem_univ x); exact ⟨(ρ g)⁻¹, hg⟩)
      | (obtain ⟨g, k, hk, hgk⟩ := hcov x
         have hinv : ρ g⁻¹ (ρ g k) = k := by
           have h1 : (ρ g⁻¹ * ρ g) k = ρ g⁻¹ (ρ g k) := by rw [IsometryEquiv.coe_mul]; rfl
           rw [← h1, ← map_mul, inv_mul_cancel, map_one]; rfl
         first
         | exact ⟨ρ g⁻¹, by rw [← hgk, hinv]; exact hk⟩
         | exact ⟨ρ g⁻¹, by rw [hgk, hinv]; exact hk⟩
         | exact ⟨ρ g, by rw [hgk]; exact hk⟩
         | exact ⟨ρ g, by rw [← hgk]; exact hk⟩)
      | (obtain ⟨g, k, hk, hgk⟩ := hcov x (Set.mem_univ x)
         have hinv : ρ g⁻¹ (ρ g k) = k := by
           have h1 : (ρ g⁻¹ * ρ g) k = ρ g⁻¹ (ρ g k) := by rw [IsometryEquiv.coe_mul]; rfl
           rw [← h1, ← map_mul, inv_mul_cancel, map_one]; rfl
         first
         | exact ⟨ρ g⁻¹, by rw [← hgk, hinv]; exact hk⟩
         | exact ⟨ρ g⁻¹, by rw [hgk, hinv]; exact hk⟩
         | exact ⟨ρ g, by rw [hgk]; exact hk⟩
         | exact ⟨ρ g, by rw [← hgk]; exact hk⟩)
      | (obtain ⟨k, hk, g, hgk⟩ := hcov x
         have hinv : ρ g⁻¹ (ρ g k) = k := by
           have h1 : (ρ g⁻¹ * ρ g) k = ρ g⁻¹ (ρ g k) := by rw [IsometryEquiv.coe_mul]; rfl
           rw [← h1, ← map_mul, inv_mul_cancel, map_one]; rfl
         first
         | exact ⟨ρ g⁻¹, by rw [← hgk, hinv]; exact hk⟩
         | exact ⟨ρ g⁻¹, by rw [hgk, hinv]; exact hk⟩
         | exact ⟨ρ g, by rw [hgk]; exact hk⟩
         | exact ⟨ρ g, by rw [← hgk]; exact hk⟩)
      | (obtain ⟨k, hk, g, hgk⟩ := hcov x (Set.mem_univ x)
         have hinv : ρ g⁻¹ (ρ g k) = k := by
           have h1 : (ρ g⁻¹ * ρ g) k = ρ g⁻¹ (ρ g k) := by rw [IsometryEquiv.coe_mul]; rfl
           rw [← h1, ← map_mul, inv_mul_cancel, map_one]; rfl
         first
         | exact ⟨ρ g⁻¹, by rw [← hgk, hinv]; exact hk⟩
         | exact ⟨ρ g⁻¹, by rw [hgk, hinv]; exact hk⟩
         | exact ⟨ρ g, by rw [hgk]; exact hk⟩
         | exact ⟨ρ g, by rw [← hgk]; exact hk⟩)
      | (have hx : x ∈ ⋃ g : Γ, ρ g '' K := hcov (Set.mem_univ x)
         rw [Set.mem_iUnion] at hx
         obtain ⟨g, k, hk, hgk⟩ := hx
         have hinv : ρ g⁻¹ (ρ g k) = k := by
           have h1 : (ρ g⁻¹ * ρ g) k = ρ g⁻¹ (ρ g k) := by rw [IsometryEquiv.coe_mul]; rfl
           rw [← h1, ← map_mul, inv_mul_cancel, map_one]; rfl
         exact ⟨ρ g⁻¹, by rw [← hgk, hinv]; exact hk⟩)
      | (have hx : x ∈ ⋃ g : Γ, ρ g '' K := by rw [hcov]; exact Set.mem_univ x
         rw [Set.mem_iUnion] at hx
         obtain ⟨g, k, hk, hgk⟩ := hx
         have hinv : ρ g⁻¹ (ρ g k) = k := by
           have h1 : (ρ g⁻¹ * ρ g) k = ρ g⁻¹ (ρ g k) := by rw [IsometryEquiv.coe_mul]; rfl
           rw [← h1, ← map_mul, inv_mul_cancel, map_one]; rfl
         exact ⟨ρ g⁻¹, by rw [← hgk, hinv]; exact hk⟩)
      | (have hx : x ∈ ⋃ g : Γ, ρ g '' K := by rw [← hcov]; exact Set.mem_univ x
         rw [Set.mem_iUnion] at hx
         obtain ⟨g, k, hk, hgk⟩ := hx
         have hinv : ρ g⁻¹ (ρ g k) = k := by
           have h1 : (ρ g⁻¹ * ρ g) k = ρ g⁻¹ (ρ g k) := by rw [IsometryEquiv.coe_mul]; rfl
           rw [← h1, ← map_mul, inv_mul_cancel, map_one]; rfl
         exact ⟨ρ g⁻¹, by rw [← hgk, hinv]; exact hk⟩)
      | (have hx : x ∈ ⋃ g : Γ, ρ g ⁻¹' K := hcov (Set.mem_univ x)
         rw [Set.mem_iUnion] at hx
         obtain ⟨g, hg⟩ := hx
         exact ⟨ρ g, hg⟩)
      | (have hx : x ∈ ⋃ g : Γ, ρ g ⁻¹' K := by rw [hcov]; exact Set.mem_univ x
         rw [Set.mem_iUnion] at hx
         obtain ⟨g, hg⟩ := hx
         exact ⟨ρ g, hg⟩)
      | (have hx : x ∈ ⋃ g : Γ, ρ g ⁻¹' K := by rw [← hcov]; exact Set.mem_univ x
         rw [Set.mem_iUnion] at hx
         obtain ⟨g, hg⟩ := hx
         exact ⟨ρ g, hg⟩)
    )

private lemma continuous_rayFrom_eval_other {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o₁ o₂ : X) {t : ℝ} (ht : 0 ≤ t) :
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o₁
    Continuous (fun ξ : VisualBoundary X => rayFrom o₂ ξ t) := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o₁
  by_cases ht0 : t = 0
  · subst ht0
    have hconst : (fun ξ : VisualBoundary X => rayFrom o₂ ξ 0) = fun _ => o₂ := by
      ext ξ; exact rayFrom_zero o₂ ξ
    rw [hconst]
    exact continuous_const
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  rw [continuous_iff_continuousAt]
  intro ξ
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (max t (2 * t * (2 * dist o₁ o₂ + 1) / ε))
  have hNt : t ≤ (N : ℝ) := (le_max_left _ _).trans hN.le
  have hN_pos : 0 < (N : ℝ) := lt_of_lt_of_le ht_pos hNt
  have hN_err : (t / (N : ℝ)) * (2 * dist o₁ o₂) < ε / 2 := by
    have h1 : 2 * t * (2 * dist o₁ o₂ + 1) / ε < (N : ℝ) := (le_max_right _ _).trans_lt hN
    have h2 : 2 * t * (2 * dist o₁ o₂ + 1) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    have h3 : t * (2 * dist o₁ o₂) < (N : ℝ) * (ε / 2) := by
      nlinarith [ht_pos, dist_nonneg (x := o₁) (y := o₂)]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hN_pos]
    linarith
  have hcontN : ContinuousAt (fun η : VisualBoundary X => rayFrom o₁ η (N : ℝ)) ξ :=
    (continuous_rayFrom_eval o₁ (Nat.cast_nonneg N)).continuousAt
  have hev : ∀ᶠ η in 𝓝 ξ, dist (rayFrom o₁ η (N : ℝ)) (rayFrom o₁ ξ (N : ℝ)) < ε / 2 :=
    Metric.tendsto_nhds.mp hcontN (ε / 2) (half_pos hε)
  refine hev.mono fun η hη => ?_
  letI : Cslib.CompleteCAT0Space X := toCslibCAT0
  have hu0 : 0 ≤ t / (N : ℝ) := div_nonneg ht hN_pos.le
  have hu1 : t / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hNt
  have hξ_eq : rayFrom o₂ ξ t = Cslib.CAT0.geod o₂ (rayFrom o₂ ξ (N : ℝ)) (t / (N : ℝ)) := by
    have h := geodesicRay_eq_geod (rayFromRay o₂ ξ) ht hNt hN_pos
    have hfun : (rayFromRay o₂ ξ).toFun = rayFrom o₂ ξ := (rayFrom_eq_rayFromRay o₂ ξ).symm
    rw [rayFromRay_zero o₂ ξ, hfun] at h
    exact h
  have hη_eq : rayFrom o₂ η t = Cslib.CAT0.geod o₂ (rayFrom o₂ η (N : ℝ)) (t / (N : ℝ)) := by
    have h := geodesicRay_eq_geod (rayFromRay o₂ η) ht hNt hN_pos
    have hfun : (rayFromRay o₂ η).toFun = rayFrom o₂ η := (rayFrom_eq_rayFromRay o₂ η).symm
    rw [rayFromRay_zero o₂ η, hfun] at h
    exact h
  have hconv : dist (rayFrom o₂ η t) (rayFrom o₂ ξ t) ≤
      (t / (N : ℝ)) * dist (rayFrom o₂ η (N : ℝ)) (rayFrom o₂ ξ (N : ℝ)) := by
    rw [hη_eq, hξ_eq]
    have h := dist_geod_geod_convex o₂ (rayFrom o₂ η (N : ℝ)) o₂ (rayFrom o₂ ξ (N : ℝ)) hu0 hu1
    rw [dist_self, mul_zero, zero_add] at h
    exact h
  have htri1 := dist_triangle (rayFrom o₂ η (N : ℝ)) (rayFrom o₁ η (N : ℝ)) (rayFrom o₂ ξ (N : ℝ))
  have htri2 := dist_triangle (rayFrom o₁ η (N : ℝ)) (rayFrom o₁ ξ (N : ℝ)) (rayFrom o₂ ξ (N : ℝ))
  have hb1 : dist (rayFrom o₂ η (N : ℝ)) (rayFrom o₁ η (N : ℝ)) ≤ dist o₁ o₂ := by
    rw [dist_comm o₁ o₂]; exact dist_rayFrom_rayFrom_le o₂ o₁ η (Nat.cast_nonneg N)
  have hb2 : dist (rayFrom o₁ ξ (N : ℝ)) (rayFrom o₂ ξ (N : ℝ)) ≤ dist o₁ o₂ :=
    dist_rayFrom_rayFrom_le o₁ o₂ ξ (Nat.cast_nonneg N)
  have hdistN : dist (rayFrom o₂ η (N : ℝ)) (rayFrom o₂ ξ (N : ℝ)) ≤
      2 * dist o₁ o₂ + dist (rayFrom o₁ η (N : ℝ)) (rayFrom o₁ ξ (N : ℝ)) := by
    linarith
  have hmul : (t / (N : ℝ)) * dist (rayFrom o₂ η (N : ℝ)) (rayFrom o₂ ξ (N : ℝ)) ≤
      (t / (N : ℝ)) * (2 * dist o₁ o₂) +
        (t / (N : ℝ)) * dist (rayFrom o₁ η (N : ℝ)) (rayFrom o₁ ξ (N : ℝ)) := by
    nlinarith [hu0, hdistN]
  have hterm2 : (t / (N : ℝ)) * dist (rayFrom o₁ η (N : ℝ)) (rayFrom o₁ ξ (N : ℝ)) < ε / 2 := by
    have h1 : (t / (N : ℝ)) * dist (rayFrom o₁ η (N : ℝ)) (rayFrom o₁ ξ (N : ℝ)) ≤
        1 * dist (rayFrom o₁ η (N : ℝ)) (rayFrom o₁ ξ (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hu1 dist_nonneg
    linarith
  linarith

private lemma visualBoundaryTopology_eq {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o₁ o₂ : X) :
    visualBoundaryTopology o₁ = visualBoundaryTopology o₂ := by
  have hle : ∀ a b : X, visualBoundaryTopology a ≤ visualBoundaryTopology b := by
    intro a b
    refine (@continuous_id_iff_le (VisualBoundary X) (visualBoundaryTopology a)
      (visualBoundaryTopology b)).mp ?_
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology a
    change @Continuous _ _ (visualBoundaryTopology a)
      (TopologicalSpace.induced (fun ξ (n : ℕ) => rayFrom b ξ (n : ℝ)) Pi.topologicalSpace) id
    rw [continuous_induced_rng, continuous_pi_iff]
    intro n
    exact continuous_rayFrom_eval_other a b (Nat.cast_nonneg n)
  exact le_antisymm (hle o₁ o₂) (hle o₂ o₁)

private lemma pairwiseAntipodal_change_base {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] {o₁ o₂ : X} {K : Set (VisualBoundary X)}
    (h : PairwiseAntipodal o₁ K) : PairwiseAntipodal o₂ K := by
  intro u hu v hv hne
  rw [angDist_basepoint_indep o₂ o₁ u v]
  exact h u hu v hv hne

private lemma angCurveLength_basepoint_indep {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o₁ o₂ : X) (γ : Set.Icc (0 : ℝ) 1 → VisualBoundary X) :
    angCurveLength o₁ γ = angCurveLength o₂ γ := by
  simp only [angCurveLength, angDist_basepoint_indep o₁ o₂] <;> rfl

private lemma titsDist_basepoint_indep {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o₁ o₂ : X) (ξ η : VisualBoundary X) :
    titsDist o₁ ξ η = titsDist o₂ ξ η := by
  simp only [titsDist, angDist_basepoint_indep o₁ o₂, angCurveLength_basepoint_indep o₁ o₂] <;> rfl

private lemma titsTopology_eq {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o₁ o₂ : X) :
    titsTopology o₁ = titsTopology o₂ := by
  simp only [titsTopology, titsDist_basepoint_indep o₁ o₂] <;> rfl

private lemma isTitsComplete_iff_base {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o₁ o₂ : X) (Z : Set (VisualBoundary X)) :
    IsTitsComplete o₁ Z ↔ IsTitsComplete o₂ Z := by
  simp only [IsTitsComplete, titsDist_basepoint_indep o₁ o₂] <;> rfl

private lemma isPiConvex_iff_base {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o₁ o₂ : X) (Z : Set (VisualBoundary X)) :
    IsPiConvex o₁ Z ↔ IsPiConvex o₂ Z := by
  simp only [IsPiConvex, titsDist_basepoint_indep o₁ o₂] <;> rfl

private lemma bh99_change_base {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] {o₁ o₂ : X} (h : BH99TitsCAT1Input o₁) : BH99TitsCAT1Input o₂ :=
  { angDist_triangle := fun ξ η ζ => by
      simp only [angDist_basepoint_indep o₂ o₁]
      exact h.angDist_triangle ξ η ζ
    titsDist_eq_angDist_of_lt_pi := fun ξ η hlt => by
      simp only [angDist_basepoint_indep o₂ o₁, titsDist_basepoint_indep o₂ o₁] at hlt ⊢
      exact h.titsDist_eq_angDist_of_lt_pi ξ η hlt
    unique_tits_geodesic := fun ξ η hlt γ₁ γ₂ h10 h11 h1iso h20 h21 h2iso t ht => by
      simp only [titsDist_basepoint_indep o₂ o₁] at hlt h11 h1iso h21 h2iso ht
      exact h.unique_tits_geodesic ξ η hlt γ₁ γ₂ h10 h11 h1iso h20 h21 h2iso t ht
    piConvex_idealBoundary := fun C hC_closed hC_conv =>
      (isPiConvex_iff_base o₁ o₂ (idealBoundary C)).mp
        (h.piConvex_idealBoundary C hC_closed hC_conv)
    piConvex_closedTitsBall_halfPi := fun η => by
      have hset : { α : VisualBoundary X | angDist o₂ α η ≤ Real.pi / 2 } =
          { α : VisualBoundary X | angDist o₁ α η ≤ Real.pi / 2 } := by
        ext α
        simp only [Set.mem_setOf_eq, angDist_basepoint_indep o₂ o₁]
      rw [hset]
      exact (isPiConvex_iff_base o₁ o₂ _).mp (h.piConvex_closedTitsBall_halfPi η)
    tits_complete := (isTitsComplete_iff_base o₁ o₂ Set.univ).mp h.tits_complete
    tits_tendsto_visual := fun u z hu => by
      rw [visualBoundaryTopology_eq o₂ o₁]
      exact h.tits_tendsto_visual u z fun ε hε => by
        obtain ⟨N, hN⟩ := hu ε hε
        exact ⟨N, fun n hn => by rw [titsDist_basepoint_indep o₁ o₂]; exact hN n hn⟩ }

private lemma jung_change_base {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] {o₁ o₂ : X} {V : Set X} (h : MCF26JungCenterInput o₁ V) :
    MCF26JungCenterInput o₂ V :=
  { existsUnique_circumcenter := fun hV_closed hV_conv hV_dim Zstar hZ_ne hZ_sub hZ_comp hZ_pi hZ_diam => by
      have hV_dim₁ : HasFiniteGeomTitsDim o₁ V := by
        have hfn : ∀ t₁ t₂ : TopologicalSpace (VisualBoundary X), t₁ = t₂ →
            (letI : TopologicalSpace (VisualBoundary X) := t₁
             ∃ D : ℕ, ∀ Q : Set (VisualBoundary X), Q ⊆ idealBoundary V → IsCompact Q → HasCoveringDimLE Q D) →
            (letI : TopologicalSpace (VisualBoundary X) := t₂
             ∃ D : ℕ, ∀ Q : Set (VisualBoundary X), Q ⊆ idealBoundary V → IsCompact Q → HasCoveringDimLE Q D) := by
          rintro t _ rfl ht
          exact ht
        exact hfn (titsTopology o₂) (titsTopology o₁) (titsTopology_eq o₂ o₁) hV_dim
      have hZ_comp₁ : IsTitsComplete o₁ Zstar := (isTitsComplete_iff_base o₁ o₂ Zstar).mpr hZ_comp
      have hZ_pi₁ : IsPiConvex o₁ Zstar := (isPiConvex_iff_base o₁ o₂ Zstar).mpr hZ_pi
      have hZ_diam₁ : ∀ α ∈ Zstar, ∀ β ∈ Zstar, titsDist o₁ α β ≤ ENNReal.ofReal (Real.pi / 2) := by
        intro α hα β hβ
        rw [titsDist_basepoint_indep o₁ o₂ α β]
        exact hZ_diam α hα β hβ
      obtain ⟨c, ⟨hc_mem, hc_min⟩, hc_uniq⟩ :=
        h.existsUnique_circumcenter hV_closed hV_conv hV_dim₁ Zstar hZ_ne hZ_sub hZ_comp₁ hZ_pi₁ hZ_diam₁
      refine ⟨c, ⟨hc_mem, fun x hx r hxr z hz => ?_⟩, fun c' ⟨hc'_mem, hc'_min⟩ => ?_⟩
      · rw [angDist_basepoint_indep o₂ o₁ c z]
        exact hc_min x hx r
          (fun z' hz' => by rw [← angDist_basepoint_indep o₂ o₁ x z']; exact hxr z' hz') z hz
      · exact hc_uniq c' ⟨hc'_mem, fun x hx r hxr z hz => by
          rw [← angDist_basepoint_indep o₂ o₁ c' z]
          exact hc'_min x hx r
            (fun z' hz' => by rw [angDist_basepoint_indep o₂ o₁ x z']; exact hxr z' hz') z hz⟩ }

private lemma hasFiniteGeomTitsDim_change_base {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] {o₁ o₂ : X} {V : Set X} (h : HasFiniteGeomTitsDim o₁ V) :
    HasFiniteGeomTitsDim o₂ V := by
  have hfn : ∀ t₁ t₂ : TopologicalSpace (VisualBoundary X), t₁ = t₂ →
      (letI : TopologicalSpace (VisualBoundary X) := t₁
       ∃ D : ℕ, ∀ Q : Set (VisualBoundary X), Q ⊆ idealBoundary V → IsCompact Q → HasCoveringDimLE Q D) →
      (letI : TopologicalSpace (VisualBoundary X) := t₂
       ∃ D : ℕ, ∀ Q : Set (VisualBoundary X), Q ⊆ idealBoundary V → IsCompact Q → HasCoveringDimLE Q D) := by
    rintro t _ rfl ht
    exact ht
  exact hfn (titsTopology o₁) (titsTopology o₂) (titsTopology_eq o₁ o₂) h

private lemma kleiner_change_base {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] {o₁ o₂ : X} {D : ℕ} (_hCoc : IsCocompactFullIso X)
    (h : KleinerFlatRankInput o₁ D) : KleinerFlatRankInput o₂ D :=
  { fixedCone_compactCoveringDim_le := fun hCoc hRank s ω hs hs_top hnp =>
      hasCompactCoveringDimLE_moving_of_fixed o₁ hCoc (fun _ => o₂) s ω hs hs_top
        (h.fixedCone_compactCoveringDim_le hCoc hRank s ω hs hs_top hnp)
    geomTitsDim_finite := fun hCoc hRank V hV_closed hV_conv =>
      hasFiniteGeomTitsDim_change_base (h.geomTitsDim_finite hCoc hRank V hV_closed hV_conv) }

private lemma isMinimalCarrier_props {X H : Type*} [MetricSpace X] [Group H]
    {ρ : H →* (X ≃ᵢ X)} {V : Set X} (h : IsMinimalCarrier ρ V) :
    V.Nonempty ∧ IsClosed V ∧ IsGeodConvex V ∧ (∀ g : H, ∀ v ∈ V, ρ g v ∈ V) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

private lemma isProbabilityMeasure_of_stationary {X H : Type*} [MetricSpace X] [Group H]
    {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    {K : Set (VisualBoundary X)}
    {nu : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o))}
    (h : IsStationaryProbOn ρ o μ K nu) :
    @IsProbabilityMeasure _ (@borel _ (visualBoundaryTopology o)) nu :=
  h.1

private lemma symmProb_sum_eq_one {H : Type*} [Group H] (μ : SymmetricFinSuppGenProb H) :
    ∑ g ∈ μ.support, μ.prob g = 1 :=
  μ.sum_eq_one

private lemma stationary_integral_inv_eq {X H : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] [Group H] {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    {K : Set (VisualBoundary X)}
    {nu : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o))}
    (h : IsStationaryProbOn ρ o μ K nu) (φ : VisualBoundary X → ℝ)
    (hφ : @Continuous _ _ (visualBoundaryTopology o) _ φ) :
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
    letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
    ∑ g ∈ μ.support, μ.prob g * ∫ w, φ (isoActBoundary (ρ g)⁻¹ w) ∂nu = ∫ w, φ w ∂nu := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : BorelSpace (VisualBoundary X) := ⟨rfl⟩
  haveI : CompactSpace (VisualBoundary X) := compactSpace_visualBoundaryTopology o
  haveI : IsProbabilityMeasure nu := h.1
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  have hC_all : ∀ w : VisualBoundary X, ‖φ w‖ ≤ C := fun w => hC w (Set.mem_univ w)
  let term : H → Measure (VisualBoundary X) :=
    fun g => ENNReal.ofReal (μ.prob g) • nu.map (isoActBoundary (ρ g))
  have hsum_apply : ∀ (s : Finset H) (A : Set (VisualBoundary X)),
      (∑ g ∈ s, term g) A = ∑ g ∈ s, term g A := by
    intro s A
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_apply, ih]
  have hterm_fin : ∀ g : H, IsFiniteMeasure (term g) := fun g =>
    ⟨by
      simp only [term, Measure.smul_apply, smul_eq_mul,
        Measure.map_apply (continuous_isoActBoundary o (ρ g)).measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top⟩
  have hsum_fin : ∀ s : Finset H, IsFiniteMeasure (∑ g ∈ s, term g) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp⟩
    | @insert a s ha ih =>
      refine ⟨?_⟩
      rw [Finset.sum_insert ha, Measure.add_apply]
      exact ENNReal.add_lt_top.mpr ⟨(hterm_fin a).measure_univ_lt_top, ih.measure_univ_lt_top⟩
  have hnu_eq : nu = ∑ g ∈ μ.support, term g := by
    refine Measure.ext fun B hB => ?_
    rw [hsum_apply, ← h.2.2 B hB]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [term, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (continuous_isoActBoundary o (ρ g)).measurable hB]
  have hint_sum : ∀ s : Finset H,
      ∫ w, φ w ∂(∑ g ∈ s, term g) =
        ∑ g ∈ s, μ.prob g * ∫ w, φ (isoActBoundary (ρ g) w) ∂nu := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      haveI := hterm_fin a
      haveI := hsum_fin s
      have hint_a : Integrable φ (term a) :=
        Integrable.of_bound hφ.aestronglyMeasurable C (Filter.Eventually.of_forall hC_all)
      have hint_s : Integrable φ (∑ g ∈ s, term g) :=
        Integrable.of_bound hφ.aestronglyMeasurable C (Filter.Eventually.of_forall hC_all)
      rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure hint_a hint_s, ih]
      congr 1
      simp only [term]
      rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (μ.prob_nonneg a),
        integral_map (continuous_isoActBoundary o (ρ a)).measurable.aemeasurable
          hφ.aestronglyMeasurable]
  have hinv_mem : ∀ g : H, g ∈ μ.support ↔ g⁻¹ ∈ μ.support := fun g => by
    rw [μ.mem_support_iff, μ.mem_support_iff, μ.symm]
  calc ∑ g ∈ μ.support, μ.prob g * ∫ w, φ (isoActBoundary (ρ g)⁻¹ w) ∂nu
      = ∑ g ∈ μ.support, μ.prob g⁻¹ * ∫ w, φ (isoActBoundary (ρ g⁻¹) w) ∂nu := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [μ.symm, map_inv]
    _ = ∑ g ∈ μ.support, μ.prob g * ∫ w, φ (isoActBoundary (ρ g) w) ∂nu := by
        refine Finset.sum_bij (fun g _ => g⁻¹) (fun g hg => (hinv_mem g).mp hg)
          (fun _ _ _ _ heq => inv_injective heq)
          (fun g hg => ⟨g⁻¹, (hinv_mem g).mp hg, inv_inv g⟩)
          (fun _ _ => rfl)
    _ = ∫ w, φ w ∂(∑ g ∈ μ.support, term g) := (hint_sum μ.support).symm
    _ = ∫ w, φ w ∂nu := by rw [← hnu_eq]

private lemma angDist_triangle_le {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) (hBH99 : BH99TitsCAT1Input o) (x y z : VisualBoundary X) :
    angDist o x z ≤ angDist o x y + angDist o y z :=
  hBH99.angDist_triangle x y z

private lemma mem_titsComponent_of_angDist_lt_pi {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) (hBH99 : BH99TitsCAT1Input o) {C : Set (VisualBoundary X)}
    (hC : IsTitsComponent o C) {η w : VisualBoundary X} (hη : η ∈ C)
    (hlt : angDist o w η < Real.pi) : w ∈ C := by
  obtain ⟨ξ₀, rfl⟩ := hC
  change titsDist o ξ₀ η < ⊤ at hη
  change titsDist o ξ₀ w < ⊤
  have hηw : titsDist o η w < ⊤ := by
    have hlt' : angDist o η w < Real.pi := by rwa [angDist_symm]
    rw [hBH99.titsDist_eq_angDist_of_lt_pi η w hlt']
    exact ENNReal.ofReal_lt_top
  have hex_path : ∀ a b : VisualBoundary X, titsDist o a b < ⊤ →
      ∃ (L : ℝ≥0∞) (γ : Set.Icc (0 : ℝ) 1 → VisualBoundary X),
        L < ⊤ ∧
        γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = a ∧
        γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = b ∧
        (∀ t : Set.Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ s : Set.Icc (0 : ℝ) 1, |s.1 - t.1| < δ → angDist o (γ s) (γ t) < ε) ∧
        angCurveLength o γ ≤ L := by
    intro a b hab
    by_contra hno
    have htop : titsDist o a b = ⊤ := by
      rw [titsDist, sInf_eq_top]
      intro L hL
      by_contra hne
      obtain ⟨γ, h0, h1, hcont, hlen⟩ := hL
      exact hno ⟨L, γ, lt_top_iff_ne_top.mpr hne, h0, h1, hcont, hlen⟩
    rw [htop] at hab
    exact lt_irrefl ⊤ hab
  obtain ⟨L₁, γ₁, hL₁_lt, hγ₁_0, hγ₁_1, hγ₁_cont, hγ₁_len⟩ := hex_path ξ₀ η hη
  obtain ⟨L₂, γ₂, hL₂_lt, hγ₂_0, hγ₂_1, hγ₂_cont, hγ₂_len⟩ := hex_path η w hηw
  let γ : Set.Icc (0 : ℝ) 1 → VisualBoundary X := fun t =>
    if h : t.1 ≤ 1 / 2 then
      γ₁ ⟨2 * t.1, by linarith [t.2.1], by linarith⟩
    else
      γ₂ ⟨2 * t.1 - 1, by linarith, by linarith [t.2.2]⟩
  have hγ_0 : γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ξ₀ := by
    have h : (0 : ℝ) ≤ 1 / 2 := by linarith
    simp only [γ, dif_pos h]
    have heq : (⟨2 * (0 : ℝ), by linarith, by linarith⟩ : Set.Icc (0 : ℝ) 1) =
        ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by ext; ring
    rw [heq, hγ₁_0]
  have hγ_1 : γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = w := by
    have h : ¬ (1 : ℝ) ≤ 1 / 2 := by linarith
    simp only [γ, dif_neg h]
    have heq : (⟨2 * (1 : ℝ) - 1, by linarith, by linarith⟩ : Set.Icc (0 : ℝ) 1) =
        ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by ext; ring
    rw [heq, hγ₂_1]
  have hγ_cont : ∀ t : Set.Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ s : Set.Icc (0 : ℝ) 1, |s.1 - t.1| < δ → angDist o (γ s) (γ t) < ε := by
    intro t ε hε
    by_cases ht_lt : t.1 < 1 / 2
    · obtain ⟨δ₁, hδ₁, h1⟩ := hγ₁_cont ⟨2 * t.1, by linarith [t.2.1], by linarith⟩ ε hε
      refine ⟨min (δ₁ / 2) (1 / 2 - t.1), lt_min (half_pos hδ₁) (by linarith), fun s hs => ?_⟩
      have hs_le : s.1 ≤ 1 / 2 := by
        have := (abs_lt.mp (lt_of_lt_of_le hs (min_le_right _ _))).2
        linarith
      have hdiff : |2 * s.1 - 2 * t.1| < δ₁ := by
        have := abs_lt.mp (lt_of_lt_of_le hs (min_le_left _ _))
        rw [abs_lt]; constructor <;> linarith
      simp only [γ, dif_pos hs_le, dif_pos ht_lt.le]
      exact h1 ⟨2 * s.1, by linarith [s.2.1], by linarith⟩ hdiff
    · by_cases ht_eq : t.1 = 1 / 2
      · obtain ⟨δ₁, hδ₁, h1⟩ := hγ₁_cont ⟨1, right_mem_Icc.mpr zero_le_one⟩ ε hε
        obtain ⟨δ₂, hδ₂, h2⟩ := hγ₂_cont ⟨0, left_mem_Icc.mpr zero_le_one⟩ ε hε
        refine ⟨min (δ₁ / 2) (δ₂ / 2), lt_min (half_pos hδ₁) (half_pos hδ₂), fun s hs => ?_⟩
        have hγt : γ t = η := by
          simp only [γ, dif_pos ht_eq.le]
          have heq : (⟨2 * t.1, by linarith [t.2.1], by linarith⟩ : Set.Icc (0 : ℝ) 1) =
              ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by ext; linarith
          rw [heq, hγ₁_1]
        rw [hγt]
        by_cases hs_le : s.1 ≤ 1 / 2
        · simp only [γ, dif_pos hs_le]
          rw [← hγ₁_1]
          have hdiff : |2 * s.1 - 1| < δ₁ := by
            have := abs_lt.mp (lt_of_lt_of_le hs (min_le_left _ _))
            rw [abs_lt]; constructor <;> linarith
          exact h1 ⟨2 * s.1, by linarith [s.2.1], by linarith⟩ hdiff
        · simp only [γ, dif_neg hs_le]
          rw [← hγ₂_0]
          have hdiff : |(2 * s.1 - 1) - 0| < δ₂ := by
            have := abs_lt.mp (lt_of_lt_of_le hs (min_le_right _ _))
            rw [abs_lt]; constructor <;> linarith
          exact h2 ⟨2 * s.1 - 1, by linarith, by linarith [s.2.2]⟩ hdiff
      · have ht_gt : 1 / 2 < t.1 := lt_of_le_of_ne (le_of_not_gt ht_lt) (Ne.symm ht_eq)
        obtain ⟨δ₂, hδ₂, h2⟩ := hγ₂_cont ⟨2 * t.1 - 1, by linarith, by linarith [t.2.2]⟩ ε hε
        refine ⟨min (δ₂ / 2) (t.1 - 1 / 2), lt_min (half_pos hδ₂) (by linarith), fun s hs => ?_⟩
        have hs_gt : ¬ s.1 ≤ 1 / 2 := by
          have := (abs_lt.mp (lt_of_lt_of_le hs (min_le_right _ _))).1
          linarith
        have hdiff : |(2 * s.1 - 1) - (2 * t.1 - 1)| < δ₂ := by
          have := abs_lt.mp (lt_of_lt_of_le hs (min_le_left _ _))
          rw [abs_lt]; constructor <;> linarith
        simp only [γ, dif_neg hs_gt, dif_neg (not_le_of_gt ht_gt)]
        exact h2 ⟨2 * s.1 - 1, by linarith, by linarith [s.2.2]⟩ hdiff
  have hγ_len : angCurveLength o γ ≤ L₁ + L₂ := by
    unfold angCurveLength
    refine iSup_le fun n => iSup_le fun p => ?_
    split_ifs with hp
    · let p₁ : Fin (n + 1) → Set.Icc (0 : ℝ) 1 := fun i =>
        ⟨min (2 * (p i).1) 1, le_min (by linarith [(p i).2.1]) zero_le_one, min_le_right _ _⟩
      let p₂ : Fin (n + 1) → Set.Icc (0 : ℝ) 1 := fun i =>
        ⟨max (2 * (p i).1 - 1) 0, le_max_right _ _, max_le (by linarith [(p i).2.2]) zero_le_one⟩
      have hp₁ : Monotone p₁ := fun i j hij => by
        change min (2 * (p i).1) 1 ≤ min (2 * (p j).1) 1
        exact min_le_min_right 1 (by linarith [show (p i).1 ≤ (p j).1 from hp hij])
      have hp₂ : Monotone p₂ := fun i j hij => by
        change max (2 * (p i).1 - 1) 0 ≤ max (2 * (p j).1 - 1) 0
        exact max_le_max_right 0 (by linarith [show (p i).1 ≤ (p j).1 from hp hij])
      have hterm : ∀ i : Fin n,
          ENNReal.ofReal (angDist o (γ (p i.castSucc)) (γ (p i.succ))) ≤
            ENNReal.ofReal (angDist o (γ₁ (p₁ i.castSucc)) (γ₁ (p₁ i.succ))) +
            ENNReal.ofReal (angDist o (γ₂ (p₂ i.castSucc)) (γ₂ (p₂ i.succ))) := by
        intro i
        have hab : (p i.castSucc).1 ≤ (p i.succ).1 := hp (show i.castSucc ≤ i.succ from Nat.le_succ i.1)
        by_cases hb : (p i.succ).1 ≤ 1 / 2
        · have ha : (p i.castSucc).1 ≤ 1 / 2 := hab.trans hb
          have h1 : γ (p i.castSucc) = γ₁ (p₁ i.castSucc) := by
            simp only [γ, dif_pos ha, p₁]
            congr 1; ext; exact (min_eq_left (by linarith)).symm
          have h2 : γ (p i.succ) = γ₁ (p₁ i.succ) := by
            simp only [γ, dif_pos hb, p₁]
            congr 1; ext; exact (min_eq_left (by linarith)).symm
          rw [h1, h2]
          exact le_self_add
        · by_cases ha : (p i.castSucc).1 ≤ 1 / 2
          · have h1 : γ (p i.castSucc) = γ₁ (p₁ i.castSucc) := by
              simp only [γ, dif_pos ha, p₁]
              congr 1; ext; exact (min_eq_left (by linarith)).symm
            have h1' : γ₁ (p₁ i.succ) = η := by
              have heq : p₁ i.succ = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
                ext; exact min_eq_right (by linarith)
              rw [heq, hγ₁_1]
            have h2' : γ₂ (p₂ i.castSucc) = η := by
              have heq : p₂ i.castSucc = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
                ext; exact max_eq_right (by linarith)
              rw [heq, hγ₂_0]
            have h2 : γ (p i.succ) = γ₂ (p₂ i.succ) := by
              simp only [γ, dif_neg hb, p₂]
              congr 1; ext; exact (max_eq_left (by linarith)).symm
            rw [h1, h2, h1', h2']
            rw [← ENNReal.ofReal_add (angDist_nonneg o _ _) (angDist_nonneg o _ _)]
            exact ENNReal.ofReal_le_ofReal (angDist_triangle_le o hBH99 _ η _)
          · have h1 : γ (p i.castSucc) = γ₂ (p₂ i.castSucc) := by
              simp only [γ, dif_neg ha, p₂]
              congr 1; ext; exact (max_eq_left (by linarith)).symm
            have h2 : γ (p i.succ) = γ₂ (p₂ i.succ) := by
              simp only [γ, dif_neg hb, p₂]
              congr 1; ext; exact (max_eq_left (by linarith)).symm
            rw [h1, h2]
            exact le_add_self
      calc ∑ i : Fin n, ENNReal.ofReal (angDist o (γ (p i.castSucc)) (γ (p i.succ)))
          ≤ ∑ i : Fin n, (ENNReal.ofReal (angDist o (γ₁ (p₁ i.castSucc)) (γ₁ (p₁ i.succ))) +
              ENNReal.ofReal (angDist o (γ₂ (p₂ i.castSucc)) (γ₂ (p₂ i.succ)))) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = (∑ i : Fin n, ENNReal.ofReal (angDist o (γ₁ (p₁ i.castSucc)) (γ₁ (p₁ i.succ)))) +
            (∑ i : Fin n, ENNReal.ofReal (angDist o (γ₂ (p₂ i.castSucc)) (γ₂ (p₂ i.succ)))) :=
            Finset.sum_add_distrib
        _ ≤ angCurveLength o γ₁ + angCurveLength o γ₂ := by
            refine add_le_add ?_ ?_
            · refine le_trans ?_ (le_iSup (fun m => ⨆ q : Fin (m + 1) → Set.Icc (0 : ℝ) 1,
                if Monotone q then
                  ∑ i : Fin m, ENNReal.ofReal (angDist o (γ₁ (q i.castSucc)) (γ₁ (q i.succ)))
                else 0) n)
              refine le_trans ?_ (le_iSup (fun q : Fin (n + 1) → Set.Icc (0 : ℝ) 1 =>
                if Monotone q then
                  ∑ i : Fin n, ENNReal.ofReal (angDist o (γ₁ (q i.castSucc)) (γ₁ (q i.succ)))
                else 0) p₁)
              rw [if_pos hp₁]
            · refine le_trans ?_ (le_iSup (fun m => ⨆ q : Fin (m + 1) → Set.Icc (0 : ℝ) 1,
                if Monotone q then
                  ∑ i : Fin m, ENNReal.ofReal (angDist o (γ₂ (q i.castSucc)) (γ₂ (q i.succ)))
                else 0) n)
              refine le_trans ?_ (le_iSup (fun q : Fin (n + 1) → Set.Icc (0 : ℝ) 1 =>
                if Monotone q then
                  ∑ i : Fin n, ENNReal.ofReal (angDist o (γ₂ (q i.castSucc)) (γ₂ (q i.succ)))
                else 0) p₂)
              rw [if_pos hp₂]
        _ ≤ L₁ + L₂ := add_le_add hγ₁_len hγ₂_len
    · exact zero_le
  have hle : titsDist o ξ₀ w ≤ L₁ + L₂ :=
    sInf_le ⟨γ, hγ_0, hγ_1, hγ_cont, hγ_len⟩
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hL₁_lt, hL₂_lt⟩)

private lemma isGeodConvex_iff {X : Type*} [MetricSpace X] [CompleteCAT0Space X] {C : Set X} :
    IsGeodConvex C ↔
      ∀ x ∈ C, ∀ y ∈ C, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ b : X, IsPointAt x y u b → b ∈ C :=
  Iff.rfl

private lemma isPointAt_zero {X : Type*} [PseudoMetricSpace X] (x y : X) :
    IsPointAt x y 0 x := by
  intro z
  simp

private lemma isPointAt_one {X : Type*} [PseudoMetricSpace X] (x y : X) :
    IsPointAt x y 1 y := by
  intro z
  simp

private lemma dist_of_isPointAt {X : Type*} [PseudoMetricSpace X] {x y a : X} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : IsPointAt x y t a) :
    dist x a = t * dist x y ∧ dist a y = (1 - t) * dist x y := by
  have hd_nn : 0 ≤ dist x y := dist_nonneg
  have hxa_le : dist x a ≤ t * dist x y := by
    have h1 := ha x
    rw [dist_self] at h1
    have hsq : dist x a ^ 2 ≤ (t * dist x y) ^ 2 := by
      linarith [show (1 - t) * (0 : ℝ) ^ 2 + t * dist x y ^ 2 - t * (1 - t) * dist x y ^ 2 =
        (t * dist x y) ^ 2 by ring]
    by_contra hlt
    nlinarith [lt_of_not_ge hlt, dist_nonneg (x := x) (y := a), mul_nonneg ht0 hd_nn]
  have hay_le : dist a y ≤ (1 - t) * dist x y := by
    have h2 := ha y
    rw [dist_self, dist_comm y x, dist_comm y a] at h2
    have hsq : dist a y ^ 2 ≤ ((1 - t) * dist x y) ^ 2 := by
      linarith [show (1 - t) * dist x y ^ 2 + t * (0 : ℝ) ^ 2 - t * (1 - t) * dist x y ^ 2 =
        ((1 - t) * dist x y) ^ 2 by ring]
    by_contra hlt
    nlinarith [lt_of_not_ge hlt, dist_nonneg (x := a) (y := y),
      mul_nonneg (sub_nonneg.mpr ht1) hd_nn]
  have htri := dist_triangle x a y
  exact ⟨by linarith, by linarith⟩

private lemma dist_between_isPointAt {X : Type*} [PseudoMetricSpace X] {x y a b : X} {s t : ℝ}
    (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1)
    (ha : IsPointAt x y s a) (hb : IsPointAt x y t b) :
    dist a b = (t - s) * dist x y := by
  obtain ⟨hxa, hay⟩ := dist_of_isPointAt hs0 (hst.trans ht1) ha
  obtain ⟨hxb, _⟩ := dist_of_isPointAt (hs0.trans hst) ht1 hb
  have hge : (t - s) * dist x y ≤ dist a b := by
    have htri := dist_triangle x a b
    linarith
  have hle : dist a b ≤ (t - s) * dist x y := by
    have h := hb a
    rw [dist_comm a x, hxa, hay] at h
    have hsq : dist a b ^ 2 ≤ ((t - s) * dist x y) ^ 2 := by
      linarith [show (1 - t) * (s * dist x y) ^ 2 + t * ((1 - s) * dist x y) ^ 2 -
          t * (1 - t) * dist x y ^ 2 = ((t - s) * dist x y) ^ 2 by ring]
    by_contra hlt
    nlinarith [lt_of_not_ge hlt, dist_nonneg (x := a) (y := b),
      mul_nonneg (sub_nonneg.mpr hst) (dist_nonneg (x := x) (y := y))]
  exact le_antisymm hle hge

private lemma isPointAt_mid_of_isPointAt {X : Type*} [PseudoMetricSpace X] {x y a b m : X}
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1)
    (ha : IsPointAt x y s a) (hb : IsPointAt x y t b) (hm : IsPointAt a b (1 / 2) m) :
    IsPointAt x y ((s + t) / 2) m := by
  have hab := dist_between_isPointAt hs0 hst ht1 ha hb
  intro z
  have h1 := hm z
  have h2 := ha z
  have h3 := hb z
  rw [hab] at h1
  have hcomb : dist z m ^ 2 ≤
      (1 - 1 / 2) * ((1 - s) * dist z x ^ 2 + s * dist z y ^ 2 - s * (1 - s) * dist x y ^ 2) +
      (1 / 2) * ((1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2) -
      (1 / 2) * (1 - 1 / 2) * ((t - s) * dist x y) ^ 2 := by
    linarith
  linarith [show
    (1 - 1 / 2) * ((1 - s) * dist z x ^ 2 + s * dist z y ^ 2 - s * (1 - s) * dist x y ^ 2) +
    (1 / 2) * ((1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2) -
    (1 / 2) * (1 - 1 / 2) * ((t - s) * dist x y) ^ 2 =
    (1 - (s + t) / 2) * dist z x ^ 2 + (s + t) / 2 * dist z y ^ 2 -
      (s + t) / 2 * (1 - (s + t) / 2) * dist x y ^ 2 by ring]

private lemma exists_isPointAt_local {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    (x y : X) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∃ b : X, IsPointAt x y u b := by
  let State := { p : X × X × ℝ × ℝ //
    0 ≤ p.2.2.1 ∧ p.2.2.1 ≤ u ∧ u ≤ p.2.2.2 ∧ p.2.2.2 ≤ 1 ∧
    IsPointAt x y p.2.2.1 p.1 ∧ IsPointAt x y p.2.2.2 p.2.1 }
  let step : State → State := fun s =>
    if h : u ≤ (s.1.2.2.1 + s.1.2.2.2) / 2 then
      ⟨(s.1.1, (CompleteCAT0Space.exists_mid s.1.1 s.1.2.1).choose, s.1.2.2.1,
        (s.1.2.2.1 + s.1.2.2.2) / 2),
        s.2.1, s.2.2.1, h, by linarith [s.2.2.1, s.2.2.2.1, s.2.2.2.2.1],
        s.2.2.2.2.2.1,
        isPointAt_mid_of_isPointAt s.2.1 (s.2.2.1.trans s.2.2.2.1) s.2.2.2.2.1
          s.2.2.2.2.2.1 s.2.2.2.2.2.2 (CompleteCAT0Space.exists_mid s.1.1 s.1.2.1).choose_spec⟩
    else
      ⟨((CompleteCAT0Space.exists_mid s.1.1 s.1.2.1).choose, s.1.2.1,
        (s.1.2.2.1 + s.1.2.2.2) / 2, s.1.2.2.2),
        by linarith [s.2.1, s.2.2.1, s.2.2.2.1], le_of_not_ge h,
        s.2.2.2.1, s.2.2.2.2.1,
        isPointAt_mid_of_isPointAt s.2.1 (s.2.2.1.trans s.2.2.2.1) s.2.2.2.2.1
          s.2.2.2.2.2.1 s.2.2.2.2.2.2 (CompleteCAT0Space.exists_mid s.1.1 s.1.2.1).choose_spec,
        s.2.2.2.2.2.2⟩
  let init : State :=
    ⟨(x, y, 0, 1), le_rfl, hu0, hu1, le_rfl, isPointAt_zero x y, isPointAt_one x y⟩
  let seq : ℕ → State := Nat.rec init (fun _ s => step s)
  let a : ℕ → X := fun n => (seq n).1.1
  let l : ℕ → ℝ := fun n => (seq n).1.2.2.1
  let r : ℕ → ℝ := fun n => (seq n).1.2.2.2
  have hwidth : ∀ n : ℕ, r n - l n = (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp [r, l, seq, init]
    | succ k ih =>
      change (step (seq k)).1.2.2.2 - (step (seq k)).1.2.2.1 = (1 / 2 : ℝ) ^ (k + 1)
      dsimp only [step]
      split_ifs <;> rw [pow_succ] <;> linarith
  have hl_mono : Monotone l := by
    refine monotone_nat_of_le_succ fun n => ?_
    change l n ≤ (step (seq n)).1.2.2.1
    dsimp only [step]
    split_ifs
    · exact le_rfl
    · linarith [(seq n).2.2.1, (seq n).2.2.2.1]
  have h2pow : ∀ n : ℕ, ((n : ℝ) + 1) ≤ (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
  have hpow_le_div : ∀ n : ℕ, (1 / 2 : ℝ) ^ n ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have h1 : (1 / 2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by rw [one_div, inv_pow, one_div]
    rw [h1]
    exact one_div_le_one_div_of_le (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)
      (h2pow n)
  have hpow_anti : ∀ m k : ℕ, (1 / 2 : ℝ) ^ (m + k) ≤ (1 / 2 : ℝ) ^ m := by
    intro m k
    induction k with
    | zero => simp
    | succ j ih =>
      rw [Nat.add_succ, pow_succ]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + j) := pow_nonneg (by linarith) _
      linarith
  have hca : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hd1 : (0 : ℝ) < dist x y + 1 := by linarith [dist_nonneg (x := x) (y := y)]
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε hd1)
    have hN_lt : (1 / 2 : ℝ) ^ N * dist x y < ε := by
      have h1 : (1 / 2 : ℝ) ^ N < ε / (dist x y + 1) := lt_of_le_of_lt (hpow_le_div N) hN
      have h2 : (1 / 2 : ℝ) ^ N * (dist x y + 1) < ε := (lt_div_iff₀ hd1).mp h1
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2) N]
    refine ⟨N, fun m hm n hn => ?_⟩
    have hbound : ∀ p q : ℕ, N ≤ p → p ≤ q → dist (a p) (a q) < ε := by
      intro p q hp hpq
      have hlpq : l p ≤ l q := hl_mono hpq
      have hdist_eq : dist (a p) (a q) = (l q - l p) * dist x y :=
        dist_between_isPointAt (seq p).2.1 hlpq
          (((seq q).2.2.1.trans (seq q).2.2.2.1).trans (seq q).2.2.2.2.1)
          (seq p).2.2.2.2.2.1 (seq q).2.2.2.2.2.1
      have hdiff_le : l q - l p ≤ (1 / 2 : ℝ) ^ p := by
        have h1 : l q ≤ u := (seq q).2.2.1
        have h2 : u ≤ r p := (seq p).2.2.2.1
        have h3 := hwidth p
        linarith
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
      have hpow_le : (1 / 2 : ℝ) ^ (N + k) ≤ (1 / 2 : ℝ) ^ N := hpow_anti N k
      calc dist (a (N + k)) (a q) = (l q - l (N + k)) * dist x y := hdist_eq
        _ ≤ (1 / 2 : ℝ) ^ (N + k) * dist x y := mul_le_mul_of_nonneg_right hdiff_le dist_nonneg
        _ ≤ (1 / 2 : ℝ) ^ N * dist x y := mul_le_mul_of_nonneg_right hpow_le dist_nonneg
        _ < ε := hN_lt
    rcases le_total m n with hmn | hnm
    · exact hbound m n hm hmn
    · rw [dist_comm]; exact hbound n m hn hnm
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hca
  have hl_tend : Tendsto l atTop (𝓝 u) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h1 : (1 / 2 : ℝ) ^ (N + k) < ε :=
      lt_of_le_of_lt ((hpow_anti N k).trans (hpow_le_div N)) hN
    have h2 : l (N + k) ≤ u := (seq (N + k)).2.2.1
    have h3 : u ≤ r (N + k) := (seq (N + k)).2.2.2.1
    have h4 := hwidth (N + k)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine ⟨b, fun z => ?_⟩
  have hdist_tend : Tendsto (fun n => dist z (a n)) atTop (𝓝 (dist z b)) :=
    ((continuous_const.dist continuous_id).continuousAt.tendsto).comp hb
  have hlhs : Tendsto (fun n => dist z (a n) ^ 2) atTop (𝓝 (dist z b ^ 2)) := by
    have h := hdist_tend.mul hdist_tend
    rw [← sq] at h
    exact h.congr fun n => (sq _).symm
  have hrhs : Tendsto (fun n =>
      (1 - l n) * dist z x ^ 2 + l n * dist z y ^ 2 - l n * (1 - l n) * dist x y ^ 2)
      atTop (𝓝 ((1 - u) * dist z x ^ 2 + u * dist z y ^ 2 - u * (1 - u) * dist x y ^ 2)) :=
    (((tendsto_const_nhds.sub hl_tend).mul_const _).add (hl_tend.mul_const _)).sub
      ((hl_tend.mul (tendsto_const_nhds.sub hl_tend)).mul_const _)
  exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun n => (seq n).2.2.2.2.2.1 z)

private lemma isPointAt_segPoint_of_le {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    (o x : X) {r : ℝ} (hr : 0 ≤ r) (hrd : r ≤ dist o x) (hd : 0 < dist o x) :
    IsPointAt o x (r / dist o x) (segPoint o x r) := by
  have hu0 : 0 ≤ r / dist o x := div_nonneg hr hd.le
  have hu1 : r / dist o x ≤ 1 := (div_le_one hd).mpr hrd
  have hmin : min 1 (max 0 (r / dist o x)) = r / dist o x := by
    rw [max_eq_right hu0, min_eq_right hu1]
  have hex : ∃ b : X, IsPointAt o x (r / dist o x) b := exists_isPointAt_local o x hu0 hu1
  unfold segPoint
  rw [if_neg hd.ne', hmin, dif_pos hex]
  exact hex.choose_spec

private lemma isPointAt_rayFrom_local {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) (ξ : VisualBoundary X) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : 0 < t) : IsPointAt o (rayFrom o ξ t) (s / t) (rayFrom o ξ s) := by
  have hd : dist o (rayFrom o ξ t) = t := dist_base_rayFrom o ξ ht.le
  have hseg : segPoint o (rayFrom o ξ t) s = rayFrom o ξ s := segPoint_rayFrom o ξ hs hst
  have h := isPointAt_segPoint_of_le o (rayFrom o ξ t) hs (by linarith) (by linarith)
  rwa [hd, hseg] at h

private lemma segPoint_mem_of_geodConvex {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    {C : Set X} (hC : IsGeodConvex C) {x y : X} (hx : x ∈ C) (hy : y ∈ C)
    {r : ℝ} (_hr : 0 ≤ r) : segPoint x y r ∈ C := by
  unfold segPoint
  split_ifs with h0 h1
  · exact hx
  · have hu : min 1 (max 0 (r / dist x y)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
    exact hC x hx y hy _ hu h1.choose h1.choose_spec
  · exact hx

private lemma mem_idealBoundary_of_rayFrom {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] {C : Set X} {x : X} {η : VisualBoundary X}
    (h : ∀ t : ℝ, 0 ≤ t → rayFrom x η t ∈ C) : η ∈ idealBoundary C := by
  refine ⟨rayFromRay x η, fun t ht => ?_, rayFromRay_mk x η⟩
  rw [← congrFun (rayFrom_eq_rayFromRay x η) t]
  exact h t ht

private lemma idealBoundary_mono {X : Type*} [MetricSpace X] {A B : Set X} (h : A ⊆ B) :
    idealBoundary A ⊆ idealBoundary B := by
  rintro ξ ⟨r, hr, hmk⟩
  exact ⟨r, fun t ht => h (hr t ht), hmk⟩

private lemma isoActBoundary_inv_cancel {X : Type*} [PseudoMetricSpace X]
    (g : X ≃ᵢ X) (ξ : VisualBoundary X) :
    isoActBoundary g⁻¹ (isoActBoundary g ξ) = ξ := by
  have hcancel : ∀ x : X, g⁻¹ (g x) = x := fun x => by
    have h1 : (g⁻¹ * g) x = g⁻¹ (g x) := by rw [IsometryEquiv.coe_mul]; rfl
    rw [← h1, inv_mul_cancel]
    rfl
  refine Quotient.inductionOn ξ fun r => ?_
  apply Quotient.sound
  refine ⟨0, fun t _ => ?_⟩
  change dist (g⁻¹ (g (r.toFun t))) (r.toFun t) ≤ 0
  rw [hcancel, dist_self]

private lemma isoActBoundary_cancel_inv {X : Type*} [PseudoMetricSpace X]
    (g : X ≃ᵢ X) (ξ : VisualBoundary X) :
    isoActBoundary g (isoActBoundary g⁻¹ ξ) = ξ := by
  have hcancel : ∀ x : X, g (g⁻¹ x) = x := fun x => by
    have h1 : (g * g⁻¹) x = g (g⁻¹ x) := by rw [IsometryEquiv.coe_mul]; rfl
    rw [← h1, mul_inv_cancel]
    rfl
  refine Quotient.inductionOn ξ fun r => ?_
  apply Quotient.sound
  refine ⟨0, fun t _ => ?_⟩
  change dist (g (g⁻¹ (r.toFun t))) (r.toFun t) ≤ 0
  rw [hcancel, dist_self]

private lemma exists_subseq_tendsto_segPoint_of_dist_atTop {X : Type*} [MetricSpace X]
    [CompleteCAT0Space X] [ProperSpace X] (o : X) (p : ℕ → X)
    (hdist : Tendsto (fun n => dist o (p n)) atTop atTop) :
    ∃ (η : VisualBoundary X) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ n : ℕ, Tendsto (fun k => segPoint o (p (φ k)) (n : ℝ)) atTop (𝓝 (rayFrom o η (n : ℝ))) := by
  letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
  haveI : CompactSpace (VisualCompactification X) := compactSpace_visualCompactTopology o
  haveI : SecondCountableTopology (VisualCompactification X) :=
    secondCountable_visualCompactTopology o
  obtain ⟨z, _, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (VisualCompactification X))).isSeqCompact
      (x := fun n => (Sum.inl (p n) : VisualCompactification X)) (fun _ => Set.mem_univ _)
  have h_eval : ∀ n : ℕ,
      Tendsto (fun k => segPoint o (p (φ k)) (n : ℝ)) atTop (𝓝 (radialPoint o z (n : ℝ))) := by
    intro n
    have hcont : Continuous (fun w : VisualCompactification X => (visualBallEmbed o w n).1) :=
      continuous_subtype_val.comp ((continuous_apply n).comp (isClosedEmbedding_visualBallEmbed o).continuous)
    exact (hcont.continuousAt.tendsto).comp hφ_tend
  cases z with
  | inl y =>
    exfalso
    obtain ⟨N, hN⟩ := exists_nat_gt (dist o y + 1)
    have hlim1 : Tendsto (fun k => dist o (segPoint o (p (φ k)) (N : ℝ))) atTop
        (𝓝 (dist o (segPoint o y (N : ℝ)))) :=
      ((continuous_const.dist continuous_id).continuousAt.tendsto).comp (h_eval N)
    have hlim2 : Tendsto (fun k => dist o (segPoint o (p (φ k)) (N : ℝ))) atTop (𝓝 (N : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(hdist.comp hφ_mono.tendsto_atTop).eventually
        (Filter.eventually_ge_atTop (N : ℝ))] with k hk
      have hk' : (N : ℝ) ≤ dist o (p (φ k)) := hk
      symm
      rw [dist_segPoint_left o (p (φ k)) (Nat.cast_nonneg N), min_eq_left hk']
    have heq : dist o (segPoint o y (N : ℝ)) = (N : ℝ) := tendsto_nhds_unique hlim1 hlim2
    rw [dist_segPoint_left o y (Nat.cast_nonneg N)] at heq
    have hle : min (N : ℝ) (dist o y) ≤ dist o y := min_le_right _ _
    linarith
  | inr η =>
    exact ⟨η, φ, hφ_mono, h_eval⟩

private lemma mk_geodesicLine_from_rays {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] {V : Set X} (x₀ : X) (ξ ζ : VisualBoundary X)
    (h1 : ∀ s : ℝ, 0 ≤ s → rayFrom x₀ ξ s ∈ V)
    (h2 : ∀ s : ℝ, 0 ≤ s → rayFrom x₀ ζ s ∈ V)
    (hdist : ∀ s : ℝ, 0 ≤ s → dist (rayFrom x₀ ξ s) (rayFrom x₀ ζ s) = 2 * s) :
    ∃ c : GeodesicLine X, (∀ t : ℝ, c.toFun t ∈ V) ∧
      c.posEndpoint = ξ ∧ c.negEndpoint = ζ := by
  have hcross : ∀ s u : ℝ, 0 ≤ s → 0 ≤ u →
      dist (rayFrom x₀ ξ s) (rayFrom x₀ ζ u) = s + u := by
    intro s u hs hu
    have hupper : dist (rayFrom x₀ ξ s) (rayFrom x₀ ζ u) ≤ s + u := by
      have htri := dist_triangle (rayFrom x₀ ξ s) x₀ (rayFrom x₀ ζ u)
      rw [dist_comm (rayFrom x₀ ξ s) x₀, dist_base_rayFrom x₀ ξ hs, dist_base_rayFrom x₀ ζ hu] at htri
      exact htri
    have hlower : s + u ≤ dist (rayFrom x₀ ξ s) (rayFrom x₀ ζ u) := by
      set R := max s u
      have hR_ge_s : s ≤ R := le_max_left s u
      have hR_ge_u : u ≤ R := le_max_right s u
      have hR_nn : 0 ≤ R := hs.trans hR_ge_s
      have h2R := hdist R hR_nn
      have htri1 := dist_triangle (rayFrom x₀ ξ R) (rayFrom x₀ ξ s) (rayFrom x₀ ζ R)
      have htri2 := dist_triangle (rayFrom x₀ ξ s) (rayFrom x₀ ζ u) (rayFrom x₀ ζ R)
      have hd1 : dist (rayFrom x₀ ξ R) (rayFrom x₀ ξ s) = R - s := by
        rw [rayFrom_isometric x₀ ξ hR_nn hs, abs_of_nonneg (by linarith)]
      have hd2 : dist (rayFrom x₀ ζ u) (rayFrom x₀ ζ R) = R - u := by
        rw [rayFrom_isometric x₀ ζ hu hR_nn, abs_of_nonpos (by linarith)]
        ring
      linarith
    exact le_antisymm hupper hlower
  let c : GeodesicLine X :=
    { toFun := fun t => if 0 ≤ t then rayFrom x₀ ξ t else rayFrom x₀ ζ (-t)
      isometric := fun s t => by
        by_cases hs : 0 ≤ s <;> by_cases ht : 0 ≤ t
        · simp only [if_pos hs, if_pos ht]
          exact rayFrom_isometric x₀ ξ hs ht
        · simp only [if_pos hs, if_neg ht]
          have hu : 0 ≤ -t := by linarith
          rw [hcross s (-t) hs hu, abs_of_nonneg (by linarith)]
          ring
        · simp only [if_neg hs, if_pos ht]
          have hu : 0 ≤ -s := by linarith
          rw [dist_comm, hcross t (-s) ht hu, abs_of_nonpos (by linarith)]
          ring
        · simp only [if_neg hs, if_neg ht]
          have hs' : 0 ≤ -s := by linarith
          have ht' : 0 ≤ -t := by linarith
          rw [rayFrom_isometric x₀ ζ hs' ht']
          have heq : -s - -t = -(s - t) := by ring
          rw [heq, abs_neg] }
  refine ⟨c, ?_, ?_, ?_⟩
  · intro t
    change (if 0 ≤ t then rayFrom x₀ ξ t else rayFrom x₀ ζ (-t)) ∈ V
    split_ifs with ht
    · exact h1 t ht
    · exact h2 (-t) (by linarith)
  · rw [← rayFromRay_mk x₀ ξ]
    apply Quotient.sound
    refine ⟨0, fun t ht => ?_⟩
    change dist (if 0 ≤ t then rayFrom x₀ ξ t else rayFrom x₀ ζ (-t)) ((rayFromRay x₀ ξ).toFun t) ≤ 0
    rw [if_pos ht, congrFun (rayFrom_eq_rayFromRay x₀ ξ).symm t, dist_self]
  · rw [← rayFromRay_mk x₀ ζ]
    apply Quotient.sound
    refine ⟨0, fun t ht => ?_⟩
    change dist (if 0 ≤ -t then rayFrom x₀ ξ (-t) else rayFrom x₀ ζ (- -t)) ((rayFromRay x₀ ζ).toFun t) ≤ 0
    by_cases ht0 : t = 0
    · subst ht0
      rw [neg_zero, if_pos le_rfl, rayFrom_zero, rayFromRay_zero, dist_self]
    · have hneg : ¬ 0 ≤ -t := by
        have hpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        linarith
      rw [if_neg hneg, neg_neg, congrFun (rayFrom_eq_rayFromRay x₀ ζ).symm t, dist_self]

/-! ### General topological & analytic helper lemmas -/

private lemma measurable_of_lowerSemicontinuous {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] {f : α → ℝ} (hf : LowerSemicontinuous f) :
    Measurable f :=
  measurable_of_Ioi fun a => (isOpen_iff_mem_nhds.mpr fun x hx => hf x a hx).measurableSet

private lemma exists_isMinOn_of_lowerSemicontinuous {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (f : α → ℝ) (hf : LowerSemicontinuous f) :
    ∃ x₀ ∈ K, ∀ x ∈ K, f x₀ ≤ f x := by
  -- Step 1: `f` is bounded below on `K` by finite subcover of `{x | -(n : ℝ) < f x}`
  have hbdd : BddBelow (f '' K) := by
    let V : ℕ → Set α := fun n => {x : α | -(n : ℝ) < f x}
    have hV_open : ∀ n, IsOpen (V n) := fun n =>
      isOpen_iff_mem_nhds.mpr fun x hx => hf x _ hx
    have hV_cov : K ⊆ ⋃ n : ℕ, V n := by
      intro x _
      obtain ⟨n, hn⟩ := exists_nat_gt (-f x)
      exact Set.mem_iUnion.mpr ⟨n, by simp only [V, Set.mem_setOf_eq]; linarith⟩
    obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover V hV_open hV_cov
    refine ⟨-(∑ n ∈ t, n : ℕ), ?_⟩
    rintro _ ⟨x, hxK, rfl⟩
    have hmem := ht hxK
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨n, hn_mem, hxn⟩ := hmem
    have hn_le : n ≤ ∑ k ∈ t, k :=
      Finset.single_le_sum (f := fun k : ℕ => k) (fun _ _ => Nat.zero_le _) hn_mem
    have hcast : (n : ℝ) ≤ ((∑ k ∈ t, k : ℕ) : ℝ) := Nat.cast_le.mpr hn_le
    simp only [V, Set.mem_setOf_eq] at hxn
    linarith
  -- Step 2: `f` attains `m = sInf (f '' K)` on `K`
  set m := sInf (f '' K)
  have hex : ∃ x₀ ∈ K, f x₀ ≤ m := by
    by_contra hno
    have hall : ∀ x ∈ K, m < f x := fun x hx => lt_of_not_ge fun hle => hno ⟨x, hx, hle⟩
    let U : ℕ → Set α := fun n => {x : α | m + 1 / ((n : ℝ) + 1) < f x}
    have hU_open : ∀ n, IsOpen (U n) := fun n =>
      isOpen_iff_mem_nhds.mpr fun x hx => hf x _ hx
    have hU_cov : K ⊆ ⋃ n : ℕ, U n := by
      intro x hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (hall x hx))
      exact Set.mem_iUnion.mpr ⟨n, by simp only [U, Set.mem_setOf_eq]; linarith⟩
    obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover U hU_open hU_cov
    set N : ℕ := ∑ n ∈ t, n
    have hN_lb : m + 1 / ((N : ℝ) + 1) ≤ m := by
      apply le_csInf (hK_ne.image f)
      rintro _ ⟨x, hxK, rfl⟩
      have hmem := ht hxK
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨n, hn_mem, hxn⟩ := hmem
      have hn_le : n ≤ N :=
        Finset.single_le_sum (f := fun k : ℕ => k) (fun _ _ => Nat.zero_le _) hn_mem
      have hdiv : 1 / ((N : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
        apply one_div_le_one_div_of_le
        · have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith
        · have : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn_le
          linarith
      simp only [U, Set.mem_setOf_eq] at hxn
      linarith
    have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by
      apply one_div_pos.mpr
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
    linarith
  obtain ⟨x₀, hx₀K, hx₀_le⟩ := hex
  exact ⟨x₀, hx₀K, fun x hx => hx₀_le.trans (csInf_le hbdd ⟨x, hx, rfl⟩)⟩

private lemma lowerSemicontinuous_angSupRadius {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) {S : Set (VisualBoundary X)} (hS_ne : S.Nonempty) :
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
    LowerSemicontinuous (angSupRadius o S) := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  haveI : Nonempty S := ⟨⟨hS_ne.some, hS_ne.some_mem⟩⟩
  intro w y hy
  have hbdd : ∀ w' : VisualBoundary X, BddAbove (Set.range fun η : S => angDist o w' η.1) :=
    fun w' => ⟨Real.pi, by rintro _ ⟨η, rfl⟩; exact angDist_le_pi o w' η.1⟩
  have hex : ∃ η : S, y < angDist o w η.1 := by
    by_contra hno
    have hle : ∀ η : S, angDist o w η.1 ≤ y := fun η => le_of_not_gt fun hgt => hno ⟨η, hgt⟩
    exact not_le_of_gt hy (ciSup_le hle)
  obtain ⟨η, hη⟩ := hex
  have hev : ∀ᶠ w' in 𝓝 w, y < angDist o w' η.1 :=
    lowerSemicontinuous_angDist_left o η.1 w y hη
  exact hev.mono fun w' hw' => lt_of_lt_of_le hw' (le_ciSup (hbdd w') η)

/-! ### Theorem 1.3(1) -/

/-- **Theorem 1.3(1)** (Compact antipodal-set strong Tits alternative in flat rank `≤ 3`, version 1). -/
theorem theorem_1_3_part1_proved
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
    IsVirtuallyAbelian H ∨ ContainsF2 H := by
  by_cases hAmen : IsAmenable H
  · exact Or.inl (hAB.virtuallyAbelian_of_amenable ⟨o⟩ hgeom H hAmen)
  by_cases hF2 : ContainsF2 H
  · exact Or.inr hF2
  exfalso
  -- Pass to a finitely generated nonamenable subgroup `H' ≤ H` without `F₂`
  obtain ⟨H', hH'_le, hH'_fg, hH'_nonamen⟩ := exists_fg_nonamenable_le hAmen
  have hH'_noF2 : ¬ ContainsF2 H' := fun h => hF2 (containsF2_mono hH'_le h)
  -- `H'` has no finite orbit in `∂X`
  have hH'_nofin : ∀ ξ : VisualBoundary X,
      ¬ (Set.range (fun h : H' => isoActBoundary (ρ h.1) ξ)).Finite :=
    hNoFin.no_finite_orbit hgeom hRank H' hH'_fg hH'_nonamen hH'_noF2
  -- Hence `H'` has no fixed point in `∂X`
  have hH'_nofix : ∀ ξ : VisualBoundary X,
      ∃ h : H', isoActBoundary ((ρ.comp H'.subtype) h) ξ ≠ ξ := by
    intro ξ
    by_contra hfix
    have hall : ∀ h : H', isoActBoundary (ρ h.1) ξ = ξ := fun h =>
      Classical.byContradiction fun hne => hfix ⟨h, hne⟩
    apply hH'_nofin ξ
    refine (Set.finite_singleton ξ).subset ?_
    rintro _ ⟨h, rfl⟩
    exact Set.mem_singleton_iff.mpr (hall h)
  -- Obtain a minimal carrier `V` for `H'`
  haveI : Nonempty X := ⟨o⟩
  obtain ⟨V, hV_min⟩ := exists_minimalCarrier_of_nofix (ρ.comp H'.subtype) hH'_nofix
  obtain ⟨hV_ne, hV_closed, hV_conv, hV_inv⟩ := isMinimalCarrier_props hV_min
  obtain ⟨o', ho'⟩ := hV_ne
  -- Choose a symmetric finite-support generating probability on `H'`
  obtain ⟨μ'⟩ := exists_symmFinSuppGenProb_of_fg hH'_fg
  -- Transfer inputs from `o` to `o' ∈ V`
  have hCoc : IsCocompactFullIso X := isCocompactFullIso_of_geometric hgeom
  have hK_comp' : @IsCompact _ (visualBoundaryTopology o') K := by
    rw [visualBoundaryTopology_eq o' o]
    exact hK_comp
  have hK_anti' : PairwiseAntipodal o' K := pairwiseAntipodal_change_base hK_anti
  have hBH99' : BH99TitsCAT1Input o' := bh99_change_base hBH99
  have hJung' : MCF26JungCenterInput o' V := jung_change_base (hJung V)
  have hKle' : KleinerFlatRankInput o' 3 := kleiner_change_base hCoc hKle
  -- Apply Theorem 1.2(2) (cocompact flat-rank specialization) to `H'` on `V`
  have h12 := theorem_1_2_part2_cocompact_flatRank_proved
    (ρ.comp H'.subtype) μ' V o' ho' 3 hV_min
    (fun ξ _ => hH'_nofix ξ) hCoc hRank K hK_ne hK_comp'
    (fun h w hw => hK_inv h.1 (hH'_le h.2) w hw) hK_anti'
    (fun w _ => hH'_nofin w) hBH99' hJung' hHW hKle'
  rcases h12 with hF2' | hcone
  · exact hH'_noF2 hF2'
  · have hcone2 : ∀ (v : ℕ → V) (s : ℕ → ℝ) (ω : Ultrafilter ℕ) (hs : ∀ n, 0 < s n),
        Tendsto s atTop atTop → IsNonPrincipal ω →
        HasCompactCoveringDimLE (AsymptoticCone v s ω hs) 2 :=
      fun v s ω hs htop hnp => (hcone v s ω hs htop hnp).2
    have hlow := hLow.tits_of_coneDim_le_two hgeom H' V ⟨o', ho'⟩ hV_closed hV_conv
      (fun h hh v hv => hV_inv ⟨h, hh⟩ v hv) hcone2
    rcases hlow with hVA' | hF2'
    · exact hH'_nonamen (isAmenable_of_isVirtuallyAbelian hVA')
    · exact hH'_noF2 hF2'

/-! ### Theorem 1.3(2) -/

/-- **Theorem 1.3(2)** (Complete elimination of Branch (I) and strict angular circumradius gap,
version 1; decoupled from any carrier `V`). -/
theorem theorem_1_3_part2_proved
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
      angSupRadius o (topSupport o rwData.nu) wStar = angCircumradius o (topSupport o rwData.nu) := by
  set S := topSupport o rwData.nu
  set K₀ := equatorialPoleSet o S
  -- Part 1: `K₀ = ∅`
  have hK0_empty : K₀ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨hK0_comp, hK0_inv, hK0_anti⟩ :=
      hEqPole.equatorialPole_compact_antipodal hgeom hRank hH_fg hH_nonamen hH_noF2 ⟨w, hw⟩
    have h1 := theorem_1_3_part1_proved ρ o hgeom hRank H K₀ ⟨w, hw⟩ hK0_comp
      (fun h hh => hK0_inv ⟨h, hh⟩) hK0_anti hBH99 hJung hHW hKle hAB hNoFin hLow
    rcases h1 with hVA | hF2
    · exact hH_nonamen (isAmenable_of_isVirtuallyAbelian hVA)
    · exact hH_noF2 hF2
  -- `S` is nonempty because `rwData.nu` is a probability measure
  have hprob := isProbabilityMeasure_of_stationary rwData.hnu_stat
  have hS_ne : S.Nonempty := topSupport_nonempty o rwData.nu hprob
  haveI : Nonempty S := ⟨⟨hS_ne.some, hS_ne.some_mem⟩⟩
  haveI : Nonempty (VisualBoundary X) := ⟨hS_ne.some⟩
  -- `angSupRadius o S` is visually lower semicontinuous and attains its global minimum `w₀`
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  haveI : CompactSpace (VisualBoundary X) := compactSpace_visualBoundaryTopology o
  have hlsc : LowerSemicontinuous (angSupRadius o S) :=
    lowerSemicontinuous_angSupRadius o hS_ne
  obtain ⟨w₀, _, hw₀_min⟩ :=
    exists_isMinOn_of_lowerSemicontinuous ⟨hS_ne.some, Set.mem_univ _⟩ isCompact_univ
      (angSupRadius o S) hlsc
  have hbdd_below : BddBelow (Set.range (angSupRadius o S)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, rfl⟩
    have hbdd_w : BddAbove (Set.range fun η : S => angDist o w η.1) :=
      ⟨Real.pi, by rintro _ ⟨η, rfl⟩; exact angDist_le_pi o w η.1⟩
    exact (angDist_nonneg o w hS_ne.some).trans
      (le_ciSup hbdd_w ⟨hS_ne.some, hS_ne.some_mem⟩)
  have hw₀_eq : angSupRadius o S w₀ = angCircumradius o S :=
    le_antisymm (le_ciInf fun w => hw₀_min w (Set.mem_univ w)) (ciInf_le hbdd_below w₀)
  -- Part 2: `π / 2 < angCircumradius o S`
  have hgap : Real.pi / 2 < angCircumradius o S := by
    have hw₀_not : w₀ ∉ K₀ := by rw [hK0_empty]; exact Set.notMem_empty w₀
    have hex : ∃ η ∈ S, Real.pi / 2 < angDist o w₀ η := by
      by_contra hno
      apply hw₀_not
      intro η hη
      exact le_of_not_gt fun hgt => hno ⟨η, hη, hgt⟩
    obtain ⟨η, hηS, hη_gt⟩ := hex
    have hbdd_w0 : BddAbove (Set.range fun u : S => angDist o w₀ u.1) :=
      ⟨Real.pi, by rintro _ ⟨u, rfl⟩; exact angDist_le_pi o w₀ u.1⟩
    rw [← hw₀_eq]
    exact lt_of_lt_of_le hη_gt (le_ciSup hbdd_w0 ⟨η, hηS⟩)
  -- Part 3: Attainment inside `rwData.C`
  refine ⟨hK0_empty, hgap, ?_⟩
  by_cases hlt : angCircumradius o S < Real.pi
  · refine ⟨w₀, ?_, hw₀_eq⟩
    obtain ⟨η₀, hη₀S⟩ := hS_ne
    have hbdd_w0 : BddAbove (Set.range fun u : S => angDist o w₀ u.1) :=
      ⟨Real.pi, by rintro _ ⟨u, rfl⟩; exact angDist_le_pi o w₀ u.1⟩
    have hang_lt : angDist o w₀ η₀ < Real.pi := by
      have h1 : angDist o w₀ η₀ ≤ angSupRadius o S w₀ := le_ciSup hbdd_w0 ⟨η₀, hη₀S⟩
      linarith
    exact mem_titsComponent_of_angDist_lt_pi o hBH99 rwData.hC_comp (rwData.hS_sub_C hη₀S) hang_lt
  · obtain ⟨wStar, hwStarS⟩ := hS_ne
    refine ⟨wStar, rwData.hS_sub_C hwStarS, ?_⟩
    have hle_pi : angSupRadius o S wStar ≤ Real.pi :=
      ciSup_le fun u => angDist_le_pi o wStar u.1
    have hge_circ : angCircumradius o S ≤ angSupRadius o S wStar :=
      ciInf_le hbdd_below wStar
    linarith

/-! ### Helper lemmas for Theorem 1.3(3)(b) (Proposition 4.2) -/

private lemma busemannPotential_self {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X)
    (nu : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o))) :
    busemannPotential o nu o = 0 := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  change ∫ w : VisualBoundary X, busemann o w o ∂nu = 0
  simp only [busemann_self, integral_zero]

private lemma integrable_busemann {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X)
    (nu : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)))
    (hprob : @IsProbabilityMeasure _ (@borel _ (visualBoundaryTopology o)) nu) (x : X) :
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
    letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
    Integrable (fun w : VisualBoundary X => busemann o w x) nu := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : BorelSpace (VisualBoundary X) := ⟨rfl⟩
  haveI : IsProbabilityMeasure nu := hprob
  refine Integrable.of_bound (continuous_busemann_boundary o x).aestronglyMeasurable
    (dist o x) (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs]
  exact abs_busemann_le o w x

private lemma abs_busemannPotential_sub_le {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X)
    (nu : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)))
    (hprob : @IsProbabilityMeasure _ (@borel _ (visualBoundaryTopology o)) nu) (x y : X) :
    |busemannPotential o nu x - busemannPotential o nu y| ≤ dist x y := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : BorelSpace (VisualBoundary X) := ⟨rfl⟩
  haveI : IsProbabilityMeasure nu := hprob
  have hx := integrable_busemann o nu hprob x
  have hy := integrable_busemann o nu hprob y
  change |∫ w, busemann o w x ∂nu - ∫ w, busemann o w y ∂nu| ≤ dist x y
  rw [← integral_sub hx hy]
  calc |∫ w, (busemann o w x - busemann o w y) ∂nu|
      ≤ ∫ w, |busemann o w x - busemann o w y| ∂nu := abs_integral_le_integral_abs
    _ ≤ ∫ _w, dist x y ∂nu := by
        apply integral_mono (hx.sub hy).abs (integrable_const (dist x y))
        intro w
        exact abs_busemann_sub_le o w x y
    _ = dist x y := by simp

private lemma continuous_busemannPotential {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X)
    (nu : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)))
    (hprob : @IsProbabilityMeasure _ (@borel _ (visualBoundaryTopology o)) nu) :
    Continuous (busemannPotential o nu) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_busemannPotential_sub_le o nu hprob y x) hy

private lemma busemannPotential_convex {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X)
    (nu : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)))
    (hprob : @IsProbabilityMeasure _ (@borel _ (visualBoundaryTopology o)) nu)
    {x y b : X} {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hb : IsPointAt x y u b) :
    busemannPotential o nu b ≤
      (1 - u) * busemannPotential o nu x + u * busemannPotential o nu y := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : BorelSpace (VisualBoundary X) := ⟨rfl⟩
  haveI : IsProbabilityMeasure nu := hprob
  have hx := integrable_busemann o nu hprob x
  have hy := integrable_busemann o nu hprob y
  have hbi := integrable_busemann o nu hprob b
  change ∫ w, busemann o w b ∂nu ≤ (1 - u) * ∫ w, busemann o w x ∂nu + u * ∫ w, busemann o w y ∂nu
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hx.const_mul _) (hy.const_mul _)]
  exact integral_mono hbi ((hx.const_mul _).add (hy.const_mul _))
    fun w => busemann_convex o w hu hb

private lemma markovAvg_busemannPotential {X H : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] [Group H] (ρ : H →* (X ≃ᵢ X)) (o : X) (μ : SymmetricFinSuppGenProb H)
    {K : Set (VisualBoundary X)}
    (nu : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)))
    (hstat : IsStationaryProbOn ρ o μ K nu) (x : X) :
    markovAvg ρ μ (busemannPotential o nu) x =
      busemannPotential o nu x + markovAvg ρ μ (busemannPotential o nu) o := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : BorelSpace (VisualBoundary X) := ⟨rfl⟩
  have hprob := isProbabilityMeasure_of_stationary hstat
  haveI : IsProbabilityMeasure nu := hprob
  unfold markovAvg
  have hstep : ∀ g : H,
      busemannPotential o nu (ρ g x) =
        (∫ w, busemann o (isoActBoundary (ρ g)⁻¹ w) x ∂nu) + busemannPotential o nu (ρ g o) := by
    intro g
    change ∫ w, busemann o w (ρ g x) ∂nu =
      (∫ w, busemann o (isoActBoundary (ρ g)⁻¹ w) x ∂nu) + ∫ w, busemann o w (ρ g o) ∂nu
    have h1 : Integrable (fun w : VisualBoundary X => busemann o (isoActBoundary (ρ g)⁻¹ w) x) nu := by
      refine Integrable.of_bound
        ((continuous_busemann_boundary o x).comp (continuous_isoActBoundary o (ρ g)⁻¹)).aestronglyMeasurable
        (dist o x) (Filter.Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs]
      exact abs_busemann_le o _ x
    have h2 := integrable_busemann o nu hprob (ρ g o)
    rw [← integral_add h1 h2]
    congr 1
    ext w
    exact busemann_cocycle o w (ρ g) x
  have hsum :
      ∑ g ∈ μ.support, μ.prob g * busemannPotential o nu (ρ g x) =
        (∑ g ∈ μ.support, μ.prob g * ∫ w, busemann o (isoActBoundary (ρ g)⁻¹ w) x ∂nu) +
        ∑ g ∈ μ.support, μ.prob g * busemannPotential o nu (ρ g o) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hstep g, mul_add]
  rw [hsum]
  congr 1
  exact stationary_integral_inv_eq hstat (fun w => busemann o w x)
    (continuous_busemann_boundary o x)

private lemma markovAvg_iterate_busemannPotential {X H : Type*} [MetricSpace X]
    [CompleteCAT0Space X] [ProperSpace X] [Group H] (ρ : H →* (X ≃ᵢ X)) (o : X)
    (μ : SymmetricFinSuppGenProb H) {K : Set (VisualBoundary X)}
    (nu : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)))
    (hstat : IsStationaryProbOn ρ o μ K nu) (n : ℕ) (x : X) :
    (markovAvg ρ μ)^[n] (busemannPotential o nu) x =
      busemannPotential o nu x + (n : ℝ) * markovAvg ρ μ (busemannPotential o nu) o := by
  induction n generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change ∑ g ∈ μ.support, μ.prob g * (markovAvg ρ μ)^[k] (busemannPotential o nu) (ρ g x) = _
    have h1 : ∀ g : H,
        (markovAvg ρ μ)^[k] (busemannPotential o nu) (ρ g x) =
          busemannPotential o nu (ρ g x) + (k : ℝ) * markovAvg ρ μ (busemannPotential o nu) o :=
      fun g => ih (ρ g x)
    have h2 :
        ∑ g ∈ μ.support, μ.prob g * (markovAvg ρ μ)^[k] (busemannPotential o nu) (ρ g x) =
          (∑ g ∈ μ.support, μ.prob g * busemannPotential o nu (ρ g x)) +
          (∑ g ∈ μ.support, μ.prob g) * ((k : ℝ) * markovAvg ρ μ (busemannPotential o nu) o) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [h1 g, mul_add]
    rw [h2, symmProb_sum_eq_one μ, one_mul]
    change markovAvg ρ μ (busemannPotential o nu) x +
        (k : ℝ) * markovAvg ρ μ (busemannPotential o nu) o = _
    rw [markovAvg_busemannPotential ρ o μ nu hstat x, Nat.cast_succ]
    ring

private lemma rightWalk_succ {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    [Group H] {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    (rwData : STA26RandomWalkData ρ o μ) (n : ℕ) (ω : rwData.Ω) :
    rightWalk rwData (n + 1) ω = rightWalk rwData n ω * rwData.step n ω := by
  unfold rightWalk
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private lemma rightWalk_zero {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    [Group H] {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    (rwData : STA26RandomWalkData ρ o μ) (ω : rwData.Ω) :
    rightWalk rwData 0 ω = 1 := by
  unfold rightWalk
  simp

private lemma dist_rightWalk_le {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    [Group H] {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    (rwData : STA26RandomWalkData ρ o μ) (n : ℕ) (ω : rwData.Ω) :
    dist o (ρ (rightWalk rwData n ω) o) ≤ (n : ℝ) * (∑ g ∈ μ.support, dist o (ρ g o)) := by
  set M : ℝ := ∑ g ∈ μ.support, dist o (ρ g o)
  induction n with
  | zero =>
    rw [rightWalk_zero]
    simp
  | succ k ih =>
    rw [rightWalk_succ, map_mul, IsometryEquiv.coe_mul, Function.comp_apply]
    have htri := dist_triangle o (ρ (rightWalk rwData k ω) o)
      (ρ (rightWalk rwData k ω) (ρ (rwData.step k ω) o))
    have hiso : dist (ρ (rightWalk rwData k ω) o)
        (ρ (rightWalk rwData k ω) (ρ (rwData.step k ω) o)) =
        dist o (ρ (rwData.step k ω) o) :=
      (ρ (rightWalk rwData k ω)).dist_eq o (ρ (rwData.step k ω) o)
    have hstep_le : dist o (ρ (rwData.step k ω) o) ≤ M :=
      Finset.single_le_sum (f := fun g : H => dist o (ρ g o)) (fun _ _ => dist_nonneg)
        (rwData.step_mem k ω)
    rw [Nat.cast_succ]
    linarith

private lemma rightWalk_finite_measurable {X H : Type} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] [Group H] {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    (rwData : STA26RandomWalkData ρ o μ) (n : ℕ) :
    ∃ S : Finset H, (∀ ω, rightWalk rwData n ω ∈ S) ∧
      ∀ a : H, @MeasurableSet rwData.Ω rwData.instMeasΩ {ω | rightWalk rwData n ω = a} := by
  letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
  induction n with
  | zero =>
    refine ⟨{1}, fun ω => by simp [rightWalk_zero], fun a => ?_⟩
    by_cases ha : (1 : H) = a
    · have : {ω : rwData.Ω | rightWalk rwData 0 ω = a} = Set.univ := by
        ext ω; simp [rightWalk_zero, ha]
      rw [this]; exact MeasurableSet.univ
    · have : {ω : rwData.Ω | rightWalk rwData 0 ω = a} = ∅ := by
        ext ω; simp [rightWalk_zero, ha]
      rw [this]; exact MeasurableSet.empty
  | succ k ih =>
    obtain ⟨Sk, hSk_mem, hSk_meas⟩ := ih
    refine ⟨Sk.biUnion fun x => μ.support.image fun y => x * y, ?_, ?_⟩
    · intro ω
      rw [Finset.mem_biUnion]
      refine ⟨rightWalk rwData k ω, hSk_mem ω, ?_⟩
      rw [Finset.mem_image]
      exact ⟨rwData.step k ω, rwData.step_mem k ω, (rightWalk_succ rwData k ω).symm⟩
    · intro a
      have heq : {ω : rwData.Ω | rightWalk rwData (k + 1) ω = a} =
          ⋃ x ∈ Sk, ⋃ y ∈ μ.support,
            if x * y = a then
              {ω | rightWalk rwData k ω = x} ∩ {ω | rwData.step k ω = y}
            else ∅ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, rightWalk_succ]
        constructor
        · intro h
          refine ⟨rightWalk rwData k ω, hSk_mem ω, rwData.step k ω, rwData.step_mem k ω, ?_⟩
          rw [if_pos h]
          exact ⟨rfl, rfl⟩
        · rintro ⟨x, _, y, _, hxy⟩
          by_cases h : x * y = a
          · rw [if_pos h] at hxy
            rw [hxy.1, hxy.2, h]
          · rw [if_neg h] at hxy
            exact False.elim hxy
      rw [heq]
      refine MeasurableSet.biUnion Sk.countable_toSet fun x _ =>
        MeasurableSet.biUnion μ.support.countable_toSet fun y _ => ?_
      by_cases h : x * y = a
      · rw [if_pos h]
        exact (hSk_meas x).inter (rwData.step_measurable k y)
      · rw [if_neg h]
        exact MeasurableSet.empty

private lemma measurable_comp_rightWalk {X H : Type} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] [Group H] {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    (rwData : STA26RandomWalkData ρ o μ) (n : ℕ) (G : H → ℝ) :
    @Measurable rwData.Ω ℝ rwData.instMeasΩ _ (fun ω => G (rightWalk rwData n ω)) := by
  letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
  obtain ⟨S, hS_mem, hS_meas⟩ := rightWalk_finite_measurable rwData n
  intro U _
  have heq : (fun ω => G (rightWalk rwData n ω)) ⁻¹' U =
      ⋃ x ∈ S, if G x ∈ U then {ω | rightWalk rwData n ω = x} else ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro h
      refine ⟨rightWalk rwData n ω, hS_mem ω, ?_⟩
      rw [if_pos h]
      rfl
    · rintro ⟨x, _, hx⟩
      by_cases h : G x ∈ U
      · rw [if_pos h] at hx
        rw [hx]; exact h
      · rw [if_neg h] at hx
        exact False.elim hx
  rw [heq]
  refine MeasurableSet.biUnion S.countable_toSet fun x _ => ?_
  by_cases h : G x ∈ U
  · rw [if_pos h]; exact hS_meas x
  · rw [if_neg h]; exact MeasurableSet.empty

private lemma tendsto_busemann_div_dist_one {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) (y : ℕ → X) (η w : VisualBoundary X)
    (hy : Tendsto (fun n => (Sum.inl (y n) : VisualCompactification X)) atTop
      (@nhds _ (visualCompactTopology o) (Sum.inr η)))
    (hdist : Tendsto (fun n => dist o (y n)) atTop atTop)
    (hanti : angDist o w η = Real.pi) :
    Tendsto (fun n : ℕ => busemann o w (y n) / dist o (y n)) atTop (𝓝 1) := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hge :=
    eventually_busemann_div_ge o y (fun _ => w) η w hy hdist tendsto_const_nhds (half_pos hε)
  have hpos : ∀ᶠ n in atTop, (0 : ℝ) < dist o (y n) :=
    hdist.eventually (Filter.eventually_gt_atTop 0)
  have hcomb := hge.and hpos
  rw [Filter.eventually_atTop] at hcomb
  obtain ⟨N, hN⟩ := hcomb
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  rw [hanti, Real.cos_pi] at h1
  have hle : busemann o w (y n) / dist o (y n) ≤ 1 := by
    have habs := abs_busemann_le o w (y n)
    have hupper : busemann o w (y n) ≤ dist o (y n) := (abs_le.mp habs).2
    exact (div_le_one h2).mpr hupper
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma markovAvg_busemannPotential_o_eq_drift {X H : Type} [MetricSpace X]
    [CompleteCAT0Space X] [ProperSpace X] [Group H]
    (ρ : H →* (X ≃ᵢ X)) (o : X) (μ : SymmetricFinSuppGenProb H)
    (rwData : STA26RandomWalkData ρ o μ) :
    markovAvg ρ μ (busemannPotential o rwData.nu) o = rwData.drift := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : BorelSpace (VisualBoundary X) := ⟨rfl⟩
  have hprob := isProbabilityMeasure_of_stationary rwData.hnu_stat
  haveI : IsProbabilityMeasure rwData.nu := hprob
  letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
  haveI : IsProbabilityMeasure rwData.P := rwData.hP_prob
  set κ := markovAvg ρ μ (busemannPotential o rwData.nu) o
  set M : ℝ := ∑ g ∈ μ.support, dist o (ρ g o)
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun g _ => dist_nonneg
  -- Extract `η_inf` from `rwData.walk_tendsto_ae`
  obtain ⟨η_inf, hη_meas, hη_vis, hη_esc, hη_law⟩ := rwData.walk_tendsto_ae
  -- Pushforward of `hnu_antipodal` via `η_inf`: for `P`-a.e. `ω`, `ν`-a.e. `w` is antipodal to `η_inf ω`
  have hP_anti : ∀ᵐ ω ∂rwData.P, ∀ᵐ w ∂rwData.nu, angDist o w (η_inf ω) = Real.pi := by
    have hnu_symm : ∀ᵐ u ∂rwData.nu, ∀ᵐ w ∂rwData.nu, angDist o w u = Real.pi :=
      rwData.hnu_antipodal.mono fun u hu => hu.mono fun w hw => by rw [angDist_symm]; exact hw
    have hnull : rwData.nu {u | ¬ ∀ᵐ w ∂rwData.nu, angDist o w u = Real.pi} = 0 :=
      ae_iff.mp hnu_symm
    obtain ⟨B, hB_sub, hB_meas, hB_null⟩ := exists_measurable_superset_of_null hnull
    have hPB : rwData.P (η_inf ⁻¹' B) = 0 := by
      rw [hη_law B hB_meas, hB_null]
    rw [ae_iff]
    exact measure_mono_null (fun ω hω => hB_sub hω) hPB
  -- Pointwise convergence of `F_ν(Z_n o) / n → drift` for `P`-a.e. `ω`
  have hF_ae : ∀ᵐ ω ∂rwData.P,
      Tendsto (fun n : ℕ => busemannPotential o rwData.nu (ρ (rightWalk rwData n ω) o) / (n : ℝ))
        atTop (𝓝 rwData.drift) := by
    filter_upwards [hη_vis, hη_esc, hP_anti] with ω hvis hesc hanti
    change Tendsto (fun n : ℕ => dist o (ρ (rightWalk rwData n ω) o) / (n : ℝ)) atTop
      (𝓝 rwData.drift) at hesc
    have hdist_top : Tendsto (fun n : ℕ => dist o (ρ (rightWalk rwData n ω) o)) atTop atTop := by
      have hmul : Tendsto (fun n : ℕ => (dist o (ρ (rightWalk rwData n ω) o) / (n : ℝ)) * (n : ℝ))
          atTop atTop :=
        Filter.Tendsto.pos_mul_atTop rwData.drift_pos hesc tendsto_natCast_atTop_atTop
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact div_mul_cancel₀ _ hn0
    have hlim_int : Tendsto (fun n : ℕ =>
        ∫ w : VisualBoundary X, busemann o w (ρ (rightWalk rwData n ω) o) / (n : ℝ) ∂rwData.nu)
        atTop (𝓝 (∫ _w : VisualBoundary X, rwData.drift ∂rwData.nu)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => M)
        (fun n => ((continuous_busemann_boundary o _).div_const (n : ℝ)).aestronglyMeasurable)
        (integrable_const M)
        (fun n => Filter.Eventually.of_forall fun w => ?_)
        (hanti.mono fun w hw => ?_)
      · have hna : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
        rw [Real.norm_eq_abs, abs_div, hna]
        by_cases hn0 : n = 0
        · simp [hn0, hM_nonneg]
        · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
          calc |busemann o w (ρ (rightWalk rwData n ω) o)| / (n : ℝ)
              ≤ dist o (ρ (rightWalk rwData n ω) o) / (n : ℝ) :=
                div_le_div_of_nonneg_right (abs_busemann_le o w _) hn_pos.le
            _ ≤ ((n : ℝ) * M) / (n : ℝ) :=
                div_le_div_of_nonneg_right (dist_rightWalk_le rwData n ω) hn_pos.le
            _ = M := mul_div_cancel_left₀ M hn_pos.ne'
      · have h1 := tendsto_busemann_div_dist_one o (fun n => ρ (rightWalk rwData n ω) o)
          (η_inf ω) w hvis hdist_top hw
        have h2 := h1.mul hesc
        rw [one_mul] at h2
        refine h2.congr' ?_
        filter_upwards [hdist_top.eventually (Filter.eventually_gt_atTop 0),
          Filter.eventually_ge_atTop 1] with n hn hn1
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn.ne', hn0]
    have hconst_int : (∫ _w : VisualBoundary X, rwData.drift ∂rwData.nu) = rwData.drift := by simp
    rw [hconst_int] at hlim_int
    refine hlim_int.congr fun n => ?_
    change (∫ w, busemann o w (ρ (rightWalk rwData n ω) o) / (n : ℝ) ∂rwData.nu) =
      (∫ w, busemann o w (ρ (rightWalk rwData n ω) o) ∂rwData.nu) / (n : ℝ)
    exact integral_div (n : ℝ) _
  -- Apply Dominated Convergence over `(Ω, P)`
  have hE_lim : Tendsto (fun n : ℕ =>
      ∫ ω, busemannPotential o rwData.nu (ρ (rightWalk rwData n ω) o) / (n : ℝ) ∂rwData.P)
      atTop (𝓝 (∫ _ω : rwData.Ω, rwData.drift ∂rwData.P)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (measurable_comp_rightWalk rwData n
        (fun g => busemannPotential o rwData.nu (ρ g o) / (n : ℝ))).aestronglyMeasurable)
      (integrable_const M)
      (fun n => Filter.Eventually.of_forall fun ω => ?_)
      hF_ae
    have hna : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    rw [Real.norm_eq_abs, abs_div, hna]
    by_cases hn0 : n = 0
    · simp [hn0, hM_nonneg]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have habs : |busemannPotential o rwData.nu (ρ (rightWalk rwData n ω) o)| ≤
          dist o (ρ (rightWalk rwData n ω) o) := by
        have h := abs_busemannPotential_sub_le o rwData.nu hprob (ρ (rightWalk rwData n ω) o) o
        rw [busemannPotential_self, sub_zero, dist_comm] at h
        exact h
      calc |busemannPotential o rwData.nu (ρ (rightWalk rwData n ω) o)| / (n : ℝ)
          ≤ dist o (ρ (rightWalk rwData n ω) o) / (n : ℝ) :=
            div_le_div_of_nonneg_right habs hn_pos.le
        _ ≤ ((n : ℝ) * M) / (n : ℝ) :=
            div_le_div_of_nonneg_right (dist_rightWalk_le rwData n ω) hn_pos.le
        _ = M := mul_div_cancel_left₀ M hn_pos.ne'
  have hP_const : (∫ _ω : rwData.Ω, rwData.drift ∂rwData.P) = rwData.drift := by simp
  rw [hP_const] at hE_lim
  -- Meanwhile for every `n ≥ 1`, the expectation equals `κ`
  have hE_eq : ∀ᶠ n : ℕ in atTop,
      (∫ ω, busemannPotential o rwData.nu (ρ (rightWalk rwData n ω) o) / (n : ℝ) ∂rwData.P) = κ := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [integral_div, walk_step_law_eq_left rwData n (busemannPotential o rwData.nu),
      markovAvg_iterate_busemannPotential ρ o μ rwData.nu rwData.hnu_stat n o,
      busemannPotential_self, zero_add, mul_div_cancel_left₀ _ hn0]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hE_eq.mono fun _ h => h.symm)) hE_lim

private lemma tendsto_busemannPotential_ray_slope {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X)
    (nu : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)))
    (hprob : @IsProbabilityMeasure _ (@borel _ (visualBoundaryTopology o)) nu)
    (η : VisualBoundary X) :
    Tendsto (fun t : ℝ => busemannPotential o nu (rayFrom o η t) / t) atTop
      (𝓝 (potentialSlope o nu η)) := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : BorelSpace (VisualBoundary X) := ⟨rfl⟩
  haveI : IsProbabilityMeasure nu := hprob
  have hlim : Tendsto
      (fun t : ℝ => ∫ w : VisualBoundary X, busemann o w (rayFrom o η t) / t ∂nu)
      atTop (𝓝 (∫ w : VisualBoundary X, (-Real.cos (angDist o w η)) ∂nu)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      (Filter.Eventually.of_forall fun t =>
        ((continuous_busemann_boundary o (rayFrom o η t)).div_const t).aestronglyMeasurable)
      ?_ (integrable_const (1 : ℝ))
      (Filter.Eventually.of_forall fun w => tendsto_busemann_ray_slope o o w η)
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    refine Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht]
    calc |busemann o w (rayFrom o η t)| / t
        ≤ dist o (rayFrom o η t) / t := div_le_div_of_nonneg_right (abs_busemann_le o w _) ht.le
      _ = t / t := by rw [dist_base_rayFrom o η ht.le]
      _ = 1 := div_self ht.ne'
  refine hlim.congr fun t => ?_
  change (∫ w, busemann o w (rayFrom o η t) / t ∂nu) =
    (∫ w, busemann o w (rayFrom o η t) ∂nu) / t
  exact integral_div t _

private lemma measure_angDist_lt_half_pi_eq_zero {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) (hBH99 : BH99TitsCAT1Input o)
    (nu : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)))
    (hanti : letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
      letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
      ∀ᵐ u ∂nu, ∀ᵐ v ∂nu, angDist o u v = Real.pi)
    (η : VisualBoundary X) :
    nu {w : VisualBoundary X | angDist o w η < Real.pi / 2} = 0 := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  let A : ℕ → Set (VisualBoundary X) :=
    fun n => {w : VisualBoundary X | angDist o w η ≤ Real.pi / 2 - 1 / ((n : ℝ) + 1)}
  have hcov : {w : VisualBoundary X | angDist o w η < Real.pi / 2} ⊆ ⋃ n : ℕ, A n := by
    intro w hw
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hw)
    exact Set.mem_iUnion.mpr ⟨n, by simp only [A, Set.mem_setOf_eq]; linarith⟩
  refine measure_mono_null hcov (measure_iUnion_null fun n => ?_)
  by_contra hne
  have hpos : 0 < nu (A n) := pos_iff_ne_zero.mpr hne
  -- Find `u ∈ A n` with `∀ᵐ v ∂nu, angDist o u v = π`
  have hex_u : ∃ u ∈ A n, ∀ᵐ v ∂nu, angDist o u v = Real.pi := by
    by_contra hno
    have hsub : A n ⊆ {u | ¬ ∀ᵐ v ∂nu, angDist o u v = Real.pi} :=
      fun u hu hP => hno ⟨u, hu, hP⟩
    exact hne (measure_mono_null hsub (ae_iff.mp hanti))
  obtain ⟨u, huA, hu_ae⟩ := hex_u
  -- Find `v ∈ A n` with `angDist o u v = π`
  have hex_v : ∃ v ∈ A n, angDist o u v = Real.pi := by
    by_contra hno
    have hsub : A n ⊆ {v | angDist o u v ≠ Real.pi} :=
      fun v hv heq => hno ⟨v, hv, heq⟩
    exact hne (measure_mono_null hsub (ae_iff.mp hu_ae))
  obtain ⟨v, hvA, huv⟩ := hex_v
  have htri : angDist o u v ≤ angDist o u η + angDist o η v :=
    angDist_triangle_le o hBH99 u η v
  rw [angDist_symm o η v, huv] at htri
  simp only [A, Set.mem_setOf_eq] at huA hvA
  have hdiv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by
    apply one_div_pos.mpr
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  linarith

private lemma potentialSlope_pos {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) (hBH99 : BH99TitsCAT1Input o)
    (nu : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)))
    (hprob : @IsProbabilityMeasure _ (@borel _ (visualBoundaryTopology o)) nu)
    (hanti : letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
      letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
      ∀ᵐ u ∂nu, ∀ᵐ v ∂nu, angDist o u v = Real.pi)
    (hK0_empty : equatorialPoleSet o (topSupport o nu) = ∅)
    (η : VisualBoundary X) :
    0 < potentialSlope o nu η := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : BorelSpace (VisualBoundary X) := ⟨rfl⟩
  haveI : IsProbabilityMeasure nu := hprob
  have hmeas : Measurable (fun w : VisualBoundary X => -Real.cos (angDist o w η)) :=
    (Real.continuous_cos.measurable.neg).comp
      (measurable_of_lowerSemicontinuous (lowerSemicontinuous_angDist_left o η))
  have hint : Integrable (fun w : VisualBoundary X => -Real.cos (angDist o w η)) nu := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_neg]
    exact Real.abs_cos_le_one _
  have hae_ge : ∀ᵐ w ∂nu, Real.pi / 2 ≤ angDist o w η := by
    rw [ae_iff]
    have heq : {w : VisualBoundary X | ¬ Real.pi / 2 ≤ angDist o w η} =
        {w : VisualBoundary X | angDist o w η < Real.pi / 2} := by
      ext w; exact not_le
    rw [heq]
    exact measure_angDist_lt_half_pi_eq_zero o hBH99 nu hanti η
  have hnonneg : 0 ≤ᵐ[nu] (fun w : VisualBoundary X => -Real.cos (angDist o w η)) := by
    filter_upwards [hae_ge] with w hw
    have hcos_le : Real.cos (angDist o w η) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hw (by linarith [angDist_le_pi o w η, Real.pi_pos])
    show 0 ≤ -Real.cos (angDist o w η)
    linarith
  have hslope_ge : 0 ≤ potentialSlope o nu η :=
    integral_nonneg_of_ae hnonneg
  refine lt_of_le_of_ne hslope_ge fun hzero => ?_
  have hzero' : (∫ w : VisualBoundary X, (-Real.cos (angDist o w η)) ∂nu) = 0 := hzero.symm
  have hae_zero : (fun w : VisualBoundary X => -Real.cos (angDist o w η)) =ᵐ[nu] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hzero'
  have hnull_gt : nu ({w : VisualBoundary X | angDist o w η ≤ Real.pi / 2}ᶜ) = 0 := by
    have hae_le : ∀ᵐ w ∂nu, angDist o w η ≤ Real.pi / 2 := by
      filter_upwards [hae_zero] with w hw
      have hcos0 : Real.cos (angDist o w η) = 0 := by
        have : -Real.cos (angDist o w η) = 0 := hw
        linarith
      by_contra hgt
      have hlt : Real.pi / 2 < angDist o w η := lt_of_not_ge hgt
      have hstrict := Real.strictAntiOn_cos
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨angDist_nonneg o w η, angDist_le_pi o w η⟩ hlt
      rw [Real.cos_pi_div_two, hcos0] at hstrict
      exact lt_irrefl 0 hstrict
    exact ae_iff.mp hae_le
  have hclosed : IsClosed {w : VisualBoundary X | angDist o w η ≤ Real.pi / 2} := by
    rw [← isOpen_compl_iff]
    have heq : {w : VisualBoundary X | angDist o w η ≤ Real.pi / 2}ᶜ =
        {w : VisualBoundary X | Real.pi / 2 < angDist o w η} := by
      ext w; simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le]
    rw [heq]
    exact isOpen_iff_mem_nhds.mpr fun w hw => lowerSemicontinuous_angDist_left o η w _ hw
  have hsub := topSupport_subset_of_closed o hclosed hnull_gt
  have hmem : η ∈ equatorialPoleSet o (topSupport o nu) := by
    intro w hw
    rw [angDist_symm]
    exact hsub hw
  rw [hK0_empty] at hmem
  exact Set.notMem_empty η hmem

private lemma lowerSemicontinuous_two_sub_cos_angDist {X : Type*} [MetricSpace X]
    [CompleteCAT0Space X] [ProperSpace X] (o : X) (w : VisualBoundary X) :
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
    LowerSemicontinuous (fun ξ : VisualBoundary X => 2 - Real.cos (angDist o w ξ)) := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  intro η y hy
  by_cases hy1 : y < 1
  · refine Filter.Eventually.of_forall fun ξ => ?_
    have hcos := (abs_le.mp (Real.abs_cos_le_one (angDist o w ξ))).2
    linarith
  · have hy_ge : 1 ≤ y := le_of_not_gt hy1
    have hy_lt3 : y < 3 := by
      have hcos := (abs_le.mp (Real.abs_cos_le_one (angDist o w η))).1
      linarith
    set θ := Real.arccos (2 - y)
    have hcos_θ : Real.cos θ = 2 - y := Real.cos_arccos (by linarith) (by linarith)
    have hθ_ge : 0 ≤ θ := Real.arccos_nonneg _
    have hθ_le : θ ≤ Real.pi := Real.arccos_le_pi _
    have hθ_lt : θ < angDist o w η := by
      by_contra hge
      have hle : angDist o w η ≤ θ := le_of_not_gt hge
      have hcos_le : Real.cos θ ≤ Real.cos (angDist o w η) :=
        Real.strictAntiOn_cos.antitoneOn ⟨angDist_nonneg o w η, angDist_le_pi o w η⟩
          ⟨hθ_ge, hθ_le⟩ hle
      linarith
    rw [angDist_symm] at hθ_lt
    have hev := lowerSemicontinuous_angDist_left o w η θ hθ_lt
    refine hev.mono fun ξ hξ => ?_
    change θ < angDist o ξ w at hξ
    rw [angDist_symm] at hξ
    have hstrict := Real.strictAntiOn_cos ⟨hθ_ge, hθ_le⟩
      ⟨angDist_nonneg o w ξ, angDist_le_pi o w ξ⟩ hξ
    change y < 2 - Real.cos (angDist o w ξ)
    linarith

private lemma lowerSemicontinuous_potentialSlope_proved {X : Type*} [MetricSpace X]
    [CompleteCAT0Space X] [ProperSpace X] (o : X)
    (nu : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)))
    (hprob : @IsProbabilityMeasure _ (@borel _ (visualBoundaryTopology o)) nu) :
    letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
    LowerSemicontinuous (potentialSlope o nu) := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : BorelSpace (VisualBoundary X) := ⟨rfl⟩
  haveI : SecondCountableTopology (VisualBoundary X) := secondCountable_visualBoundaryTopology o
  haveI : IsProbabilityMeasure nu := hprob
  intro η y hy
  by_contra hnot
  have hfreq : ∃ᶠ ξ in 𝓝 η, potentialSlope o nu ξ ≤ y := by
    rw [Filter.Frequently]
    intro hev
    exact hnot (hev.mono fun ξ hξ => lt_of_not_ge hξ)
  obtain ⟨ξ, hξ_tend, hξ_le⟩ := Filter.exists_seq_forall_of_frequently hfreq
  let g : ℕ → VisualBoundary X → ℝ≥0∞ :=
    fun n w => ENNReal.ofReal (2 - Real.cos (angDist o w (ξ n)))
  let g0 : VisualBoundary X → ℝ≥0∞ :=
    fun w => ENNReal.ofReal (2 - Real.cos (angDist o w η))
  have hg_meas : ∀ n, Measurable (g n) := fun n =>
    ENNReal.measurable_ofReal.comp
      ((measurable_const.sub (Real.continuous_cos.measurable.comp
        (measurable_of_lowerSemicontinuous (lowerSemicontinuous_angDist_left o (ξ n))))))
  have hpt : ∀ w : VisualBoundary X, g0 w ≤ liminf (fun n => g n w) atTop := by
    intro w
    apply le_of_forall_lt_imp_le_of_dense
    intro a ha
    have ha_ne : a ≠ ⊤ := ne_top_of_lt ha
    have ha_eq : ENNReal.ofReal a.toReal = a := ENNReal.ofReal_toReal ha_ne
    have h2_pos : 0 < 2 - Real.cos (angDist o w η) := by
      have h1 := (abs_le.mp (Real.abs_cos_le_one (angDist o w η))).2
      linarith
    have ha_lt : a.toReal < 2 - Real.cos (angDist o w η) := by
      rw [← ha_eq] at ha
      exact (ENNReal.ofReal_lt_ofReal_iff h2_pos).mp ha
    have hev_nhds := lowerSemicontinuous_two_sub_cos_angDist o w η a.toReal ha_lt
    have hev_nat : ∀ᶠ n in atTop, a.toReal < 2 - Real.cos (angDist o w (ξ n)) :=
      hξ_tend.eventually hev_nhds
    refine Filter.le_liminf_of_le ⟨⊤, fun _ _ => le_top⟩ (hev_nat.mono fun n hn => ?_)
    rw [← ha_eq]
    exact ENNReal.ofReal_le_ofReal hn.le
  have hfatou : ∫⁻ w, g0 w ∂nu ≤ liminf (fun n => ∫⁻ w, g n w ∂nu) atTop :=
    (lintegral_mono hpt).trans (MeasureTheory.lintegral_liminf_le hg_meas)
  have hlint_eq : ∀ ζ : VisualBoundary X,
      ∫⁻ w, ENNReal.ofReal (2 - Real.cos (angDist o w ζ)) ∂nu =
        ENNReal.ofReal (2 + potentialSlope o nu ζ) := by
    intro ζ
    have hmeas_ζ : Measurable (fun w : VisualBoundary X => 2 - Real.cos (angDist o w ζ)) :=
      measurable_const.sub (Real.continuous_cos.measurable.comp
        (measurable_of_lowerSemicontinuous (lowerSemicontinuous_angDist_left o ζ)))
    have hint_ζ : Integrable (fun w : VisualBoundary X => 2 - Real.cos (angDist o w ζ)) nu := by
      refine Integrable.of_bound hmeas_ζ.aestronglyMeasurable 3
        (Filter.Eventually.of_forall fun w => ?_)
      have hc := abs_le.mp (Real.abs_cos_le_one (angDist o w ζ))
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hnonneg_ζ : 0 ≤ᵐ[nu] (fun w : VisualBoundary X => 2 - Real.cos (angDist o w ζ)) :=
      Filter.Eventually.of_forall fun w => by
        have hc := (abs_le.mp (Real.abs_cos_le_one (angDist o w ζ))).2
        show 0 ≤ 2 - Real.cos (angDist o w ζ)
        linarith
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_ζ hnonneg_ζ]
    congr 1
    have hmeas_c : Measurable (fun w : VisualBoundary X => -Real.cos (angDist o w ζ)) :=
      (Real.continuous_cos.measurable.neg).comp
        (measurable_of_lowerSemicontinuous (lowerSemicontinuous_angDist_left o ζ))
    have hint_c : Integrable (fun w : VisualBoundary X => -Real.cos (angDist o w ζ)) nu := by
      refine Integrable.of_bound hmeas_c.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs, abs_neg]
      exact Real.abs_cos_le_one _
    have hfun : (fun w : VisualBoundary X => 2 - Real.cos (angDist o w ζ)) =
        (fun w : VisualBoundary X => (2 : ℝ) + (-Real.cos (angDist o w ζ))) := by
      ext w; ring
    rw [hfun, integral_add (integrable_const (2 : ℝ)) hint_c]
    simp [potentialSlope]
  have hlim_le : liminf (fun n => ∫⁻ w, g n w ∂nu) atTop ≤ ENNReal.ofReal (2 + y) := by
    apply Filter.liminf_le_of_frequently_le'
    refine Filter.Frequently.of_forall fun n => ?_
    change ∫⁻ w, ENNReal.ofReal (2 - Real.cos (angDist o w (ξ n))) ∂nu ≤ ENNReal.ofReal (2 + y)
    rw [hlint_eq (ξ n)]
    exact ENNReal.ofReal_le_ofReal (by linarith [hξ_le n])
  have hle_enn : ENNReal.ofReal (2 + potentialSlope o nu η) ≤ ENNReal.ofReal (2 + y) := by
    rw [← hlint_eq η]
    exact hfatou.trans hlim_le
  have hpos_lhs : 0 < 2 + potentialSlope o nu η := by
    have hmeas_c : Measurable (fun w : VisualBoundary X => -Real.cos (angDist o w η)) :=
      (Real.continuous_cos.measurable.neg).comp
        (measurable_of_lowerSemicontinuous (lowerSemicontinuous_angDist_left o η))
    have hint_c : Integrable (fun w : VisualBoundary X => -Real.cos (angDist o w η)) nu := by
      refine Integrable.of_bound hmeas_c.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs, abs_neg]
      exact Real.abs_cos_le_one _
    have hge_neg1 : (-1 : ℝ) ≤ potentialSlope o nu η := by
      calc (-1 : ℝ) = ∫ _w : VisualBoundary X, (-1 : ℝ) ∂nu := by simp
        _ ≤ ∫ w : VisualBoundary X, (-Real.cos (angDist o w η)) ∂nu := by
            apply integral_mono (integrable_const (-1 : ℝ)) hint_c
            intro w
            have hc := (abs_le.mp (Real.abs_cos_le_one (angDist o w η))).2
            linarith
    linarith
  have hlt_enn : ENNReal.ofReal (2 + y) < ENNReal.ofReal (2 + potentialSlope o nu η) :=
    (ENNReal.ofReal_lt_ofReal_iff hpos_lhs).mpr (by linarith)
  exact not_lt_of_ge hle_enn hlt_enn

private lemma exists_linear_lower_bound_busemannPotential {X : Type*} [MetricSpace X]
    [CompleteCAT0Space X] [ProperSpace X] (o : X) {V : Set X} (ho : o ∈ V)
    (hV_closed : IsClosed V) (hV_conv : IsGeodConvex V)
    (nu : @Measure (VisualBoundary X) (@borel _ (visualBoundaryTopology o)))
    (hprob : @IsProbabilityMeasure _ (@borel _ (visualBoundaryTopology o)) nu)
    {δ : ℝ} (hδ : 0 < δ)
    (hslope : ∀ η ∈ idealBoundary V, δ ≤ potentialSlope o nu η) :
    ∃ R : ℝ, ∀ x ∈ V, R ≤ dist o x → (δ / 2) * dist o x ≤ busemannPotential o nu x := by
  by_contra hno
  have hex : ∀ n : ℕ, ∃ x ∈ V, (n : ℝ) ≤ dist o x ∧
      busemannPotential o nu x < (δ / 2) * dist o x := by
    intro n
    by_contra hnot
    apply hno
    refine ⟨(n : ℝ), fun x hxV hge => ?_⟩
    exact le_of_not_gt fun hlt => hnot ⟨x, hxV, hge, hlt⟩
  choose x hxV hxdist hxF using hex
  have hdist_top : Tendsto (fun n => dist o (x n)) atTop atTop :=
    tendsto_atTop_mono hxdist tendsto_natCast_atTop_atTop
  obtain ⟨η, φ, hφ_mono, hφ_tend⟩ :=
    exists_subseq_tendsto_segPoint_of_dist_atTop o x hdist_top
  -- Show `η ∈ idealBoundary V`
  have hray_nat : ∀ n : ℕ, rayFrom o η (n : ℝ) ∈ V := fun n =>
    hV_closed.mem_of_tendsto (hφ_tend n)
      (Filter.Eventually.of_forall fun k =>
        segPoint_mem_of_geodConvex hV_conv ho (hxV (φ k)) (Nat.cast_nonneg n))
  have hray_all : ∀ t : ℝ, 0 ≤ t → rayFrom o η t ∈ V := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt ht hn
    have hpt := isPointAt_rayFrom_local o η ht hn.le hn_pos
    have hu : t / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht hn_pos.le, (div_le_one hn_pos).mpr hn.le⟩
    exact (isGeodConvex_iff.mp hV_conv) o ho (rayFrom o η (n : ℝ)) (hray_nat n)
      (t / (n : ℝ)) hu (rayFrom o η t) hpt
  have hηV : η ∈ idealBoundary V := mem_idealBoundary_of_rayFrom hray_all
  -- Show `busemannPotential o nu (rayFrom o η n) / n ≤ δ / 2` for every `n ≥ 1`
  have hF_le : ∀ n : ℕ, 1 ≤ n →
      busemannPotential o nu (rayFrom o η (n : ℝ)) / (n : ℝ) ≤ δ / 2 := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdist_sub : Tendsto (fun k => dist o (x (φ k))) atTop atTop :=
      hdist_top.comp hφ_mono.tendsto_atTop
    have hF_ev : ∀ᶠ k in atTop,
        busemannPotential o nu (segPoint o (x (φ k)) (n : ℝ)) ≤ (δ / 2) * (n : ℝ) := by
      filter_upwards [hdist_sub.eventually (Filter.eventually_ge_atTop (n : ℝ))] with k hk
      have hd_pos : 0 < dist o (x (φ k)) := lt_of_lt_of_le hn_pos hk
      have hpt := isPointAt_segPoint_of_le o (x (φ k)) hn_pos.le hk hd_pos
      have hu : (n : ℝ) / dist o (x (φ k)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hn_pos.le hd_pos.le, (div_le_one hd_pos).mpr hk⟩
      have hconv := busemannPotential_convex o nu hprob hu hpt
      rw [busemannPotential_self, mul_zero, zero_add] at hconv
      have hmul_lt : ((n : ℝ) / dist o (x (φ k))) * busemannPotential o nu (x (φ k)) <
          ((n : ℝ) / dist o (x (φ k))) * ((δ / 2) * dist o (x (φ k))) :=
        mul_lt_mul_of_pos_left (hxF (φ k)) (div_pos hn_pos hd_pos)
      have hsimp : ((n : ℝ) / dist o (x (φ k))) * ((δ / 2) * dist o (x (φ k))) =
          (δ / 2) * (n : ℝ) := by
        field_simp [hd_pos.ne']
      linarith
    have hF_tend : Tendsto (fun k => busemannPotential o nu (segPoint o (x (φ k)) (n : ℝ)))
        atTop (𝓝 (busemannPotential o nu (rayFrom o η (n : ℝ)))) :=
      ((continuous_busemannPotential o nu hprob).continuousAt.tendsto).comp (hφ_tend n)
    have hlim_le : busemannPotential o nu (rayFrom o η (n : ℝ)) ≤ (δ / 2) * (n : ℝ) :=
      le_of_tendsto hF_tend hF_ev
    exact (div_le_iff₀ hn_pos).mpr hlim_le
  -- Pass `n → ∞` to get `potentialSlope o nu η ≤ δ / 2`, contradicting `δ ≤ potentialSlope o nu η`
  have hslope_tend : Tendsto
      (fun n : ℕ => busemannPotential o nu (rayFrom o η (n : ℝ)) / (n : ℝ))
      atTop (𝓝 (potentialSlope o nu η)) :=
    (tendsto_busemannPotential_ray_slope o nu hprob η).comp tendsto_natCast_atTop_atTop
  have hslope_le : potentialSlope o nu η ≤ δ / 2 :=
    le_of_tendsto hslope_tend
      (Filter.eventually_atTop.mpr ⟨1, fun n hn => hF_le n hn⟩)
  have hslope_ge : δ ≤ potentialSlope o nu η := hslope η hηV
  linarith

/-! ### Theorem 1.3(3)(b) / Proposition 4.2 -/

/-- **Theorem 1.3(3)(b) / Proposition 4.2** (Exact drift, asymptotic slope formula, uniformly
positive slope, properness, and compact convex minimum locus of `F_ν`, version 1). -/
theorem theorem_1_3_part3b_proved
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
      M_min.Nonempty ∧ IsCompact M_min ∧ IsGeodConvex M_min) := by
  obtain ⟨hV_ne, hV_closed, hV_conv, hV_inv⟩ := isMinimalCarrier_props hV_min
  have hprob := isProbabilityMeasure_of_stationary rwData.hnu_stat
  -- Derive `K₀ = ∅` from Theorem 1.3(2)
  have hK0_empty : equatorialPoleSet o (topSupport o rwData.nu) = ∅ :=
    (theorem_1_3_part2_proved ρ o hgeom hRank H hH_fg hH_nonamen hH_noF2 μ rwData
      hBH99 hJung hHW hKle hAB hNoFin hLow hEqPole).1
  -- Derive `topSupport o rwData.nu ⊆ idealBoundary V`
  have hS_sub_V : topSupport o rwData.nu ⊆ idealBoundary V :=
    walk_topSupport_subset_idealBoundary rwData V ho hV_closed hV_conv hV_inv
  -- Part 1: Exact drift `(P_μ F_ν)(x) = F_ν(x) + rwData.drift`
  have hdrift : ∀ x ∈ V, markovAvg (ρ.comp H.subtype) μ (busemannPotential o rwData.nu) x =
      busemannPotential o rwData.nu x + rwData.drift := by
    intro x _
    rw [markovAvg_busemannPotential (ρ.comp H.subtype) o μ rwData.nu rwData.hnu_stat x,
      markovAvg_busemannPotential_o_eq_drift (ρ.comp H.subtype) o μ rwData]
  -- Part 2: Asymptotic slope formula
  have hslope_lim : ∀ η ∈ idealBoundary V,
      Tendsto (fun t : ℝ => busemannPotential o rwData.nu (rayFrom o η t) / t) atTop
        (𝓝 (potentialSlope o rwData.nu η)) :=
    fun η _ => tendsto_busemannPotential_ray_slope o rwData.nu hprob η
  -- Part 3: Minimum positive slope `δ > 0` on compact nonempty `idealBoundary V`
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  haveI : CompactSpace (VisualBoundary X) := compactSpace_visualBoundaryTopology o
  have hS_ne : (topSupport o rwData.nu).Nonempty := topSupport_nonempty o rwData.nu hprob
  have hbdry_ne : (idealBoundary V).Nonempty := hS_ne.mono hS_sub_V
  have hbdry_comp : IsCompact (idealBoundary V) :=
    (isClosed_idealBoundary o hV_ne hV_closed hV_conv).isCompact
  have hlsc_slope : LowerSemicontinuous (potentialSlope o rwData.nu) :=
    lowerSemicontinuous_potentialSlope_proved o rwData.nu hprob
  obtain ⟨η₀, hη₀V, hη₀_min⟩ :=
    exists_isMinOn_of_lowerSemicontinuous hbdry_ne hbdry_comp (potentialSlope o rwData.nu) hlsc_slope
  set δ := potentialSlope o rwData.nu η₀
  have hδ_pos : 0 < δ :=
    potentialSlope_pos o hBH99 rwData.nu hprob rwData.hnu_antipodal hK0_empty η₀
  -- Part 4: Eventual linear lower bound
  obtain ⟨R, hR⟩ := exists_linear_lower_bound_busemannPotential o ho hV_closed hV_conv
    rwData.nu hprob hδ_pos hη₀_min
  -- Part 5: Properness (compact sublevels)
  have hF_cont : Continuous (busemannPotential o rwData.nu) :=
    continuous_busemannPotential o rwData.nu hprob
  have hsublevel_comp : ∀ C : ℝ, IsCompact { x ∈ V | busemannPotential o rwData.nu x ≤ C } := by
    intro C
    have hclosed : IsClosed { x ∈ V | busemannPotential o rwData.nu x ≤ C } :=
      hV_closed.inter (isClosed_le hF_cont continuous_const)
    have hsub : { x ∈ V | busemannPotential o rwData.nu x ≤ C } ⊆
        Metric.closedBall o (max R (2 * C / δ)) := by
      intro x ⟨hxV, hxC⟩
      rw [Metric.mem_closedBall, dist_comm]
      by_cases hge : R ≤ dist o x
      · have hlin := hR x hxV hge
        have hle : dist o x ≤ 2 * C / δ := by
          rw [le_div_iff₀ hδ_pos]
          linarith
        exact hle.trans (le_max_right R _)
      · exact (le_of_not_ge hge).trans (le_max_left R _)
    exact IsCompact.of_isClosed_subset (isCompact_closedBall o _) hclosed hsub
  -- Part 6: Exact minimum locus `M_min`
  set M_min : Set X :=
    { x ∈ V | ∀ y ∈ V, busemannPotential o rwData.nu x ≤ busemannPotential o rwData.nu y }
  have hS0_ne : ({ x ∈ V | busemannPotential o rwData.nu x ≤ busemannPotential o rwData.nu o }).Nonempty :=
    ⟨o, ho, le_rfl⟩
  obtain ⟨x₀, ⟨hx₀V, hx₀_le_o⟩, hx₀_min⟩ :=
    (hsublevel_comp (busemannPotential o rwData.nu o)).exists_isMinOn hS0_ne hF_cont.continuousOn
  have hx₀_mem : x₀ ∈ M_min := by
    refine ⟨hx₀V, fun y hyV => ?_⟩
    by_cases hy : busemannPotential o rwData.nu y ≤ busemannPotential o rwData.nu o
    · exact hx₀_min ⟨hyV, hy⟩
    · linarith [lt_of_not_ge hy]
  have hM_eq : M_min = { x ∈ V | busemannPotential o rwData.nu x ≤ busemannPotential o rwData.nu x₀ } := by
    ext x
    simp only [M_min, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hxV, hxmin⟩
      exact ⟨hxV, hxmin x₀ hx₀V⟩
    · rintro ⟨hxV, hxle⟩
      exact ⟨hxV, fun y hyV => hxle.trans (hx₀_mem.2 y hyV)⟩
  have hM_comp : IsCompact M_min := by
    rw [hM_eq]
    exact hsublevel_comp (busemannPotential o rwData.nu x₀)
  have hM_conv : IsGeodConvex M_min := by
    rw [hM_eq, isGeodConvex_iff]
    intro x ⟨hxV, hxle⟩ y ⟨hyV, hyle⟩ u hu b hb
    refine ⟨(isGeodConvex_iff.mp hV_conv) x hxV y hyV u hu b hb, ?_⟩
    have hconv := busemannPotential_convex o rwData.nu hprob hu hb
    have hu0 : 0 ≤ u := hu.1
    have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
    nlinarith
  exact ⟨fun x y => abs_busemannPotential_sub_le o rwData.nu hprob x y,
    fun x y b u hu hb => busemannPotential_convex o rwData.nu hprob hu hb,
    hdrift, hslope_lim, δ, hδ_pos, hη₀_min, ⟨η₀, hη₀V, rfl⟩, ⟨R, hR⟩,
    hsublevel_comp, ⟨x₀, hx₀_mem⟩, hM_comp, hM_conv⟩

/-! ### Helper lemmas for Theorem 1.3(3)(c) (Proposition 4.3) -/

private lemma mem_idealBoundary_isoAct_iff {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] {V : Set X} {o : X} (ho : o ∈ V)
    (hV_closed : IsClosed V) (hV_conv : IsGeodConvex V)
    (g : X ≃ᵢ X) (hg_inv : ∀ v ∈ V, g v ∈ V) (hgi_inv : ∀ v ∈ V, g⁻¹ v ∈ V)
    (η : VisualBoundary X) :
    isoActBoundary g η ∈ idealBoundary V ↔ η ∈ idealBoundary V := by
  constructor
  · intro h
    refine mem_idealBoundary_of_rayFrom (x := g⁻¹ o) fun t ht => ?_
    have h1 : rayFrom (g⁻¹ o) η t = g⁻¹ (rayFrom o (isoActBoundary g η) t) := by
      have h2 := rayFrom_isoAct g⁻¹ o (isoActBoundary g η) ht
      rw [isoActBoundary_inv_cancel] at h2
      exact h2
    rw [h1]
    exact hgi_inv _ (rayFrom_mem_of_mem_idealBoundary hV_closed hV_conv ho h ht)
  · intro h
    refine mem_idealBoundary_of_rayFrom (x := g o) fun t ht => ?_
    rw [rayFrom_isoAct g o η ht]
    exact hg_inv _ (rayFrom_mem_of_mem_idealBoundary hV_closed hV_conv ho h ht)

private lemma idealBoundary_antipodalSublevel_eq {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) {V : Set X}
    (hV_closed : IsClosed V) (hV_conv : IsGeodConvex V)
    (hBH99 : BH99TitsCAT1Input o)
    {ξ ζ : VisualBoundary X} (hanti : angDist o ξ ζ = Real.pi)
    {t : ℝ} (hne : ({ x ∈ V | busemann o ξ x + busemann o ζ x ≤ t }).Nonempty) :
    idealBoundary { x ∈ V | busemann o ξ x + busemann o ζ x ≤ t } =
      antipodalSublevelBoundary o V ξ ζ := by
  set S_t := { x ∈ V | busemann o ξ x + busemann o ζ x ≤ t }
  have hS_closed : IsClosed S_t := by
    have hcont : Continuous (fun x : X => busemann o ξ x + busemann o ζ x) := by
      have h1 : Continuous (busemann o ξ) := by
        rw [Metric.continuous_iff]
        intro x ε hε
        exact ⟨ε, hε, fun y hy => by
          rw [Real.dist_eq]; exact lt_of_le_of_lt (abs_busemann_sub_le o ξ y x) hy⟩
      have h2 : Continuous (busemann o ζ) := by
        rw [Metric.continuous_iff]
        intro x ε hε
        exact ⟨ε, hε, fun y hy => by
          rw [Real.dist_eq]; exact lt_of_le_of_lt (abs_busemann_sub_le o ζ y x) hy⟩
      exact h1.add h2
    exact hV_closed.inter (isClosed_le hcont continuous_const)
  have hS_conv : IsGeodConvex S_t := by
    rw [isGeodConvex_iff]
    intro x ⟨hxV, hxt⟩ y ⟨hyV, hyt⟩ u hu b hb
    refine ⟨(isGeodConvex_iff.mp hV_conv) x hxV y hyV u hu b hb, ?_⟩
    have h1 := busemann_convex o ξ hu hb
    have h2 := busemann_convex o ζ hu hb
    have hu0 : 0 ≤ u := hu.1
    have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
    nlinarith
  obtain ⟨x₀, hx₀V, hx₀t⟩ := hne
  ext η
  simp only [antipodalSublevelBoundary, Set.mem_setOf_eq]
  constructor
  · intro hηS
    have hηV : η ∈ idealBoundary V := idealBoundary_mono (fun x hx => hx.1) hηS
    refine ⟨hηV, ?_⟩
    have hray_le : ∀ s : ℝ, 0 ≤ s →
        busemann o ξ (rayFrom x₀ η s) + busemann o ζ (rayFrom x₀ η s) ≤ t :=
      fun s hs => (rayFrom_mem_of_mem_idealBoundary hS_closed hS_conv ⟨hx₀V, hx₀t⟩ hηS hs).2
    have hslope : Tendsto
        (fun s : ℝ => (busemann o ξ (rayFrom x₀ η s) + busemann o ζ (rayFrom x₀ η s)) / s)
        atTop (𝓝 (-Real.cos (angDist o ξ η) + -Real.cos (angDist o ζ η))) := by
      have h1 := (tendsto_busemann_ray_slope o x₀ ξ η).add (tendsto_busemann_ray_slope o x₀ ζ η)
      exact h1.congr fun s => (add_div _ _ _).symm
    have hle_zero : -Real.cos (angDist o ξ η) + -Real.cos (angDist o ζ η) ≤ 0 := by
      have hdiv0 : Tendsto (fun s : ℝ => t / s) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      exact le_of_tendsto_of_tendsto hslope hdiv0
        (Filter.eventually_atTop.mpr ⟨1, fun s hs =>
          div_le_div_of_nonneg_right (hray_le s (by linarith)) (by linarith)⟩)
    have htri : Real.pi ≤ angDist o η ξ + angDist o η ζ := by
      have h := angDist_triangle_le o hBH99 ξ η ζ
      rw [hanti, angDist_symm o ξ η] at h
      exact h
    have hα_ge : 0 ≤ angDist o η ξ := angDist_nonneg o η ξ
    have hα_le : angDist o η ξ ≤ Real.pi := angDist_le_pi o η ξ
    have hβ_ge : 0 ≤ angDist o η ζ := angDist_nonneg o η ζ
    have hβ_le : angDist o η ζ ≤ Real.pi := angDist_le_pi o η ζ
    by_contra hne_pi
    have hlt : Real.pi - angDist o η ξ < angDist o η ζ := lt_of_le_of_ne (by linarith) (by intro h; apply hne_pi; linarith)
    have hstrict := Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨hβ_ge, hβ_le⟩ hlt
    rw [Real.cos_pi_sub] at hstrict
    rw [angDist_symm o ξ η, angDist_symm o ζ η] at hle_zero
    linarith
  · rintro ⟨hηV, hsum⟩
    refine mem_idealBoundary_of_rayFrom (x := x₀) fun s hs => ?_
    refine ⟨rayFrom_mem_of_mem_idealBoundary hV_closed hV_conv hx₀V hηV hs, ?_⟩
    by_cases hs0 : s = 0
    · rw [hs0, rayFrom_zero]
      exact hx₀t
    · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      -- Convexity of `g(T) = f(rayFrom x₀ η T)` along `rayFrom x₀ η`
      set f0 := busemann o ξ x₀ + busemann o ζ x₀
      have hdiff_le : ∀ T : ℝ, s < T →
          (busemann o ξ (rayFrom x₀ η s) + busemann o ζ (rayFrom x₀ η s) - f0) / s ≤
            (busemann o ξ (rayFrom x₀ η T) + busemann o ζ (rayFrom x₀ η T) - f0) / T := by
        intro T hsT
        have hT_pos : 0 < T := lt_trans hs_pos hsT
        have hpt := isPointAt_rayFrom_local x₀ η hs hsT.le hT_pos
        have hu : s / T ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hs hT_pos.le, (div_le_one hT_pos).mpr hsT.le⟩
        have h1 := busemann_convex o ξ hu hpt
        have h2 := busemann_convex o ζ hu hpt
        have hsum_conv : busemann o ξ (rayFrom x₀ η s) + busemann o ζ (rayFrom x₀ η s) ≤
            (1 - s / T) * f0 + (s / T) * (busemann o ξ (rayFrom x₀ η T) + busemann o ζ (rayFrom x₀ η T)) := by
          linarith
        have hrearr : busemann o ξ (rayFrom x₀ η s) + busemann o ζ (rayFrom x₀ η s) - f0 ≤
            (s / T) * (busemann o ξ (rayFrom x₀ η T) + busemann o ζ (rayFrom x₀ η T) - f0) := by
          linarith
        rw [div_le_div_iff₀ hs_pos hT_pos]
        have hmul := mul_le_mul_of_nonneg_right hrearr hT_pos.le
        have hcancel : (s / T) * (busemann o ξ (rayFrom x₀ η T) + busemann o ζ (rayFrom x₀ η T) - f0) * T =
            (busemann o ξ (rayFrom x₀ η T) + busemann o ζ (rayFrom x₀ η T) - f0) * s := by
          field_simp [hT_pos.ne']
        linarith
      have hslope_zero : Tendsto
          (fun T : ℝ => (busemann o ξ (rayFrom x₀ η T) + busemann o ζ (rayFrom x₀ η T) - f0) / T)
          atTop (𝓝 0) := by
        have h1 := (tendsto_busemann_ray_slope o x₀ ξ η).add (tendsto_busemann_ray_slope o x₀ ζ η)
        have h2 : Tendsto (fun T : ℝ => f0 / T) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have h3 := h1.sub h2
        have hval : -Real.cos (angDist o ξ η) + -Real.cos (angDist o ζ η) - 0 = 0 := by
          rw [angDist_symm o ξ η, angDist_symm o ζ η]
          have hβ : angDist o η ζ = Real.pi - angDist o η ξ := by linarith
          rw [hβ, Real.cos_pi_sub]
          ring
        rw [hval] at h3
        refine h3.congr fun T => ?_
        ring
      have hquot_le : (busemann o ξ (rayFrom x₀ η s) + busemann o ζ (rayFrom x₀ η s) - f0) / s ≤ 0 :=
        ge_of_tendsto hslope_zero
          (Filter.eventually_atTop.mpr ⟨s + 1, fun T hT => hdiff_le T (by linarith)⟩)
      have hsub_le : busemann o ξ (rayFrom x₀ η s) + busemann o ζ (rayFrom x₀ η s) - f0 ≤ 0 := by
        have h := mul_nonpos_of_nonpos_of_nonneg hquot_le hs_pos.le
        rwa [div_mul_cancel₀ _ hs_pos.ne'] at h
      linarith

private lemma jung_unique_center_antipodal {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) (V : Set X) (ho : o ∈ V)
    (hV_closed : IsClosed V) (hV_conv : IsGeodConvex V)
    (hV_dim : HasFiniteGeomTitsDim o V)
    (hBH99 : BH99TitsCAT1Input o) (hJung : MCF26JungCenterInput o V)
    (ξ ζ : VisualBoundary X) (_hξ : ξ ∈ idealBoundary V) (_hζ : ζ ∈ idealBoundary V)
    (hanti : angDist o ξ ζ = Real.pi)
    (hZstar_ne : (antipodalCenterSet o V ξ ζ).Nonempty) :
    ∃! c : VisualBoundary X,
      c ∈ antipodalCenterSet o V ξ ζ ∧
      ∀ x ∈ antipodalCenterSet o V ξ ζ, ∀ r : ℝ,
        (∀ z ∈ antipodalCenterSet o V ξ ζ, angDist o x z ≤ r) →
        (∀ z ∈ antipodalCenterSet o V ξ ζ, angDist o c z ≤ r) := by
  set S₀ : Set X := { x ∈ V | busemann o ξ x + busemann o ζ x ≤ 0 }
  have hS₀_ne : S₀.Nonempty := ⟨o, ho, by simp [busemann_self]⟩
  have hS₀_closed : IsClosed S₀ := by
    have hcont : Continuous (fun x : X => busemann o ξ x + busemann o ζ x) := by
      have h1 : Continuous (busemann o ξ) := by
        rw [Metric.continuous_iff]
        intro x ε hε
        exact ⟨ε, hε, fun y hy => by
          rw [Real.dist_eq]; exact lt_of_le_of_lt (abs_busemann_sub_le o ξ y x) hy⟩
      have h2 : Continuous (busemann o ζ) := by
        rw [Metric.continuous_iff]
        intro x ε hε
        exact ⟨ε, hε, fun y hy => by
          rw [Real.dist_eq]; exact lt_of_le_of_lt (abs_busemann_sub_le o ζ y x) hy⟩
      exact h1.add h2
    exact hV_closed.inter (isClosed_le hcont continuous_const)
  have hS₀_conv : IsGeodConvex S₀ := by
    rw [isGeodConvex_iff]
    intro x ⟨hxV, hxt⟩ y ⟨hyV, hyt⟩ u hu b hb
    refine ⟨(isGeodConvex_iff.mp hV_conv) x hxV y hyV u hu b hb, ?_⟩
    have h1 := busemann_convex o ξ hu hb
    have h2 := busemann_convex o ζ hu hb
    have hu0 : 0 ≤ u := hu.1
    have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
    nlinarith
  have hZ_eq : idealBoundary S₀ = antipodalSublevelBoundary o V ξ ζ :=
    idealBoundary_antipodalSublevel_eq o hV_closed hV_conv hBH99 hanti hS₀_ne
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  have hZ_closed : IsClosed (antipodalSublevelBoundary o V ξ ζ) := by
    rw [← hZ_eq]
    exact isClosed_idealBoundary o hS₀_ne hS₀_closed hS₀_conv
  have hball_closed : ∀ η : VisualBoundary X,
      IsClosed {α : VisualBoundary X | angDist o α η ≤ Real.pi / 2} := by
    intro η
    rw [← isOpen_compl_iff]
    have heq : {α : VisualBoundary X | angDist o α η ≤ Real.pi / 2}ᶜ =
        {α : VisualBoundary X | Real.pi / 2 < angDist o α η} := by
      ext α; simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le]
    rw [heq]
    exact isOpen_iff_mem_nhds.mpr fun α hα => lowerSemicontinuous_angDist_left o η α _ hα
  have hZstar_closed : IsClosed (antipodalCenterSet o V ξ ζ) := by
    have hZstar_eq : antipodalCenterSet o V ξ ζ =
        antipodalSublevelBoundary o V ξ ζ ∩
          ⋂ η ∈ antipodalSublevelBoundary o V ξ ζ,
            {α : VisualBoundary X | angDist o α η ≤ Real.pi / 2} := by
      ext α
      simp only [antipodalCenterSet, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [hZstar_eq]
    exact hZ_closed.inter (isClosed_biInter fun η _ => hball_closed η)
  have hZstar_comp : IsTitsComplete o (antipodalCenterSet o V ξ ζ) :=
    titsComplete_of_visualClosed_of_BH99 o hBH99 hZstar_closed
  have hZstar_pi : IsPiConvex o (antipodalCenterSet o V ξ ζ) := by
    let F : Option (antipodalSublevelBoundary o V ξ ζ) → Set (VisualBoundary X)
      | none => antipodalSublevelBoundary o V ξ ζ
      | some η => {α : VisualBoundary X | angDist o α η.1 ≤ Real.pi / 2}
    have hF_pi : ∀ i, IsPiConvex o (F i) := by
      rintro (_ | ⟨η, _hη⟩)
      · change IsPiConvex o (antipodalSublevelBoundary o V ξ ζ)
        rw [← hZ_eq]
        exact hBH99.piConvex_idealBoundary S₀ hS₀_closed hS₀_conv
      · exact hBH99.piConvex_closedTitsBall_halfPi η
    have hZstar_iInter : antipodalCenterSet o V ξ ζ = ⋂ i, F i := by
      ext α
      simp only [antipodalCenterSet, Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · rintro ⟨hαZ, hαle⟩ (_ | ⟨η, hη⟩)
        · exact hαZ
        · exact hαle η hη
      · intro hall
        exact ⟨hall none, fun η hη => hall (some ⟨η, hη⟩)⟩
    rw [hZstar_iInter]
    exact piConvex_iInter_of_BH99 o hBH99 hF_pi
  have hZstar_diam : ∀ α ∈ antipodalCenterSet o V ξ ζ, ∀ β ∈ antipodalCenterSet o V ξ ζ,
      titsDist o α β ≤ ENNReal.ofReal (Real.pi / 2) := by
    intro α hα β hβ
    have hle : angDist o α β ≤ Real.pi / 2 := hα.2 β hβ.1
    have hlt : angDist o α β < Real.pi := by linarith [Real.pi_pos]
    rw [hBH99.titsDist_eq_angDist_of_lt_pi α β hlt]
    exact ENNReal.ofReal_le_ofReal hle
  exact hJung.existsUnique_circumcenter hV_closed hV_conv hV_dim (antipodalCenterSet o V ξ ζ)
    hZstar_ne (fun α hα => hα.1.1) hZstar_comp hZstar_pi hZstar_diam

private lemma antipodalSum_no_min_of_no_line {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) {V : Set X}
    (hV_closed : IsClosed V) (hV_conv : IsGeodConvex V)
    {ξ ζ : VisualBoundary X} (hξ : ξ ∈ idealBoundary V) (hζ : ζ ∈ idealBoundary V)
    (hno_line : ¬ ∃ c : GeodesicLine X, (∀ t : ℝ, c.toFun t ∈ V) ∧
      c.posEndpoint = ξ ∧ c.negEndpoint = ζ) :
    ¬ ∃ x₀ ∈ V, ∀ y ∈ V,
      busemann o ξ x₀ + busemann o ζ x₀ ≤ busemann o ξ y + busemann o ζ y := by
  rintro ⟨x₀, hx₀V, hx₀_min⟩
  have h1 : ∀ s : ℝ, 0 ≤ s → rayFrom x₀ ξ s ∈ V :=
    fun s hs => rayFrom_mem_of_mem_idealBoundary hV_closed hV_conv hx₀V hξ hs
  have h2 : ∀ s : ℝ, 0 ≤ s → rayFrom x₀ ζ s ∈ V :=
    fun s hs => rayFrom_mem_of_mem_idealBoundary hV_closed hV_conv hx₀V hζ hs
  have hdist : ∀ s : ℝ, 0 ≤ s → dist (rayFrom x₀ ξ s) (rayFrom x₀ ζ s) = 2 * s := by
    intro s hs
    have hupper : dist (rayFrom x₀ ξ s) (rayFrom x₀ ζ s) ≤ 2 * s := by
      have htri := dist_triangle (rayFrom x₀ ξ s) x₀ (rayFrom x₀ ζ s)
      rw [dist_comm (rayFrom x₀ ξ s) x₀, dist_base_rayFrom x₀ ξ hs, dist_base_rayFrom x₀ ζ hs] at htri
      linarith
    have hlower : 2 * s ≤ dist (rayFrom x₀ ξ s) (rayFrom x₀ ζ s) := by
      have hmin_s := hx₀_min (rayFrom x₀ ξ s) (h1 s hs)
      have hb1 : busemann o ξ (rayFrom x₀ ξ s) - busemann o ξ x₀ = -s := by
        rw [← busemann_change_basepoint o x₀ ξ (rayFrom x₀ ξ s), busemann_rayFrom_self x₀ ξ hs]
      have hb2 : busemann o ζ (rayFrom x₀ ξ s) - busemann o ζ x₀ ≤
          dist (rayFrom x₀ ξ s) (rayFrom x₀ ζ s) - s := by
        rw [← busemann_change_basepoint o x₀ ζ (rayFrom x₀ ξ s)]
        have hlip := (abs_le.mp (abs_busemann_sub_le x₀ ζ (rayFrom x₀ ξ s) (rayFrom x₀ ζ s))).2
        rw [busemann_rayFrom_self x₀ ζ hs] at hlip
        linarith
      linarith
    exact le_antisymm hupper hlower
  exact hno_line (mk_geodesicLine_from_rays x₀ ξ ζ h1 h2 hdist)

private lemma exists_decreasing_sublevels_of_no_min {X : Type*} {V : Set X}
    (hV_ne : V.Nonempty) (f : X → ℝ)
    (hno_min : ¬ ∃ x₀ ∈ V, ∀ y ∈ V, f x₀ ≤ f y) :
    ∃ t : ℕ → ℝ, Antitone t ∧
      (∀ n : ℕ, ({ x ∈ V | f x ≤ t n }).Nonempty) ∧
      (⋂ n : ℕ, { x ∈ V | f x ≤ t n }) = ∅ := by
  by_cases hbdd : BddBelow (f '' V)
  · set m := sInf (f '' V)
    refine ⟨fun n => m + 1 / ((n : ℝ) + 1), ?_, ?_, ?_⟩
    · intro i j hij
      have hdiv : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by
        apply one_div_le_one_div_of_le
        · have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i; linarith
        · have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij; linarith
      linarith
    · intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by
        apply one_div_pos.mpr
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith
      by_contra hne
      have hlb : m + 1 / ((n : ℝ) + 1) ≤ m := by
        apply le_csInf (hV_ne.image f)
        rintro _ ⟨x, hxV, rfl⟩
        exact le_of_not_ge fun hle => hne ⟨x, hxV, hle⟩
      linarith
    · rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Set.mem_iInter] at hx
      have hxV : x ∈ V := (hx 0).1
      have hfx_le : f x ≤ m := by
        by_contra hgt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (lt_of_not_ge hgt))
        have hx_n := (hx n).2
        linarith
      exact hno_min ⟨x, hxV, fun y hyV => hfx_le.trans (csInf_le hbdd ⟨y, hyV, rfl⟩)⟩
  · refine ⟨fun n => -(n : ℝ), ?_, ?_, ?_⟩
    · intro i j hij
      have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
      linarith
    · intro n
      by_contra hne
      apply hbdd
      refine ⟨-(n : ℝ), ?_⟩
      rintro _ ⟨x, hxV, rfl⟩
      exact le_of_not_ge fun hle => hne ⟨x, hxV, hle⟩
    · rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Set.mem_iInter] at hx
      obtain ⟨n, hn⟩ := exists_nat_gt (-f x)
      have hx_n := (hx n).2
      linarith

private lemma isCanonicalAntipodalCenter_isoAct {X : Type*} [MetricSpace X] [CompleteCAT0Space X]
    [ProperSpace X] (o : X) {V : Set X} {ξ ζ c : VisualBoundary X}
    (g : X ≃ᵢ X)
    (heq_Z : antipodalSublevelBoundary o V (isoActBoundary g ξ) (isoActBoundary g ζ) =
      isoActBoundary g '' antipodalSublevelBoundary o V ξ ζ)
    (hc : IsCanonicalAntipodalCenter o V ξ ζ c) :
    IsCanonicalAntipodalCenter o V (isoActBoundary g ξ) (isoActBoundary g ζ) (isoActBoundary g c) := by
  have heq_Zstar : antipodalCenterSet o V (isoActBoundary g ξ) (isoActBoundary g ζ) =
      isoActBoundary g '' antipodalCenterSet o V ξ ζ := by
    ext α
    simp only [antipodalCenterSet, Set.mem_setOf_eq, Set.mem_image, heq_Z]
    constructor
    · rintro ⟨⟨a, haZ, rfl⟩, hle⟩
      refine ⟨a, ⟨haZ, fun η hηZ => ?_⟩, rfl⟩
      have h := hle (isoActBoundary g η) ⟨η, hηZ, rfl⟩
      rwa [angDist_isoAct] at h
    · rintro ⟨a, ⟨haZ, hle⟩, rfl⟩
      refine ⟨⟨a, haZ, rfl⟩, ?_⟩
      rintro _ ⟨η, hηZ, rfl⟩
      rw [angDist_isoAct]
      exact hle η hηZ
  obtain ⟨hc_mem, hc_circ, hc_ξ, hc_ζ⟩ := hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heq_Zstar]
    exact ⟨c, hc_mem, rfl⟩
  · intro x' hx' r hxr
    rw [heq_Zstar] at hx'
    obtain ⟨x, hx_mem, rfl⟩ := hx'
    have hxr_orig : ∀ z ∈ antipodalCenterSet o V ξ ζ, angDist o x z ≤ r := by
      intro z hz
      have h := hxr (isoActBoundary g z) (by rw [heq_Zstar]; exact ⟨z, hz, rfl⟩)
      rwa [angDist_isoAct] at h
    have hcr := hc_circ x hx_mem r hxr_orig
    intro z' hz'
    rw [heq_Zstar] at hz'
    obtain ⟨z, hz_mem, rfl⟩ := hz'
    rw [angDist_isoAct]
    exact hcr z hz_mem
  · rw [angDist_isoAct]
    exact hc_ξ
  · rw [angDist_isoAct]
    exact hc_ζ

/-! ### Theorem 1.3(3)(c) / Proposition 4.3 -/

/-- **Theorem 1.3(3)(c) / Proposition 4.3** (Exact sublevel boundary `Z(ξ, ζ)` with basepoint
independence, symmetry, and `H`-equivariance, nonattainment of infimum, and unique canonical
`H`-equivariant midpoint `c(ξ, ζ) ∈ Z*(ξ, ζ)` for non-joined antipodal pairs, version 1). -/
theorem theorem_1_3_part3c_proved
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
          (isoActBoundary (ρ h) ξ) (isoActBoundary (ρ h) ζ) (isoActBoundary (ρ h) c)) := by
  -- Part 1: Exact sublevel boundary
  have hsublevel : ∀ t : ℝ, ({ x ∈ V | busemann o ξ x + busemann o ζ x ≤ t }).Nonempty →
      idealBoundary { x ∈ V | busemann o ξ x + busemann o ζ x ≤ t } =
        antipodalSublevelBoundary o V ξ ζ :=
    fun _ hne => idealBoundary_antipodalSublevel_eq o hV_closed hV_conv hBH99 hanti hne
  -- Part 2: Basepoint independence
  have hbase : ∀ o' : X, antipodalSublevelBoundary o' V ξ ζ = antipodalSublevelBoundary o V ξ ζ := by
    intro o'
    ext η
    simp [antipodalSublevelBoundary, angDist_basepoint_indep o' o]
  -- Part 3: Symmetry
  have hsymm : antipodalSublevelBoundary o V ξ ζ = antipodalSublevelBoundary o V ζ ξ := by
    ext η
    simp [antipodalSublevelBoundary, add_comm]
  -- Part 4: `H`-equivariance
  have hequiv : ∀ h : H,
      antipodalSublevelBoundary o V (isoActBoundary (ρ h) ξ) (isoActBoundary (ρ h) ζ) =
        isoActBoundary (ρ h) '' antipodalSublevelBoundary o V ξ ζ := by
    intro h
    have hgi : ∀ v ∈ V, (ρ h)⁻¹ v ∈ V := by
      intro v hv
      have hinv : (ρ h)⁻¹ = ρ h⁻¹ := (map_inv ρ h).symm
      rw [hinv]
      exact hV_inv h⁻¹ v hv
    ext η
    simp only [antipodalSublevelBoundary, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨hηV, hsum⟩
      refine ⟨isoActBoundary (ρ h)⁻¹ η, ⟨?_, ?_⟩, isoActBoundary_cancel_inv (ρ h) η⟩
      · have h1 := (mem_idealBoundary_isoAct_iff ho hV_closed hV_conv (ρ h) (hV_inv h) hgi
          (isoActBoundary (ρ h)⁻¹ η)).mp
        rw [isoActBoundary_cancel_inv] at h1
        exact h1 hηV
      · have h1 : angDist o (isoActBoundary (ρ h)⁻¹ η) ξ = angDist o η (isoActBoundary (ρ h) ξ) := by
          rw [← angDist_isoAct o (ρ h) (isoActBoundary (ρ h)⁻¹ η) ξ, isoActBoundary_cancel_inv]
        have h2 : angDist o (isoActBoundary (ρ h)⁻¹ η) ζ = angDist o η (isoActBoundary (ρ h) ζ) := by
          rw [← angDist_isoAct o (ρ h) (isoActBoundary (ρ h)⁻¹ η) ζ, isoActBoundary_cancel_inv]
        rw [h1, h2]
        exact hsum
    · rintro ⟨η', ⟨hη'V, hsum⟩, rfl⟩
      refine ⟨(mem_idealBoundary_isoAct_iff ho hV_closed hV_conv (ρ h) (hV_inv h) hgi η').mpr hη'V, ?_⟩
      rw [angDist_isoAct, angDist_isoAct]
      exact hsum
  -- Part 5: Non-joined antipodal pair
  refine ⟨hsublevel, hbase, hsymm, hequiv, ?_⟩
  intro hno_line
  have hno_min := antipodalSum_no_min_of_no_line o hV_closed hV_conv hξ hζ hno_line
  refine ⟨hno_min, ?_⟩
  -- Construct decreasing nonempty closed convex sublevels with empty intersection
  obtain ⟨t, ht_anti, ht_ne, ht_empty⟩ :=
    exists_decreasing_sublevels_of_no_min ⟨o, ho⟩ (fun x => busemann o ξ x + busemann o ζ x) hno_min
  let C : ℕ → Set X := fun n => { x ∈ V | busemann o ξ x + busemann o ζ x ≤ t n }
  have hC_sub : ∀ n, C n ⊆ V := fun _ _ hx => hx.1
  have hC_closed : ∀ n, IsClosed (C n) := by
    intro n
    have hcont : Continuous (fun x : X => busemann o ξ x + busemann o ζ x) := by
      have h1 : Continuous (busemann o ξ) := by
        rw [Metric.continuous_iff]
        intro x ε hε
        exact ⟨ε, hε, fun y hy => by
          rw [Real.dist_eq]; exact lt_of_le_of_lt (abs_busemann_sub_le o ξ y x) hy⟩
      have h2 : Continuous (busemann o ζ) := by
        rw [Metric.continuous_iff]
        intro x ε hε
        exact ⟨ε, hε, fun y hy => by
          rw [Real.dist_eq]; exact lt_of_le_of_lt (abs_busemann_sub_le o ζ y x) hy⟩
      exact h1.add h2
    exact hV_closed.inter (isClosed_le hcont continuous_const)
  have hC_conv : ∀ n, IsGeodConvex (C n) := by
    intro n
    rw [isGeodConvex_iff]
    intro x ⟨hxV, hxt⟩ y ⟨hyV, hyt⟩ u hu b hb
    refine ⟨(isGeodConvex_iff.mp hV_conv) x hxV y hyV u hu b hb, ?_⟩
    have h1 := busemann_convex o ξ hu hb
    have h2 := busemann_convex o ζ hu hb
    have hu0 : 0 ≤ u := hu.1
    have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
    nlinarith
  have hC_anti : Antitone C := fun i j hij x ⟨hxV, hxt⟩ => ⟨hxV, hxt.trans (ht_anti hij)⟩
  -- Apply `decreasing_sublevel_center` to obtain `Zstar.Nonempty`
  have hdec := decreasing_sublevel_center ho hV_closed hV_conv hV_dim hBH99 hJung C
    hC_sub ht_ne hC_closed hC_conv hC_anti ht_empty
    tendsto_busemann (fun p q ξ' x => busemann_change_basepoint q p ξ' x) busemann_self
    (fun p ξ' _ _ _ _ hu hb => busemann_convex p ξ' hu hb)
    abs_busemann_sub_le (fun p ξ' η' => tendsto_busemann_ray_slope p p ξ' η')
  have hZ_eq : (⋂ n : ℕ, idealBoundary (C n)) = antipodalSublevelBoundary o V ξ ζ := by
    have hall : ∀ n : ℕ, idealBoundary (C n) = antipodalSublevelBoundary o V ξ ζ :=
      fun n => hsublevel (t n) (ht_ne n)
    simp only [hall, Set.iInter_const]
  have hZstar_ne : (antipodalCenterSet o V ξ ζ).Nonempty := by
    have h := hdec.2.1
    rw [hZ_eq] at h
    exact h
  -- Obtain the unique Jung center `c ∈ Z*(ξ, ζ)`
  obtain ⟨c, ⟨hc_mem, hc_circ⟩, hc_uniq⟩ :=
    jung_unique_center_antipodal o V ho hV_closed hV_conv hV_dim hBH99 hJung ξ ζ hξ hζ hanti hZstar_ne
  -- Verify `angDist o c ξ = π / 2` and `angDist o c ζ = π / 2`
  have hξ_memZ : ξ ∈ antipodalSublevelBoundary o V ξ ζ := by
    refine ⟨hξ, ?_⟩
    rw [angDist_self, zero_add, hanti]
  have hζ_memZ : ζ ∈ antipodalSublevelBoundary o V ξ ζ := by
    refine ⟨hζ, ?_⟩
    rw [angDist_symm, hanti, angDist_self, add_zero]
  have hc_le_ξ : angDist o c ξ ≤ Real.pi / 2 := hc_mem.2 ξ hξ_memZ
  have hc_le_ζ : angDist o c ζ ≤ Real.pi / 2 := hc_mem.2 ζ hζ_memZ
  have hc_sum : angDist o c ξ + angDist o c ζ = Real.pi := hc_mem.1.2
  have hc_eq_ξ : angDist o c ξ = Real.pi / 2 := by linarith
  have hc_eq_ζ : angDist o c ζ = Real.pi / 2 := by linarith
  have hc_canon : IsCanonicalAntipodalCenter o V ξ ζ c :=
    ⟨hc_mem, hc_circ, hc_eq_ξ, hc_eq_ζ⟩
  refine ⟨c, ⟨hc_canon, fun h => isCanonicalAntipodalCenter_isoAct o (ρ h) (hequiv h) hc_canon⟩, ?_⟩
  rintro c' ⟨hc'_canon, _⟩
  exact hc_uniq c' ⟨hc'_canon.1, hc'_canon.2.1⟩

end CatZeroRigidity
