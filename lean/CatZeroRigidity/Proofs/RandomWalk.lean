-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CatZeroRigidity.Defs.Rank3
public import CatZeroRigidity.Proofs.Boundary

/-!
# Random-walk finite-prefix expectation identities and carrier support inclusion

Proves internally from the genuine measurable i.i.d. finite-prefix product law `rwData.step_iid_law`
(zero own-paper expectation identities assumed in `STA26RandomWalkData`!):
1. `walk_integral_finPrefix`: expectation of any function of `(step 0 ω, ..., step (n-1) ω)` equals
   the finite product sum over `Fin n → μ.support`.
2. `walk_step_rev_symm`: reversed-block symmetry identity `E|ψ(Z_n⁻¹ o) - ψ(R_N o)| = E|ψ(Z_n o) - ψ(Z_N o)|`.
3. `walk_step_indep_block`: disjoint-block independence `E[φ(Z_N o) ψ(R_N o)] = E[φ(Z_N o)] E[ψ(Z_N o)]`
   for `2 * N < n`.
4. `walk_step_law_eq_left`: Markov-operator identity `E[F(Z_n o)] = (P_μ^[n] F)(o)`.
5. `walk_integral_eta_inf`: pushforward integral equality `∫ φ(η_inf ω) dP = ∫ φ(w) dν`.
6. `walk_topSupport_subset_idealBoundary`: whenever `o ∈ V` for closed convex `H`-invariant `V`,
   `topSupport o rwData.nu ⊆ idealBoundary V`.
-/

@[expose] public section

namespace CatZeroRigidity

open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators Classical

/-- Right random walk `Z_k(ω) = step 0 ω * ⋯ * step (k-1) ω`. -/
def rightWalk {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    (rwData : STA26RandomWalkData ρ o μ) (k : ℕ) (ω : rwData.Ω) : H :=
  (List.range k).foldl (fun acc i => acc * rwData.step i ω) 1

/-- Reversed trailing block `R_{n, k}(ω) = (step (n-1) ω)⁻¹ * ⋯ * (step (n-k) ω)⁻¹`. -/
def revWalk {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    (rwData : STA26RandomWalkData ρ o μ) (n k : ℕ) (ω : rwData.Ω) : H :=
  (List.range k).foldl (fun acc i => acc * (rwData.step (n - 1 - i) ω)⁻¹) 1

private theorem mem_support_inv {H : Type*} [Group H] (μ : SymmetricFinSuppGenProb H)
    {h : H} (hh : h ∈ μ.support) : h⁻¹ ∈ μ.support := by
  rw [μ.mem_support_iff] at hh ⊢
  rwa [μ.symm]

private theorem sum_support_eq_one {H : Type*} [Group H] (μ : SymmetricFinSuppGenProb H) :
    ∑ a : μ.support, μ.prob a.1 = 1 := by
  rw [← μ.sum_eq_one]
  exact Finset.sum_attach μ.support μ.prob

private theorem sum_prod_support_eq_one {H : Type*} [Group H] (μ : SymmetricFinSuppGenProb H)
    (m : ℕ) : ∑ a : Fin m → μ.support, ∏ i : Fin m, μ.prob (a i).1 = 1 := by
  have h := (Fintype.prod_sum (fun (_ : Fin m) (x : μ.support) => μ.prob x.1)).symm
  rw [h]
  exact Finset.prod_eq_one fun _ _ => sum_support_eq_one μ

/-- Expectation of any function of the first `n` increments equals the exact finite sum weighted
by `∏ i, μ.prob (a i)`. -/
theorem walk_integral_finPrefix
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    (rwData : STA26RandomWalkData ρ o μ)
    (n : ℕ) (f : (Fin n → H) → ℝ) :
    letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
    (∫ ω, f (fun i : Fin n => rwData.step i.1 ω) ∂rwData.P) =
      ∑ a : Fin n → μ.support, (∏ i : Fin n, μ.prob (a i).1) * f (fun i => (a i).1) := by
  letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
  haveI : IsProbabilityMeasure rwData.P := rwData.hP_prob
  let E : (Fin n → μ.support) → Set rwData.Ω :=
    fun a => { ω | ∀ i : Fin n, rwData.step i.1 ω = (a i).1 }
  have hE_meas : ∀ a : Fin n → μ.support, MeasurableSet (E a) := by
    intro a
    have hEq : E a = ⋂ i ∈ (Finset.univ : Finset (Fin n)), { ω | rwData.step i.1 ω = (a i).1 } := by
      ext ω
      simp [E]
    rw [hEq]
    exact Finset.measurableSet_biInter _ (fun i _ => rwData.step_measurable i.1 (a i).1)
  have h_pw : ∀ ω : rwData.Ω,
      f (fun i : Fin n => rwData.step i.1 ω) =
        ∑ a : Fin n → μ.support, (E a).indicator (fun _ => f (fun i => (a i).1)) ω := by
    intro ω
    let a₀ : Fin n → μ.support := fun i => ⟨rwData.step i.1 ω, rwData.step_mem i.1 ω⟩
    rw [Finset.sum_eq_single a₀]
    · have hmem : ω ∈ E a₀ := fun i => rfl
      simp [Set.indicator_of_mem hmem, a₀]
    · intro b _ hb
      have hnmem : ω ∉ E b := by
        intro h
        apply hb
        funext i
        exact Subtype.ext (h i).symm
      exact Set.indicator_of_notMem hnmem _
    · intro h
      exact absurd (Finset.mem_univ a₀) h
  simp_rw [h_pw]
  rw [integral_finset_sum Finset.univ (fun a _ =>
    (integrable_const (f (fun i => (a i).1))).indicator (hE_meas a))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_indicator_const _ (hE_meas a), smul_eq_mul]
  congr 1
  have hP : rwData.P (E a) = ∏ i : Fin n, ENNReal.ofReal (μ.prob (a i).1) :=
    rwData.step_iid_law n (fun i => (a i).1)
  change (rwData.P (E a)).toReal = ∏ i : Fin n, μ.prob (a i).1
  rw [hP, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact ENNReal.toReal_ofReal (μ.prob_nonneg (a i).1)

private def prefixProd {H : Type*} [Group H] {n : ℕ} : (k : ℕ) → k ≤ n → (Fin n → H) → H
  | 0, _, _ => 1
  | k + 1, hk, a => prefixProd k (Nat.le_of_succ_le hk) a * a ⟨k, hk⟩

private def revPrefixProd {H : Type*} [Group H] {n : ℕ} : (k : ℕ) → k ≤ n → (Fin n → H) → H
  | 0, _, _ => 1
  | k + 1, hk, a => revPrefixProd k (Nat.le_of_succ_le hk) a * (a ⟨n - 1 - k, by omega⟩)⁻¹

private theorem prefixProd_congr {H : Type*} [Group H] {n : ℕ} (k : ℕ) (hk₁ hk₂ : k ≤ n)
    {a b : Fin n → H} (hab : ∀ (i : ℕ) (hi : i < k), a ⟨i, Nat.lt_of_lt_of_le hi hk₁⟩ =
      b ⟨i, Nat.lt_of_lt_of_le hi hk₂⟩) :
    prefixProd k hk₁ a = prefixProd k hk₂ b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [prefixProd]
    rw [ih _ _ (fun i hi => hab i (Nat.lt_succ_of_lt hi)), hab k (Nat.lt_succ_self k)]

private theorem revPrefixProd_congr {H : Type*} [Group H] {n : ℕ} (k : ℕ) (hk₁ hk₂ : k ≤ n)
    {a b : Fin n → H} (hab : ∀ (i : ℕ) (hi : i < k), a ⟨n - 1 - i, by omega⟩ =
      b ⟨n - 1 - i, by omega⟩) :
    revPrefixProd k hk₁ a = revPrefixProd k hk₂ b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [revPrefixProd]
    rw [ih _ _ (fun i hi => hab i (Nat.lt_succ_of_lt hi)), hab k (Nat.lt_succ_self k)]

private theorem rightWalk_eq_prefixProd
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    (rwData : STA26RandomWalkData ρ o μ)
    {n k : ℕ} (hk : k ≤ n) (ω : rwData.Ω) :
    rightWalk rwData k ω = prefixProd k hk (fun i : Fin n => rwData.step i.1 ω) := by
  unfold rightWalk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [prefixProd]
    rw [ih (Nat.le_of_succ_le hk)]

private theorem revWalk_eq_revPrefixProd
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    (rwData : STA26RandomWalkData ρ o μ)
    {n k : ℕ} (hk : k ≤ n) (ω : rwData.Ω) :
    revWalk rwData n k ω = revPrefixProd k hk (fun i : Fin n => rwData.step i.1 ω) := by
  unfold revWalk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [revPrefixProd]
    rw [ih (Nat.le_of_succ_le hk)]

private theorem prefixProd_cons {H : Type*} [Group H] (n : ℕ) (g : H) (a : Fin n → H) :
    prefixProd (n + 1) le_rfl (Fin.cons (α := fun _ => H) g a) = g * prefixProd n le_rfl a := by
  let ca : Fin (n + 1) → H := Fin.cons (α := fun _ => H) g a
  have haux : ∀ (k : ℕ) (hk : k ≤ n),
      prefixProd (k + 1) (Nat.succ_le_succ hk) ca = g * prefixProd k hk a := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp [prefixProd, ca]
    | succ k ih =>
      intro hk
      change prefixProd (k + 1) (Nat.succ_le_succ (Nat.le_of_succ_le hk)) ca *
          ca ⟨k + 1, Nat.succ_le_succ hk⟩ =
        g * (prefixProd k (Nat.le_of_succ_le hk) a * a ⟨k, hk⟩)
      rw [ih (Nat.le_of_succ_le hk)]
      have hcons : ca ⟨k + 1, Nat.succ_le_succ hk⟩ = a ⟨k, hk⟩ := rfl
      rw [hcons, mul_assoc]
  exact haux n le_rfl

private theorem prefixProd_inv_eq_revPrefixProd {H : Type*} [Group H] :
    ∀ (n : ℕ) (a : Fin n → H), (prefixProd n le_rfl a)⁻¹ = revPrefixProd n le_rfl a
  | 0, _ => by simp [prefixProd, revPrefixProd]
  | n + 1, a => by
    have ha : a = Fin.cons (a 0) (Fin.tail a) := (Fin.cons_self_tail a).symm
    conv_lhs => rw [ha]
    rw [prefixProd_cons n (a 0) (Fin.tail a), mul_inv_rev,
        prefixProd_inv_eq_revPrefixProd n (Fin.tail a)]
    have hrec : ∀ (k : ℕ) (hk : k ≤ n),
        revPrefixProd k hk (Fin.tail a) =
          revPrefixProd k (Nat.le_succ_of_le hk) a := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        simp only [revPrefixProd]
        rw [ih (Nat.le_of_succ_le hk)]
        congr 2
        change Fin.tail a ⟨n - 1 - k, _⟩ = a ⟨n + 1 - 1 - k, _⟩
        dsimp [Fin.tail, Fin.succ]
        congr 1; ext; dsimp; omega
    have hlast : (⟨n + 1 - 1 - n, by omega⟩ : Fin (n + 1)) = 0 := by ext; dsimp; omega
    change revPrefixProd n le_rfl (Fin.tail a) * (a 0)⁻¹ =
      revPrefixProd n (Nat.le_succ n) a * (a ⟨n + 1 - 1 - n, by omega⟩)⁻¹
    rw [hrec n le_rfl, hlast]

/-- Reversed-block symmetry (`paper.tex:635–641`): for `N ≤ n`,
`E|ψ(Z_n⁻¹ o) - ψ(R_{n, N} o)| = E|ψ(Z_n o) - ψ(Z_N o)|`. -/
theorem walk_step_rev_symm
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    (rwData : STA26RandomWalkData ρ o μ)
    (N n : ℕ) (hNn : N ≤ n) (ψ : VisualCompactification X → ℝ) :
    letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
    (∫ ω, |ψ (Sum.inl (ρ (rightWalk rwData n ω)⁻¹ o)) -
        ψ (Sum.inl (ρ (revWalk rwData n N ω) o))| ∂rwData.P) =
      (∫ ω, |ψ (Sum.inl (ρ (rightWalk rwData n ω) o)) -
        ψ (Sum.inl (ρ (rightWalk rwData N ω) o))| ∂rwData.P) := by
  letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
  let fL : (Fin n → H) → ℝ := fun a =>
    |ψ (Sum.inl (ρ (prefixProd n le_rfl a)⁻¹ o)) -
      ψ (Sum.inl (ρ (revPrefixProd N hNn a) o))|
  let fR : (Fin n → H) → ℝ := fun a =>
    |ψ (Sum.inl (ρ (prefixProd n le_rfl a) o)) -
      ψ (Sum.inl (ρ (prefixProd N hNn a) o))|
  have hL : (∫ ω, |ψ (Sum.inl (ρ (rightWalk rwData n ω)⁻¹ o)) -
      ψ (Sum.inl (ρ (revWalk rwData n N ω) o))| ∂rwData.P) =
      (∫ ω, fL (fun i : Fin n => rwData.step i.1 ω) ∂rwData.P) := by
    congr 1; ext ω
    dsimp [fL]
    rw [rightWalk_eq_prefixProd rwData le_rfl ω, revWalk_eq_revPrefixProd rwData hNn ω]
  have hR : (∫ ω, |ψ (Sum.inl (ρ (rightWalk rwData n ω) o)) -
      ψ (Sum.inl (ρ (rightWalk rwData N ω) o))| ∂rwData.P) =
      (∫ ω, fR (fun i : Fin n => rwData.step i.1 ω) ∂rwData.P) := by
    congr 1; ext ω
    dsimp [fR]
    rw [rightWalk_eq_prefixProd rwData le_rfl ω, rightWalk_eq_prefixProd rwData hNn ω]
  rw [hL, hR, walk_integral_finPrefix rwData n fL, walk_integral_finPrefix rwData n fR]
  let σ_fun : (Fin n → μ.support) → (Fin n → μ.support) :=
    fun a i => ⟨(a ⟨n - 1 - i.1, by omega⟩).1⁻¹, mem_support_inv μ (a _).2⟩
  have hσ_invol : Function.Involutive σ_fun := by
    intro a; funext i; apply Subtype.ext
    dsimp [σ_fun]
    have hidx : (⟨n - 1 - (n - 1 - i.1), by omega⟩ : Fin n) = i := by
      ext; dsimp; omega
    rw [hidx, inv_inv]
  let σ : (Fin n → μ.support) ≃ (Fin n → μ.support) := hσ_invol.toPerm σ_fun
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hprob : (∏ i : Fin n, μ.prob ((σ a) i).1) = ∏ i : Fin n, μ.prob (a i).1 := by
    let revIdx : Fin n ≃ Fin n :=
      { toFun := fun i => ⟨n - 1 - i.1, by omega⟩
        invFun := fun i => ⟨n - 1 - i.1, by omega⟩
        left_inv := fun i => by ext; dsimp; omega
        right_inv := fun i => by ext; dsimp; omega }
    calc (∏ i : Fin n, μ.prob ((σ a) i).1)
        = ∏ i : Fin n, μ.prob (a (revIdx i)).1 := by
          refine Finset.prod_congr rfl fun i _ => ?_
          change μ.prob (a (revIdx i)).1⁻¹ = μ.prob (a (revIdx i)).1
          exact μ.symm _
      _ = ∏ i : Fin n, μ.prob (a i).1 := Equiv.prod_comp revIdx (fun i => μ.prob (a i).1)
  have hval : fL (fun i => ((σ a) i).1) = fR (fun i => (a i).1) := by
    dsimp [fL, fR]
    have h1 : ∀ (k : ℕ) (hk : k ≤ n),
        prefixProd k hk (fun i => ((σ a) i).1) = revPrefixProd k hk (fun i => (a i).1) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        simp only [prefixProd, revPrefixProd]
        rw [ih (Nat.le_of_succ_le hk)]
        rfl
    have h2 : ∀ (k : ℕ) (hk : k ≤ n),
        revPrefixProd k hk (fun i => ((σ a) i).1) = prefixProd k hk (fun i => (a i).1) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        simp only [revPrefixProd, prefixProd]
        rw [ih (Nat.le_of_succ_le hk)]
        dsimp [σ, σ_fun]
        have hidx : (⟨n - 1 - (n - 1 - k), by omega⟩ : Fin n) = ⟨k, hk⟩ := by ext; dsimp; omega
        rw [hidx, inv_inv]
    rw [h1 n le_rfl, ← prefixProd_inv_eq_revPrefixProd n (fun i => (a i).1), inv_inv, h2 N hNn]
  rw [hprob, hval]

/-- Disjoint-block independence (`paper.tex:648–650`): for `2 * N < n`,
`E[φ(Z_N o) * ψ(R_{n, N} o)] = E[φ(Z_N o)] * E[ψ(Z_N o)]`. -/
theorem walk_step_indep_block
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    (rwData : STA26RandomWalkData ρ o μ)
    (N n : ℕ) (h2Nn : 2 * N < n) (φ ψ : VisualCompactification X → ℝ) :
    letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
    (∫ ω, φ (Sum.inl (ρ (rightWalk rwData N ω) o)) *
        ψ (Sum.inl (ρ (revWalk rwData n N ω) o)) ∂rwData.P) =
      (∫ ω, φ (Sum.inl (ρ (rightWalk rwData N ω) o)) ∂rwData.P) *
      (∫ ω, ψ (Sum.inl (ρ (rightWalk rwData N ω) o)) ∂rwData.P) := by
  letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
  have hNn : N ≤ n := by omega
  let fL : (Fin n → H) → ℝ := fun a =>
    φ (Sum.inl (ρ (prefixProd N hNn a) o)) *
      ψ (Sum.inl (ρ (revPrefixProd N hNn a) o))
  let fφ : (Fin N → H) → ℝ := fun p => φ (Sum.inl (ρ (prefixProd N le_rfl p) o))
  let fψ : (Fin N → H) → ℝ := fun q => ψ (Sum.inl (ρ (prefixProd N le_rfl q) o))
  have hLHS : (∫ ω, φ (Sum.inl (ρ (rightWalk rwData N ω) o)) *
      ψ (Sum.inl (ρ (revWalk rwData n N ω) o)) ∂rwData.P) =
      (∫ ω, fL (fun i : Fin n => rwData.step i.1 ω) ∂rwData.P) := by
    congr 1; ext ω
    dsimp [fL]
    rw [rightWalk_eq_prefixProd rwData hNn ω, revWalk_eq_revPrefixProd rwData hNn ω]
  have hR1 : (∫ ω, φ (Sum.inl (ρ (rightWalk rwData N ω) o)) ∂rwData.P) =
      (∫ ω, fφ (fun i : Fin N => rwData.step i.1 ω) ∂rwData.P) := by
    congr 1; ext ω
    dsimp [fφ]
    rw [rightWalk_eq_prefixProd rwData le_rfl ω]
  have hR2 : (∫ ω, ψ (Sum.inl (ρ (rightWalk rwData N ω) o)) ∂rwData.P) =
      (∫ ω, fψ (fun i : Fin N => rwData.step i.1 ω) ∂rwData.P) := by
    congr 1; ext ω
    dsimp [fψ]
    rw [rightWalk_eq_prefixProd rwData le_rfl ω]
  rw [hLHS, hR1, hR2,
      walk_integral_finPrefix rwData n fL,
      walk_integral_finPrefix rwData N fφ,
      walk_integral_finPrefix rwData N fψ]
  let splitTo : (Fin n → μ.support) →
      (Fin N → μ.support) × (Fin (n - 2 * N) → μ.support) × (Fin N → μ.support) :=
    fun a =>
      (fun i => a ⟨i.1, by omega⟩,
       fun j => a ⟨N + j.1, by omega⟩,
       fun k => ⟨(a ⟨n - 1 - k.1, by omega⟩).1⁻¹, mem_support_inv μ (a _).2⟩)
  let splitInv :
      (Fin N → μ.support) × (Fin (n - 2 * N) → μ.support) × (Fin N → μ.support) →
      (Fin n → μ.support) :=
    fun ⟨p, m, q⟩ i =>
      if h1 : i.1 < N then p ⟨i.1, h1⟩
      else if h2 : i.1 < n - N then m ⟨i.1 - N, by omega⟩
      else ⟨(q ⟨n - 1 - i.1, by omega⟩).1⁻¹, mem_support_inv μ (q _).2⟩
  let eSplit : (Fin n → μ.support) ≃
      (Fin N → μ.support) × (Fin (n - 2 * N) → μ.support) × (Fin N → μ.support) :=
    { toFun := splitTo
      invFun := splitInv
      left_inv := fun a => by
        funext i
        dsimp [splitTo, splitInv]
        split_ifs with h1 h2
        · rfl
        · congr 1; ext; dsimp; omega
        · apply Subtype.ext
          change (a ⟨n - 1 - (n - 1 - i.1), _⟩).1⁻¹⁻¹ = (a i).1
          have hidx : (⟨n - 1 - (n - 1 - i.1), by omega⟩ : Fin n) = i := by ext; dsimp; omega
          rw [hidx, inv_inv]
      right_inv := fun ⟨p, m, q⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext i; dsimp [splitTo, splitInv]; rw [dif_pos i.2]
        · funext i; dsimp [splitTo, splitInv]
          have h1 : ¬ (N + i.1 < N) := by omega
          have h2 : N + i.1 < n - N := by omega
          rw [dif_neg h1, dif_pos h2]
          congr 1; ext; dsimp; omega
        · funext i; apply Subtype.ext
          dsimp [splitTo, splitInv]
          have h1 : ¬ (n - 1 - i.1 < N) := by omega
          have h2 : ¬ (n - 1 - i.1 < n - N) := by omega
          rw [dif_neg h1, dif_neg h2]
          change (q ⟨n - 1 - (n - 1 - i.1), _⟩).1⁻¹⁻¹ = (q i).1
          have hidx : (⟨n - 1 - (n - 1 - i.1), by omega⟩ : Fin N) = i := by ext; dsimp; omega
          rw [hidx, inv_inv] }
  rw [← Equiv.sum_comp eSplit.symm]
  have hterm : ∀ pmq : (Fin N → μ.support) × (Fin (n - 2 * N) → μ.support) × (Fin N → μ.support),
      (∏ i : Fin n, μ.prob (eSplit.symm pmq i).1) * fL (fun i => (eSplit.symm pmq i).1) =
        ((∏ i : Fin N, μ.prob (pmq.1 i).1) * fφ (fun i => (pmq.1 i).1)) *
        (∏ j : Fin (n - 2 * N), μ.prob (pmq.2.1 j).1) *
        ((∏ k : Fin N, μ.prob (pmq.2.2 k).1) * fψ (fun k => (pmq.2.2 k).1)) := by
    rintro ⟨p, m, q⟩
    have hfL : fL (fun i => (splitInv (p, m, q) i).1) =
        fφ (fun i => (p i).1) * fψ (fun k => (q k).1) := by
      dsimp [fL, fφ, fψ]
      have hp_eq : prefixProd N hNn (fun i => (splitInv (p, m, q) i).1) =
          prefixProd N le_rfl (fun i => (p i).1) := by
        have haux : ∀ (k : ℕ) (hk : k ≤ N),
            prefixProd k (Nat.le_trans hk hNn) (fun i => (splitInv (p, m, q) i).1) =
              prefixProd k hk (fun i => (p i).1) := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ih =>
            intro hk
            simp only [prefixProd]
            rw [ih (Nat.le_of_succ_le hk)]
            dsimp [splitInv]
            have hlt : k < N := hk
            rw [dif_pos hlt]
        exact haux N le_rfl
      have hq_eq : revPrefixProd N hNn (fun i => (splitInv (p, m, q) i).1) =
          prefixProd N le_rfl (fun i => (q i).1) := by
        have haux : ∀ (k : ℕ) (hk : k ≤ N),
            revPrefixProd k (Nat.le_trans hk hNn) (fun i => (splitInv (p, m, q) i).1) =
              prefixProd k hk (fun i => (q i).1) := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ih =>
            intro hk
            simp only [revPrefixProd, prefixProd]
            rw [ih (Nat.le_of_succ_le hk)]
            dsimp [splitInv]
            have h1 : ¬ (n - 1 - k < N) := by omega
            have h2 : ¬ (n - 1 - k < n - N) := by omega
            rw [dif_neg h1, dif_neg h2]
            change _ * (q ⟨n - 1 - (n - 1 - k), _⟩).1⁻¹⁻¹ = _
            have hidx : (⟨n - 1 - (n - 1 - k), by omega⟩ : Fin N) = ⟨k, hk⟩ := by ext; dsimp; omega
            rw [hidx, inv_inv]
        exact haux N le_rfl
      rw [hp_eq, hq_eq]
    have hprod : (∏ i : Fin n, μ.prob (splitInv (p, m, q) i).1) =
        (∏ i : Fin N, μ.prob (p i).1) *
        (∏ j : Fin (n - 2 * N), μ.prob (m j).1) *
        (∏ k : Fin N, μ.prob (q k).1) := by
      let idxEquiv : Fin N ⊕ Fin (n - 2 * N) ⊕ Fin N ≃ Fin n :=
        { toFun := fun x =>
            match x with
            | Sum.inl i => ⟨i.1, by omega⟩
            | Sum.inr (Sum.inl j) => ⟨N + j.1, by omega⟩
            | Sum.inr (Sum.inr k) => ⟨n - 1 - k.1, by omega⟩
          invFun := fun i =>
            if h1 : i.1 < N then Sum.inl ⟨i.1, h1⟩
            else if h2 : i.1 < n - N then Sum.inr (Sum.inl ⟨i.1 - N, by omega⟩)
            else Sum.inr (Sum.inr ⟨n - 1 - i.1, by omega⟩)
          left_inv := fun x => by
            rcases x with i | (j | k)
            · dsimp; rw [dif_pos i.2]
            · dsimp
              have h1 : ¬ (N + j.1 < N) := by omega
              have h2 : N + j.1 < n - N := by omega
              rw [dif_neg h1, dif_pos h2]
              congr 2; ext; dsimp; omega
            · dsimp
              have h1 : ¬ (n - 1 - k.1 < N) := by omega
              have h2 : ¬ (n - 1 - k.1 < n - N) := by omega
              rw [dif_neg h1, dif_neg h2]
              congr 2; ext; dsimp; omega
          right_inv := fun i => by
            dsimp
            split_ifs with h1 h2
            · rfl
            · ext; dsimp; omega
            · ext; dsimp; omega }
      rw [← Equiv.prod_comp idxEquiv (fun i => μ.prob (splitInv (p, m, q) i).1)]
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type, ← mul_assoc]
      congr 1
      · congr 1
        · refine Finset.prod_congr rfl fun i _ => ?_
          dsimp [idxEquiv, splitInv]
          rw [dif_pos i.2]
        · refine Finset.prod_congr rfl fun j _ => ?_
          dsimp [idxEquiv, splitInv]
          have h1 : ¬ (N + j.1 < N) := by omega
          have h2 : N + j.1 < n - N := by omega
          rw [dif_neg h1, dif_pos h2]
          have hidx : (⟨N + j.1 - N, by omega⟩ : Fin (n - 2 * N)) = j := by ext; dsimp; omega
          rw [hidx]
      · refine Finset.prod_congr rfl fun k _ => ?_
        dsimp [idxEquiv, splitInv]
        have h1 : ¬ (n - 1 - k.1 < N) := by omega
        have h2 : ¬ (n - 1 - k.1 < n - N) := by omega
        rw [dif_neg h1, dif_neg h2]
        change μ.prob (q ⟨n - 1 - (n - 1 - k.1), _⟩).1⁻¹ = μ.prob (q k).1
        have hidx : (⟨n - 1 - (n - 1 - k.1), by omega⟩ : Fin N) = k := by ext; dsimp; omega
        rw [hidx, μ.symm]
    change (∏ i : Fin n, μ.prob (splitInv (p, m, q) i).1) *
      fL (fun i => (splitInv (p, m, q) i).1) = _
    rw [hprod, hfL]
    ring
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext p
    rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  have hmid : (∑ m : Fin (n - 2 * N) → μ.support, ∏ j : Fin (n - 2 * N), μ.prob (m j).1) = 1 :=
    sum_prod_support_eq_one μ (n - 2 * N)
  have hsimp : ∀ p : Fin N → μ.support,
      ∑ x : Fin (n - 2 * N) → μ.support,
        (∏ i : Fin N, μ.prob (p i).1) * fφ (fun i => (p i).1) *
          (∏ j : Fin (n - 2 * N), μ.prob (x j).1) *
          ∑ q : Fin N → μ.support, (∏ k : Fin N, μ.prob (q k).1) * fψ (fun k => (q k).1) =
      ((∏ i : Fin N, μ.prob (p i).1) * fφ (fun i => (p i).1)) *
        (∑ q : Fin N → μ.support, (∏ k : Fin N, μ.prob (q k).1) * fψ (fun k => (q k).1)) := by
    intro p
    calc ∑ x : Fin (n - 2 * N) → μ.support,
          (∏ i : Fin N, μ.prob (p i).1) * fφ (fun i => (p i).1) *
            (∏ j : Fin (n - 2 * N), μ.prob (x j).1) *
            ∑ q : Fin N → μ.support, (∏ k : Fin N, μ.prob (q k).1) * fψ (fun k => (q k).1)
        = ∑ x : Fin (n - 2 * N) → μ.support,
            ((∏ j : Fin (n - 2 * N), μ.prob (x j).1) *
              (((∏ i : Fin N, μ.prob (p i).1) * fφ (fun i => (p i).1)) *
               (∑ q : Fin N → μ.support, (∏ k : Fin N, μ.prob (q k).1) * fψ (fun k => (q k).1)))) := by
          refine Finset.sum_congr rfl fun x _ => by ring
      _ = (∑ x : Fin (n - 2 * N) → μ.support, ∏ j : Fin (n - 2 * N), μ.prob (x j).1) *
            (((∏ i : Fin N, μ.prob (p i).1) * fφ (fun i => (p i).1)) *
             (∑ q : Fin N → μ.support, (∏ k : Fin N, μ.prob (q k).1) * fψ (fun k => (q k).1))) := by
          rw [← Finset.sum_mul]
      _ = _ := by rw [hmid, one_mul]
  simp_rw [hsimp, ← Finset.sum_mul]

private theorem sum_prefixProd_eq_markovAvg_iter
    {X H : Type} [MetricSpace X] [Group H]
    (ρ : H →* (X ≃ᵢ X)) (μ : SymmetricFinSuppGenProb H) :
    ∀ (n : ℕ) (F : X → ℝ) (x : X),
      (∑ a : Fin n → μ.support,
        (∏ i : Fin n, μ.prob (a i).1) * F (ρ (prefixProd n le_rfl (fun i => (a i).1)) x)) =
      (markovAvg ρ μ)^[n] F x := by
  intro n
  induction n with
  | zero =>
    intro F x
    have hp : ∀ a : Fin 0 → μ.support, prefixProd 0 le_rfl (fun i => (a i).1) = 1 := fun _ => rfl
    simp [hp]
  | succ n ih =>
    intro F x
    let e : μ.support × (Fin n → μ.support) ≃ (Fin (n + 1) → μ.support) :=
      Fin.consEquiv (fun _ => μ.support)
    rw [← Equiv.sum_comp e]
    rw [Fintype.sum_prod_type_right]
    have hterm : ∀ (a' : Fin n → μ.support) (g : μ.support),
        (∏ i : Fin (n + 1), μ.prob (e (g, a') i).1) *
          F (ρ (prefixProd (n + 1) le_rfl (fun i => (e (g, a') i).1)) x) =
        (∏ i : Fin n, μ.prob (a' i).1) *
          (μ.prob g.1 * F (ρ g.1 (ρ (prefixProd n le_rfl (fun i => (a' i).1)) x))) := by
      intro a' g
      have hcons_fn : (fun i : Fin (n + 1) => (e (g, a') i).1) =
          Fin.cons g.1 (fun i : Fin n => (a' i).1) := by
        funext i
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j; rfl
      have hprod : (∏ i : Fin (n + 1), μ.prob (e (g, a') i).1) =
          μ.prob g.1 * ∏ i : Fin n, μ.prob (a' i).1 := by
        rw [Fin.prod_univ_succ]
        rfl
      rw [hprod, hcons_fn, prefixProd_cons, map_mul]
      change (μ.prob g.1 * ∏ i : Fin n, μ.prob (a' i).1) *
          F (ρ g.1 (ρ (prefixProd n le_rfl (fun i => (a' i).1)) x)) = _
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hmarkov : ∀ y : X,
        (∑ g : μ.support, μ.prob g.1 * F (ρ g.1 y)) = markovAvg ρ μ F y := by
      intro y
      unfold markovAvg
      exact Finset.sum_attach μ.support (fun h => μ.prob h * F (ρ h y))
    simp_rw [hmarkov]
    rw [ih (markovAvg ρ μ F) x]
    rw [Function.iterate_succ_apply]

/-- Markov-operator expectation identity (`paper.tex:672`): `E[F(Z_n o)] = (P_μ^[n] F)(o)`. -/
theorem walk_step_law_eq_left
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    (rwData : STA26RandomWalkData ρ o μ)
    (n : ℕ) (F : X → ℝ) :
    letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
    (∫ ω, F (ρ (rightWalk rwData n ω) o) ∂rwData.P) = (markovAvg ρ μ)^[n] F o := by
  letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
  let fF : (Fin n → H) → ℝ := fun a => F (ρ (prefixProd n le_rfl a) o)
  have h : (∫ ω, F (ρ (rightWalk rwData n ω) o) ∂rwData.P) =
      (∫ ω, fF (fun i : Fin n => rwData.step i.1 ω) ∂rwData.P) := by
    congr 1; ext ω
    dsimp [fF]
    rw [rightWalk_eq_prefixProd rwData le_rfl ω]
  rw [h, walk_integral_finPrefix rwData n fF]
  exact sum_prefixProd_eq_markovAvg_iter ρ μ n F o

/-- Pushforward integral identity: for every continuous `φ : VisualCompactification X → ℝ` and
every `η_inf` witnessing `rwData.walk_tendsto_ae`, `∫ φ(η_inf ω) dP = ∫ φ(w) dν`. -/
theorem walk_integral_eta_inf
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    (rwData : STA26RandomWalkData ρ o μ)
    (η_inf : rwData.Ω → VisualBoundary X)
    (hmeas : @Measurable rwData.Ω (VisualBoundary X) rwData.instMeasΩ
      (@borel _ (visualBoundaryTopology o)) η_inf)
    (hlaw : ∀ B : Set (VisualBoundary X),
      @MeasurableSet _ (@borel _ (visualBoundaryTopology o)) B →
      rwData.P (η_inf ⁻¹' B) = rwData.nu B)
    (φ : VisualCompactification X → ℝ)
    (hφ : @Continuous _ _ (visualCompactTopology o) _ φ) :
    letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
    (∫ ω, φ (Sum.inr (η_inf ω)) ∂rwData.P) =
      letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
      letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
      ∫ w, φ (Sum.inr w) ∂rwData.nu := by
  letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
  letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : BorelSpace (VisualBoundary X) := ⟨rfl⟩
  have hmap : Measure.map η_inf rwData.P = rwData.nu := by
    ext B hB
    rw [Measure.map_apply hmeas hB, hlaw B hB]
  have hinr : Continuous (Sum.inr : VisualBoundary X → VisualCompactification X) :=
    (isClosedEmbedding_inr_visual o).continuous
  have hcont : Continuous (fun w : VisualBoundary X => φ (Sum.inr w)) := hφ.comp hinr
  rw [← hmap, integral_map hmeas.aemeasurable hcont.aestronglyMeasurable]

private theorem isClosed_idealBoundary_local
    {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) {V : Set X} (ho : o ∈ V) (hV_closed : IsClosed V) (hV_conv : IsGeodConvex V) :
    @IsClosed (VisualBoundary X) (visualBoundaryTopology o) (idealBoundary V) := by
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  have hEq : idealBoundary V = ⋂ t : { t : ℝ // 0 ≤ t }, (fun ξ => rayFrom o ξ t.1) ⁻¹' V := by
    ext ξ
    simp only [Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro hξ ⟨t, ht⟩
      exact rayFrom_mem_of_mem_idealBoundary hV_closed hV_conv ho hξ ht
    · intro hmem
      exact ⟨rayFromRay o ξ, fun t ht => by
        rw [← rayFrom_eq_rayFromRay o ξ]
        exact hmem ⟨t, ht⟩, rayFromRay_mk o ξ⟩
  rw [hEq]
  exact isClosed_iInter fun ⟨t, ht⟩ => hV_closed.preimage (continuous_rayFrom_eval o ht)

private theorem mem_idealBoundary_of_tendsto_inl
    {X : Type*} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X]
    (o : X) {V : Set X} (ho : o ∈ V) (hV_closed : IsClosed V) (hV_conv : IsGeodConvex V)
    {x : ℕ → X} (hx : ∀ n, x n ∈ V) {η : VisualBoundary X}
    (htend : Tendsto (fun n => (Sum.inl (x n) : VisualCompactification X)) atTop
      (@nhds (VisualCompactification X) (visualCompactTopology o) (Sum.inr η))) :
    η ∈ idealBoundary V := by
  letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
  refine ⟨rayFromRay o η, fun t ht => ?_, rayFromRay_mk o η⟩
  rw [← rayFrom_eq_rayFromRay o η]
  obtain ⟨k, hk⟩ := exists_nat_ge t
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hproj_cont : Continuous (fun z : VisualCompactification X => radialPoint o z (k : ℝ)) := by
    have h1 : Continuous (fun z : VisualCompactification X => fun m : ℕ => radialPoint o z (m : ℝ)) :=
      continuous_induced_dom
    exact (continuous_apply k).comp h1
  have hseg_tend : Tendsto (fun n => segPoint o (x n) (k : ℝ)) atTop (𝓝 (rayFrom o η (k : ℝ))) :=
    hproj_cont.continuousAt.tendsto.comp htend
  have hseg_mem : ∀ n, segPoint o (x n) (k : ℝ) ∈ V := by
    intro n
    have hpt := isPointAt_segPoint o (x n) (k : ℝ)
    by_cases hd : dist o (x n) = 0
    · simp [segPoint, hd, ho]
    · refine hV_conv o ho (x n) (hx n) _ ?_ _ hpt
      simp only [if_neg hd, Set.mem_Icc]
      exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hray_k : rayFrom o η (k : ℝ) ∈ V :=
    hV_closed.mem_of_tendsto hseg_tend (Eventually.of_forall hseg_mem)
  rw [← segPoint_rayFrom o η ht hk]
  have hpt := isPointAt_segPoint o (rayFrom o η (k : ℝ)) t
  by_cases hd : dist o (rayFrom o η (k : ℝ)) = 0
  · simp [segPoint, hd, ho]
  · refine hV_conv o ho _ hray_k _ ?_ _ hpt
    simp only [if_neg hd, Set.mem_Icc]
    exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- Carrier support inclusion: if `o ∈ V` for closed geodesically convex `H`-invariant `V ⊆ X`,
then `topSupport o rwData.nu ⊆ idealBoundary V`. -/
theorem walk_topSupport_subset_idealBoundary
    {X H : Type} [MetricSpace X] [CompleteCAT0Space X] [ProperSpace X] [Group H]
    {ρ : H →* (X ≃ᵢ X)} {o : X} {μ : SymmetricFinSuppGenProb H}
    (rwData : STA26RandomWalkData ρ o μ)
    (V : Set X) (ho : o ∈ V) (hV_closed : IsClosed V) (hV_conv : IsGeodConvex V)
    (hV_inv : ∀ h : H, ∀ v ∈ V, ρ h v ∈ V) :
    topSupport o rwData.nu ⊆ idealBoundary V := by
  letI : MeasurableSpace rwData.Ω := rwData.instMeasΩ
  letI : TopologicalSpace (VisualCompactification X) := visualCompactTopology o
  letI : TopologicalSpace (VisualBoundary X) := visualBoundaryTopology o
  letI : MeasurableSpace (VisualBoundary X) := borel (VisualBoundary X)
  haveI : BorelSpace (VisualBoundary X) := ⟨rfl⟩
  obtain ⟨η_inf, hmeas, hae_tend, _, hlaw⟩ := rwData.walk_tendsto_ae
  have hclosed : IsClosed (idealBoundary V) :=
    isClosed_idealBoundary_local o ho hV_closed hV_conv
  have hopen : IsOpen (idealBoundary V)ᶜ := hclosed.isOpen_compl
  have hmeas_compl : MeasurableSet (idealBoundary V)ᶜ := hopen.measurableSet
  have hwalk_mem : ∀ n ω, ρ (rightWalk rwData n ω) o ∈ V :=
    fun n ω => hV_inv (rightWalk rwData n ω) o ho
  have hae_mem : ∀ᵐ ω ∂rwData.P, η_inf ω ∈ idealBoundary V := by
    filter_upwards [hae_tend] with ω hω
    exact mem_idealBoundary_of_tendsto_inl o ho hV_closed hV_conv (fun n => hwalk_mem n ω) hω
  have hP_zero : rwData.P (η_inf ⁻¹' (idealBoundary V)ᶜ) = 0 := by
    rw [ae_iff] at hae_mem
    exact hae_mem
  have hnu_zero : rwData.nu (idealBoundary V)ᶜ = 0 := by
    rw [← hlaw (idealBoundary V)ᶜ hmeas_compl, hP_zero]
  intro w hw
  by_contra hw_not
  have hpos : 0 < rwData.nu (idealBoundary V)ᶜ := hw (idealBoundary V)ᶜ hopen hw_not
  rw [hnu_zero] at hpos
  exact lt_irrefl 0 hpos

end CatZeroRigidity
