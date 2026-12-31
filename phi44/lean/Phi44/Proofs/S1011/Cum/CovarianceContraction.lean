module

public import Phi44.Defs.S7b.ConditionalLaw
import Mathlib.Algebra.BigOperators.Ring.Finset
import Phi44.Proofs.S1011.Cum.Tensor

/-!
# Bounding a four-index contraction with one summable factor

The localized covariance factor in Lemma 11.7, paper line 3732.
-/

public section

open scoped BigOperators Matrix

namespace Phi44.Proofs.Cum

theorem norm4_row_abs_le {N : ℕ} [NeZero N] {r : ℝ} (hr : 0 ≤ r)
    (F : (Fin 4 → TorusSite N) → ℝ) (x : TorusSite N) :
    (∑ u : Fin 3 → TorusSite N, |F (Fin.cons x u)|) ≤ norm4 r F := by
  let e : (Fin 3 → TorusSite N) ≃ TorusSite N × TorusSite N × TorusSite N :=
    { toFun := fun u => (u 0, u 1, u 2)
      invFun := fun u => ![u.1, u.2.1, u.2.2]
      left_inv := fun u => by funext j; fin_cases j <;> rfl
      right_inv := fun u => by rcases u with ⟨a, b, c⟩; rfl }
  calc
    _ = ∑ u : TorusSite N × TorusSite N × TorusSite N, |F ![x, u.1, u.2.1, u.2.2]| :=
      Fintype.sum_equiv e _ _ fun u => congrArg (fun v => |F v|) (by funext j; fin_cases j <;> rfl)
    _ = ∑ a, ∑ b, ∑ c, |F ![x, a, b, c]| := by simp only [Fintype.sum_prod_type]
    _ ≤ _ := by
      unfold norm4
      refine le_ciSup_of_le (Set.finite_range _).bddAbove x ?_
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
      apply le_mul_of_one_le_left (abs_nonneg _)
      refine Real.one_le_exp ?_
      exact div_nonneg (mul_nonneg hr (by
        exact add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))) (by norm_num)

theorem contract_one_summable_factor {N P : ℕ} [NeZero N] [NeZero P]
    {r : ℝ} (hr : 0 ≤ r) (A : Fin 4 → Matrix (TorusSite N) (TorusSite P) ℝ)
    (F : (Fin 4 → TorusSite N) → ℝ) (y : Fin 4 → TorusSite P)
    {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ j : Fin 3, ∀ x, |A j.succ x (y j.succ)| ≤ B) :
    |contract A F y| ≤ (∑ x, |A 0 x (y 0)|) * B ^ 3 * norm4 r F := by
  unfold contract
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let f (z : Fin 4 → TorusSite N) := |F z * ∏ j, A j (z j) (y j)|
  change (∑ z, f z) ≤ _
  calc
    _ = ∑ p : TorusSite N × (Fin 3 → TorusSite N), f (Fin.cons p.1 p.2) :=
      Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin 4 => TorusSite N)).symm _ _ fun p => by simp
    _ = ∑ x, ∑ u : Fin 3 → TorusSite N, f (Fin.cons x u) := Fintype.sum_prod_type _
    _ ≤ ∑ x, |A 0 x (y 0)| * B ^ 3 * norm4 r F := by
      refine Finset.sum_le_sum fun x _ => ?_
      calc
        _ ≤ ∑ u : Fin 3 → TorusSite N, (|A 0 x (y 0)| * B ^ 3) * |F (Fin.cons x u)| := by
          refine Finset.sum_le_sum fun u _ => ?_
          unfold f
          rw [abs_mul, Finset.abs_prod, Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          have hp : (∏ j : Fin 3, |A j.succ (u j) (y j.succ)|) ≤ ∏ _ : Fin 3, B :=
            Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hA j (u j))
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
          calc
            _ ≤ |F (Fin.cons x u)| * (|A 0 x (y 0)| * B ^ 3) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (abs_nonneg _)) (abs_nonneg _)
            _ = _ := mul_comm _ _
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (norm4_row_abs_le hr F x) (by positivity)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]

/-- For a symmetric input tensor the summable factor can occupy any slot. -/
theorem contract_summable_factor_at {N P : ℕ} [NeZero N] [NeZero P]
    {r : ℝ} (hr : 0 ≤ r) (A : Fin 4 → Matrix (TorusSite N) (TorusSite P) ℝ)
    (F : (Fin 4 → TorusSite N) → ℝ)
    (hF : ∀ (σ : Equiv.Perm (Fin 4)) x, F (x ∘ σ) = F x)
    (y : Fin 4 → TorusSite P) (j : Fin 4)
    {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ k : Fin 4, k ≠ j → ∀ x, |A k x (y k)| ≤ B) :
    |contract A F y| ≤ (∑ x, |A j x (y j)|) * B ^ 3 * norm4 r F := by
  let σ := Equiv.swap (0 : Fin 4) j
  let e : (Fin 4 → TorusSite N) ≃ (Fin 4 → TorusSite N) :=
    ⟨fun x => x ∘ σ, fun x => x ∘ σ.symm,
      fun x => funext fun i => by simp, fun x => funext fun i => by simp⟩
  have he : contract A F y = contract (fun i => A (σ i)) F (y ∘ σ) := by
    unfold contract
    refine Fintype.sum_equiv e _ _ fun x => ?_
    change F x * (∏ i, A i (x i) (y i)) =
      F (x ∘ σ) * (∏ i, A (σ i) (x (σ i)) (y (σ i)))
    rw [hF]
    congr 1
    exact Fintype.prod_equiv σ.symm _ _ fun i => by rw [σ.apply_symm_apply]
  rw [he]
  have h0 : σ 0 = j := Equiv.swap_apply_left _ _
  have hother (i : Fin 3) : σ i.succ ≠ j := by
    rw [← h0]
    exact fun h => Fin.succ_ne_zero i (σ.injective h)
  simpa only [Function.comp_apply, h0] using
    contract_one_summable_factor hr (fun i => A (σ i)) F (y ∘ σ) hB
      (fun i x => hA (σ i.succ) (hother i) x)

/-- The covariance tensor difference in line 3732 acts on a symmetric input
with norm bounded uniformly by one absolute column sum and three entry bounds. -/
theorem contract_covariance_sub_le {N P : ℕ} [NeZero N] [NeZero P]
    {r : ℝ} (hr : 0 ≤ r) (C D Γ : Matrix (TorusSite N) (TorusSite P) ℝ)
    (hCD : C = D + Γ)
    (F : (Fin 4 → TorusSite N) → ℝ)
    (hF : ∀ (σ : Equiv.Perm (Fin 4)) x, F (x ∘ σ) = F x)
    (y : Fin 4 → TorusSite P) {B S : ℝ} (hB : 0 ≤ B)
    (hC : ∀ x z, |C x z| ≤ B) (hD : ∀ x z, |D x z| ≤ B)
    (hΓ : ∀ z, ∑ x, |Γ x z| ≤ S) :
    |contract (fun _ => C) F y - contract (fun _ => D) F y| ≤
      4 * (S * B ^ 3 * norm4 r F) := by
  let A (i j : Fin 4) := if j = i then Γ else if j < i then C else D
  have hp (x : Fin 4 → TorusSite N) :
      (∏ j, C (x j) (y j)) - (∏ j, D (x j) (y j)) =
        ∑ i, ∏ j, A i j (x j) (y j) := by
    have hc (j : Fin 4) : C (x j) (y j) = D (x j) (y j) + Γ (x j) (y j) :=
      congrFun (congrFun hCD (x j)) (y j)
    rw [prod_four_covariance_sub _ _ _ hc, Fin.sum_univ_four]
    norm_num [A, Fin.prod_univ_four]
  have he : contract (fun _ => C) F y - contract (fun _ => D) F y = ∑ i, contract (A i) F y := by
    unfold contract
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, hp, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hnorm : 0 ≤ norm4 r F := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (norm4_row_abs_le hr F 0)
  calc
    _ ≤ ∑ _ : Fin 4, S * B ^ 3 * norm4 r F := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine (contract_summable_factor_at hr (A i) F hF y i hB
        (fun j hj x => ?_)).trans ?_
      · by_cases h : j < i
        · simpa only [A, ite_eq_right hj, ite_eq_left h] using hC x (y j)
        · simpa only [A, ite_eq_right hj, ite_eq_right h] using hD x (y j)
      · simp only [A, ite_eq_left rfl]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hΓ (y i)) (by positivity)) hnorm
    _ = _ := by simp

end Phi44.Proofs.Cum
