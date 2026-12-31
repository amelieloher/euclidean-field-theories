module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Perturbation bound for the weighted links

The telescoping identity and the product estimate in Proposition 12.3
(paper lines 4080–4090), with links indexed from the terminal level.
-/

open Finset
open scoped ENNReal

namespace Phi44.Proofs.Transfers

private theorem product_eq_one_add_sum (δ : ℕ → ℝ) (n : ℕ) :
    (∏ i ∈ range n, (1 + δ i)) =
      1 + ∑ i ∈ range n, δ i * ∏ j ∈ range i, (1 + δ j) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [prod_range_succ, sum_range_succ, mul_add, mul_one, mul_comm _ (δ n)]
      rw [← add_assoc, ih]

section Indexed

variable {E : ℕ → Type*} [∀ n, AddCommGroup (E n)]

/-- Compose successive additive operators between spaces indexed by the level. -/
@[expose] public def evolve (U : ∀ n, E n →+ E (n + 1)) (i j : ℕ) (h : i ≤ j) :
    E i →+ E j :=
  Nat.leRecOn h (@fun n U₀ => (U n).comp U₀) (AddMonoidHom.id (E i))

public theorem evolve_refl (U : ∀ n, E n →+ E (n + 1)) (i : ℕ) :
    evolve U i i le_rfl = AddMonoidHom.id (E i) := by
  rw [evolve, Nat.leRecOn_self]

public theorem evolve_succ (U : ∀ n, E n →+ E (n + 1)) (i j : ℕ) (h : i ≤ j) :
    evolve U i (j + 1) (by omega) = (U j).comp (evolve U i j h) := by
  simp only [evolve, Nat.leRecOn_succ h]

/-- Expand at the last changed link in the order of application. Each term
has an unweighted suffix and a weighted prefix. -/
public theorem evolve_expansion (U W : ∀ n, E n →+ E (n + 1)) (v : E 0) (n : ℕ) :
    evolve W 0 n (Nat.zero_le _) v =
      evolve U 0 n (Nat.zero_le _) v +
        ∑ i : Fin n, evolve U (i + 1) n (by omega)
          ((W i - U i) (evolve W 0 i (Nat.zero_le _) v)) := by
  induction n with
  | zero =>
    simp only [evolve_refl, AddMonoidHom.id_apply, Finset.univ_eq_empty, sum_empty, add_zero]
  | succ n ih =>
    rw [evolve_succ W 0 n (Nat.zero_le _), evolve_succ U 0 n (Nat.zero_le _),
      AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, Fin.sum_univ_castSucc]
    have hs :
        (∑ i : Fin n, evolve U (i.castSucc + 1) (n + 1) (by omega)
          ((W i.castSucc - U i.castSucc) (evolve W 0 i.castSucc (Nat.zero_le _) v))) =
          U n (∑ i : Fin n, evolve U (i + 1) n (by omega)
            ((W i - U i) (evolve W 0 i (Nat.zero_le _) v))) := by
      rw [map_sum]
      exact sum_congr rfl fun i _ => by
        simp only [Fin.val_castSucc, evolve_succ U (i + 1) n (by omega), AddMonoidHom.comp_apply]
    rw [hs]
    simp only [Fin.val_last, evolve_refl, AddMonoidHom.id_apply]
    rw [← add_assoc, ← map_add, ← ih, AddMonoidHom.sub_apply]
    abel

private theorem prod_bound (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i) (n : ℕ) :
    (∏ i ∈ range n, (1 + δ i)) ≤ Real.exp (∑ i ∈ range n, δ i) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => by linarith only [hδ i])
    (fun i _ => by simpa only [add_comm] using Real.add_one_le_exp (δ i))

private theorem sum_bound {Z : ℕ → Type*} (ρ : ∀ n, E n → Z n → ℝ≥0∞)
    (hZero : ∀ n z, ρ n 0 z = 0)
    (hAdd : ∀ n x y z, ρ n (x + y) z ≤ ρ n x z + ρ n y z)
    {α : Type*} (s : Finset α) (n : ℕ) (f : α → E n) (z : Z n) :
    ρ n (∑ i ∈ s, f i) z ≤ ∑ i ∈ s, ρ n (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, hZero, le_refl]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (hAdd n _ _ z).trans (add_le_add_right ih _)

/-- The weighted evolution estimate from (e.unweighted), the one-link error
bound, and the Markov property. The radius at each level is a pointwise norm
and the averaging operators act on its square. -/
public theorem weighted_evolution {Z : ℕ → Type*}
    (ρ : ∀ n, E n → Z n → ℝ≥0∞)
    (hZero : ∀ n z, ρ n 0 z = 0)
    (hAdd : ∀ n x y z, ρ n (x + y) z ≤ ρ n x z + ρ n y z)
    (S : ∀ p q, p ≤ q → (Z p → ℝ≥0∞) → Z q → ℝ≥0∞)
    (hMono : ∀ p q h, Monotone (S p q h))
    (hConst : ∀ p q h (c : ℝ≥0∞), c ≠ ∞ → ∀ f z,
      S p q h (fun x => c * f x) z = c * S p q h f z)
    (n : ℕ)
    (hCompose : ∀ p q r (hp : p ≤ q) (hq : q ≤ r), r ≤ n → ∀ f z,
      S q r hq (S p q hp f) z = S p r (hp.trans hq) f z)
    (U W : ∀ n, E n →+ E (n + 1)) (v : E 0)
    {A : ℝ} (hA : 0 ≤ A) (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i)
    (hU : ∀ p q (h : p ≤ q), q ≤ n → ∀ f z,
      ρ q (evolve U p q h f) z ≤ ENNReal.ofReal A *
        (S p q h (fun x => ρ p f x ^ 2) z) ^ (1 / 2 : ℝ))
    (hE : ∀ i, i + 1 ≤ n → ∀ f z,
      ρ (i + 1) ((W i - U i) f) z ^ 2 ≤ ENNReal.ofReal (δ i ^ 2) *
        S i (i + 1) (by omega) (fun x => ρ i f x ^ 2) z)
    (z : Z n) :
    ρ n (evolve W 0 n (Nat.zero_le _) v) z ≤
      ENNReal.ofReal (A * Real.exp (∑ i ∈ range n, A * δ i)) *
        (S 0 n (Nat.zero_le _) (fun x => ρ 0 v x ^ 2) z) ^ (1 / 2 : ℝ) := by
  let P (k : ℕ) := A * ∏ j ∈ range k, (1 + A * δ j)
  have hP (k : ℕ) : 0 ≤ P k :=
    mul_nonneg hA (prod_nonneg fun j _ => add_nonneg zero_le_one (mul_nonneg hA (hδ j)))
  have hR (t : ℝ≥0∞) : (t ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = t := by
    rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
    norm_num
  have hS (c : ℝ) (hc : 0 ≤ c) :
      (ENNReal.ofReal (c ^ 2)) ^ (1 / 2 : ℝ) = ENNReal.ofReal c := by
    rw [ENNReal.ofReal_pow hc, ← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
    norm_num
  let M (k : ℕ) (z : Z k) := S 0 k (Nat.zero_le _) (fun x => ρ 0 v x ^ 2) z
  have hprefix (k : ℕ) (hk : k ≤ n) (z : Z k) :
      ρ k (evolve W 0 k (Nat.zero_le _) v) z ≤ ENNReal.ofReal (P k) * (M k z) ^ (1 / 2 : ℝ) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      let T (i : Fin k) := evolve U (i + 1) k (by omega)
        ((W i - U i) (evolve W 0 i (Nat.zero_le _) v))
      have hterm (i : Fin k) :
          ρ k (T i) z ≤ ENNReal.ofReal (A * δ i * P i) * (M k z) ^ (1 / 2 : ℝ) := by
        let f := evolve W 0 i (Nat.zero_le _) v
        let D := (W i - U i) f
        have hδP : 0 ≤ δ i * P i := mul_nonneg (hδ i) (hP i)
        have hsq (x : Z i) : ρ i f x ^ 2 ≤ ENNReal.ofReal (P i ^ 2) * M i x := by
          have hh := pow_le_pow_left' (ih i i.isLt (i.isLt.le.trans hk) x) 2
          rwa [mul_pow, hR, ← ENNReal.ofReal_pow (hP i)] at hh
        have hD (x : Z (i + 1)) :
            ρ (i + 1) D x ^ 2 ≤ ENNReal.ofReal ((δ i * P i) ^ 2) * M (i + 1) x := by
          refine (hE i (i.isLt.trans_le hk) f x).trans ((mul_le_mul_right (hMono i (i + 1) (by omega) hsq x) _).trans_eq ?_)
          rw [hConst _ _ _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
            ← mul_pow]
          congr 1
          exact hCompose 0 i (i + 1) (Nat.zero_le _) (by omega) (i.isLt.trans_le hk) _ x
        have hM : S (i + 1) k (by omega) (fun x => ρ (i + 1) D x ^ 2) z ≤
            ENNReal.ofReal ((δ i * P i) ^ 2) * M k z := by
          refine (hMono _ _ _ hD z).trans_eq ?_
          rw [hConst _ _ _ _ ENNReal.ofReal_ne_top]
          congr 1
          exact hCompose 0 (i + 1) k (Nat.zero_le _) (by omega) hk _ z
        refine (hU (i + 1) k (by omega) hk D z).trans ((mul_le_mul_right
          (ENNReal.rpow_le_rpow hM (by norm_num : (0 : ℝ) ≤ 1 / 2)) _).trans_eq ?_)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), hS _ hδP,
          ← mul_assoc, ← ENNReal.ofReal_mul hA, mul_assoc A]
      rw [evolve_expansion U W v k]
      refine (hAdd k _ _ z).trans ((add_le_add (hU 0 k (Nat.zero_le _) hk v z)
        ((sum_bound ρ hZero hAdd univ k T z).trans (sum_le_sum fun i _ => hterm i))).trans_eq ?_)
      rw [← sum_mul, ← add_mul]
      rw [show (∑ i : Fin k, ENNReal.ofReal (A * δ i * P i)) =
          ∑ i ∈ range k, ENNReal.ofReal (A * δ i * P i) from
          Fin.sum_univ_eq_sum_range (fun i => ENNReal.ofReal (A * δ i * P i)) k]
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun i _ => mul_nonneg (mul_nonneg hA (hδ i)) (hP i)), ← ENNReal.ofReal_add hA
        (sum_nonneg fun i _ => mul_nonneg (mul_nonneg hA (hδ i)) (hP i))]
      congr 2
      change A + ∑ j ∈ range k, A * δ j * P j = A * ∏ j ∈ range k, (1 + A * δ j)
      rw [product_eq_one_add_sum (fun j => A * δ j) k, mul_add, mul_one, mul_sum]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      dsimp only [P]
      ring
  refine (hprefix n le_rfl z).trans (mul_le_mul_left ?_ _)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (prod_bound (fun i => A * δ i) (fun i => mul_nonneg hA (hδ i)) n) hA)

end Indexed

end Phi44.Proofs.Transfers
