module

public import YMFlow.M3.Proofs.VacuumGraphs.PairRec
public import YMFlow.Lib.Gaussian.Gaussian05

/-!
# Wick's rule

For a centred Gaussian with positive semidefinite covariance `S`,
`∫ ∏ s, z (y s) d N(0, S) = pairSum S y`: Gaussian integration by parts (`Lib.Gaussian.integral_evA_X_mul`) on
the first factor, the Leibniz rule for the product of the others, and the recursion `pairSum_succ`.
-/

@[expose] public section

namespace YMFlow.M3.Proofs.VacuumGraphs

open MeasureTheory ProbabilityTheory MvPolynomial Finset YMFlow.Lib.Gaussian

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The monomial `∏ t, X (y t)`. -/
noncomputable def monoP {m : ℕ} (y : Fin m → σ) : MvPolynomial σ ℝ := ∏ t, X (y t)

omit [Fintype σ] [DecidableEq σ] in
theorem monoP_succ {m : ℕ} (y : Fin (m + 1) → σ) : monoP y = X (y 0) * monoP (y ∘ Fin.succ) := by
  simp [monoP, Fin.prod_univ_succ]

omit [Fintype σ] in
theorem pderiv_monoP (b : σ) {m : ℕ} (y : Fin (m + 1) → σ) :
    pderiv b (monoP y) = ∑ j, if y j = b then monoP (y ∘ j.succAbove) else 0 := by
  induction m with
  | zero =>
    rw [Fin.sum_univ_one]
    simp only [monoP, Fin.prod_univ_zero]
    rw [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, pderiv_X, Pi.single_apply]
  | succ m ih =>
    have h2 : ∀ j : Fin (m + 1),
        monoP (y ∘ (Fin.succ j).succAbove) = X (y 0) * monoP (y ∘ Fin.succ ∘ j.succAbove) := by
      intro j; simp [monoP, Fin.prod_univ_succ]
    rw [monoP_succ, Derivation.leibniz, ih, pderiv_X]
    conv_rhs => rw [Fin.sum_univ_succ]
    rw [add_comm]
    congr 1
    · rw [Fin.succAbove_zero, Pi.single_apply, smul_eq_mul]
      split_ifs <;> simp
    · rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h2, mul_ite, mul_zero]
      rfl

omit [Fintype σ] [DecidableEq σ] in
theorem evA_monoP {m : ℕ} (y : Fin m → σ) (z : EuclideanSpace ℝ σ) : evA 0 (monoP y) z = ∏ t, z (y t) := by
  simp [evA, monoP]

theorem integral_evA_sum (S : Matrix σ σ ℝ) {κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℝ) :
    ∫ z, evA 0 (∑ j ∈ s, f j) z ∂(multivariateGaussian 0 S) =
      ∑ j ∈ s, ∫ z, evA 0 (f j) z ∂(multivariateGaussian 0 S) := by
  have h : evA 0 (∑ j ∈ s, f j) = fun z => ∑ j ∈ s, evA 0 (f j) z := by
    funext z; simp [evA, map_sum]
  rw [h, integral_finsetSum _ (fun j _ => integrable_evA S 0 (f j))]

theorem integral_evA_ite (S : Matrix σ σ ℝ) (c : Prop) [Decidable c] (p : MvPolynomial σ ℝ) :
    ∫ z, evA 0 (if c then p else 0) z ∂(multivariateGaussian 0 S) =
      if c then ∫ z, evA 0 p z ∂(multivariateGaussian 0 S) else 0 := by
  split_ifs
  · rfl
  · simp [evA]

theorem wick_poly (S : Matrix σ σ ℝ) (hS : S.PosSemidef) (m : ℕ) (y : Fin m → σ) :
    ∫ z, evA 0 (monoP y) z ∂(multivariateGaussian 0 S) = pairSum (fun a b => S a b) y := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  match m, ih, y with
  | 0, _, y =>
    simp [monoP, evA, pairSum, linesProd, IsPair]
  | 1, _, y =>
    rw [pairSum_odd (by decide), monoP_succ, integral_evA_X_mul S hS]
    simp [monoP, evA]
  | m + 2, ih, y =>
    rw [monoP_succ, integral_evA_X_mul S hS, pairSum_succ]
    simp only [Pi.zero_apply, zero_mul, zero_add, pderiv_monoP, integral_evA_sum, integral_evA_ite,
      Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), ih m (by omega)]
    rfl

/-- Wick's rule: `E[∏ s, Z_{y s}] = pairSum S y` for `Z ~ N(0, S)`. -/
theorem wick (S : Matrix σ σ ℝ) (hS : S.PosSemidef) {m : ℕ} (y : Fin m → σ) :
    ∫ z, ∏ t, z (y t) ∂(multivariateGaussian 0 S) = pairSum (fun a b => S a b) y := by
  rw [← wick_poly S hS m y]
  simp only [evA_monoP]

end YMFlow.M3.Proofs.VacuumGraphs
