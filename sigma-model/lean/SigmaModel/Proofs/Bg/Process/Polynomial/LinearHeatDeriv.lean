module

public import SigmaModel.Statements.Bg.Process.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# LinearHeatDeriv

Coordinate differentiation and the degree bound for the free generator at L224–L226.
The evaluation derivative follows the calculation in SigmaModel/Proofs/Bg/Gauss2/Wick/Step.lean.
-/

public section

open Finset MvPolynomial

namespace SigmaModel.Bg

noncomputable section

namespace PolynomialHeat

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem hasFDerivAt_eval (p : MvPolynomial κ ℝ) (x : κ → ℝ) :
    HasFDerivAt (fun y : κ → ℝ => p.eval y)
      (∑ j, (pderiv j p).eval x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) j) x := by
  let derivative (q : MvPolynomial κ ℝ) : (κ → ℝ) →L[ℝ] ℝ :=
    ∑ j, (pderiv j q).eval x • ContinuousLinearMap.proj j
  change HasFDerivAt _ (derivative p) _
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa [derivative] using hasFDerivAt_const c x
  | add p q hp hq =>
    have hd : derivative (p + q) = derivative p + derivative q := by
      simp only [derivative, map_add, add_smul, sum_add_distrib]
    rw [hd]
    simp only [eval_add]
    exact hp.add hq
  | mul_X p j hp =>
    have hd : derivative (p * X j) =
        p.eval x • ContinuousLinearMap.proj j + x j • derivative p := by
      ext v
      simp only [derivative, Derivation.leibniz, smul_eq_mul, eval_add, eval_mul, eval_X,
        _root_.sum_apply, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
        pderiv_X, Pi.single_apply, apply_ite,
        add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
      simp [mul_comm]
    rw [hd]
    simp only [eval_mul, eval_X]
    exact hp.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) j).hasFDerivAt

omit [Fintype κ] [DecidableEq κ] in
private theorem pderiv_degree_succ (p : MvPolynomial κ ℝ) (i : κ)
    (hp : pderiv i p ≠ 0) : (pderiv i p).totalDegree + 1 ≤ p.totalDegree := by
  have hsupport : (pderiv i p).support.Nonempty := by
    simpa [Finset.nonempty_iff_ne_empty] using hp
  obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_sup _ hsupport (fun s => s.sum fun _ e => e)
  have hm' : m + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff] at hm ⊢
    rw [coeff_pderiv] at hm
    exact left_ne_zero_of_mul hm
  have hdeg := le_totalDegree hm'
  change (pderiv i p).support.sup (fun s => s.sum fun _ e => e) + 1 ≤ p.totalDegree
  rw [hm_eq]
  rw [Finsupp.sum_add_index' (h := fun _ e => e) (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at hdeg
  exact hdeg

private theorem linearHeatDeriv_degree (A : (κ → ℝ) →L[ℝ] (κ → ℝ))
    (p : MvPolynomial κ ℝ) : (linearHeatDeriv A p).totalDegree ≤ p.totalDegree := by
  apply totalDegree_finsetSum_le
  intro i _
  by_cases h : pderiv i p = 0
  · simp [h]
  have hlinear : (∑ j, C (A (Pi.single j 1) i) * X j : MvPolynomial κ ℝ).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_mul _ _).trans (by simp)
  exact (totalDegree_mul _ _).trans
    ((Nat.add_le_add_right hlinear _).trans (by
      simpa [Nat.add_comm] using pderiv_degree_succ p i h))

private theorem linearField_apply (A : (κ → ℝ) →L[ℝ] (κ → ℝ)) (v : κ → ℝ) (i : κ) :
    ∑ j, A (Pi.single j 1) i * v j = A v i := by
  have hv : (∑ j, Pi.single j (v j)) = v := by
    ext k
    simp only [Finset.sum_apply, Fintype.sum_pi_single]
  conv_rhs => rw [← hv, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_comm, ← smul_eq_mul, ← Pi.smul_apply, ← map_smul, ← Pi.single_smul]
  simp

theorem eval_linearHeatDeriv (A : (κ → ℝ) →L[ℝ] (κ → ℝ))
    (p : MvPolynomial κ ℝ) (v : κ → ℝ) :
    (linearHeatDeriv A p).eval v = fderiv ℝ (fun w : κ → ℝ => p.eval w) v (A v) := by
  rw [(hasFDerivAt_eval p v).fderiv]
  simp only [linearHeatDeriv, map_sum, map_mul, eval_C, eval_X, _root_.sum_apply,
    _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, linearField_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end PolynomialHeat

theorem LinearHeatDeriv.proof : LinearHeatDeriv.Stmt := by
  intro κ _ _ A p
  exact ⟨PolynomialHeat.linearHeatDeriv_degree A p, PolynomialHeat.eval_linearHeatDeriv A p⟩

end

end SigmaModel.Bg
