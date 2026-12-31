module

public import SigmaModel.Defs.Drift.Tensors
import SigmaModel.Proofs.Bg.Gauss2.Wick.Step
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.MvPolynomial.Eval

/-! For `DriftPlaneMap`, finite Wick expectations are smooth in the mean (L2257–2263). -/

public section

open MeasureTheory MvPolynomial

namespace SigmaModel.DriftPlaneMap

theorem multilinear_eval_polynomial {ι α : Type*} [Fintype ι] [Fintype α]
    (A : ContinuousMultilinearMap ℝ (fun _ : α => ι → ℝ) ℝ) :
    ∃ p : MvPolynomial ι ℝ, ∀ x, p.eval x = A (fun _ => x) := by
  classical
  let b (i : ι) : ι → ℝ := Pi.single i 1
  refine ⟨∑ k : α → ι, C (A (fun a => b (k a))) * ∏ a, X (k a), fun x => ?_⟩
  have hx : (∑ i : ι, x i • b i) = x := by
    funext i
    simp [b, Pi.single_apply, mul_ite]
  rw [← hx] at ⊢
  simp only [eval_sum, eval_mul, eval_C, map_prod, eval_X]
  conv_lhs => rw [hx]
  rw [A.map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [A.map_smul_univ]
  exact mul_comm _ _

theorem gaussian_integral_polynomial {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq η]
    (S : Matrix η η ℝ) (p : MvPolynomial (ι ⊕ η) ℝ) :
    ∃ q : MvPolynomial ι ℝ, ∀ x,
      (∫ z, p.eval (Sum.elim x z) ∂Bg.gaussianCoords 0 S) = q.eval x := by
  classical
  let a (n : (ι ⊕ η) →₀ ℕ) (x : ι → ℝ) := ∏ i, x i ^ n (.inl i)
  let b (n : (ι ⊕ η) →₀ ℕ) (z : η → ℝ) := ∏ j, z j ^ n (.inr j)
  let c (n : (ι ⊕ η) →₀ ℕ) := ∫ z, b n z ∂Bg.gaussianCoords 0 S
  refine ⟨∑ n ∈ p.support, C (p.coeff n * c n) * ∏ i : ι, X i ^ n (.inl i), fun x => ?_⟩
  have he (z : η → ℝ) :
      p.eval (Sum.elim x z) = ∑ n ∈ p.support, (p.coeff n * a n x) * b n z := by
    conv_lhs => rw [p.as_sum]
    simp only [eval_sum, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, a, b, mul_assoc]
  simp only [he, eval_sum, eval_mul, eval_C, map_prod, map_pow, eval_X]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro n _
    rw [integral_const_mul]
    change (p.coeff n * a n x) * c n = (p.coeff n * c n) * a n x
    ring
  · intro n _
    apply Integrable.const_mul
    have hp := Bg.WickStep.integrableEval S (∏ j : η, X j ^ n (.inr j))
    simpa only [map_prod, map_pow, eval_X, b] using hp

theorem polynomial_contDiff {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : WithTop ℕ∞} (p : MvPolynomial ι ℝ) (x : E → ι → ℝ)
    (hx : ∀ i, ContDiff ℝ n (fun v => x v i)) :
    ContDiff ℝ n (fun v => p.eval (x v)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using contDiff_const (c := c)
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | mul_X p i hp => simpa only [eval_mul, eval_X] using hp.mul (hx i)

end SigmaModel.DriftPlaneMap
