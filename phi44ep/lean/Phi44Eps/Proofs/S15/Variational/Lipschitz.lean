module

public import Phi44Eps.Statements.S15.VariationalStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.FormDomain.Basic
import Phi44Eps.Proofs.Foundations.FormDomain.Lipschitz
import Phi44Eps.Proofs.Foundations.SpinEnergy.Calculus
import Phi44Eps.Proofs.Foundations.SpinEnergy.Energy

/-!
# Locally Lipschitz functions of polynomial growth are in the form domain

Paper `paper/phi44eps.tex`, line 5814. The target is `locallyLipschitzInFormDomain`. The law of a finite system has moments of all orders, so a function that grows, with its gradient, at most polynomially is square
integrable with its gradient, and `LipschitzInFormDomain.Stmt` applies. The matrix `J` need not be symmetric.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Phi44Eps.Proofs

namespace Variational

variable {X : Type*} [Fintype X]

/-- Polynomials in the norm are of exponential growth. -/
private theorem expBounded_poly (D : ℝ) (m : ℕ) : ExpBounded fun φ : X → ℝ => D * (1 + ‖φ‖) ^ m := by
  refine ⟨|D| + m, fun φ => ?_⟩
  have hS : 0 ≤ ∑ x, |φ x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have hn : ‖φ‖ ≤ ∑ x, |φ x| := (pi_norm_le_iff_of_nonneg hS).mpr fun x =>
    Finset.single_le_sum (f := fun x => |φ x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
  have h1 : (1 + ‖φ‖) ^ m ≤ Real.exp (m * ∑ x, |φ x|) := by
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    linarith only [hn, Real.add_one_le_exp (∑ x, |φ x|)]
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖φ‖) ^ m)]
  refine mul_le_mul (le_add_of_nonneg_right m.cast_nonneg) (h1.trans (Real.exp_le_exp.2 ?_)) (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg D)) hS

/-- Polynomials in the norm are square integrable under the law of a finite system. -/
private theorem memLp_poly {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (C : ℝ) (k : ℕ) : MemLp (fun φ : X → ℝ => C * (1 + ‖φ‖) ^ k) 2 (ferroLaw g b J h) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop : Continuous fun φ : X → ℝ => C * (1 + ‖φ‖) ^ k).aestronglyMeasurable).2 ?_
  have e : (fun φ : X → ℝ => (C * (1 + ‖φ‖) ^ k) ^ 2) = fun φ => C ^ 2 * (1 + ‖φ‖) ^ (k * 2) := funext fun φ => by ring
  rw [e]
  exact integrable_ferroLaw hg b J h (by fun_prop) (expBounded_poly _ _)

theorem continuous_pairing (v : X → ℝ) : Continuous (fieldPairing v) := by
  have e : fieldPairing v = fun u => ∑ x, v x * u x := funext fun u => by rw [fieldPairing, tsum_fintype]
  rw [e]
  fun_prop

/-- `X_v` is square integrable under the law of a finite system. -/
theorem memLp_pairing {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h v : X → ℝ) : MemLp (fieldPairing v) 2 (ferroLaw g b J h) := by
  refine (memLp_poly hg b J h (∑ x, |v x|) 1).mono' (continuous_pairing v).aestronglyMeasurable (ae_of_all _ fun φ => ?_)
  rw [fieldPairing, tsum_fintype, pow_one, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm φ x).trans (le_add_of_nonneg_left zero_le_one)) (abs_nonneg _)

private theorem norm_toLp_le (v : X → ℝ) : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ X)‖ ≤ Fintype.card X * ‖v‖ := by
  classical
  have h1 : (WithLp.toLp 2 v : EuclideanSpace ℝ X) = ∑ x, EuclideanSpace.single x (v x) := by
    ext y
    simp [Finset.sum_apply]
  rw [h1]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ ‖v‖ fun x _ => ?_).trans (by simp)
  rw [PiLp.norm_single]
  exact norm_le_pi_norm v x

end Variational

open Variational in
/-- **Functions in the form domain** (`Phi44Eps.LocallyLipschitzInFormDomain.Stmt`; paper, line 5814). -/
theorem locallyLipschitzInFormDomain : Phi44Eps.LocallyLipschitzInFormDomain.Stmt := by
  intro X _ _ g b J h hg hg' F C k hF hb hd μ
  have hC (φ : X → ℝ) : 0 ≤ C * (1 + ‖φ‖) ^ k := (abs_nonneg _).trans (hb φ)
  have h2 : MemLp F 2 μ := (memLp_poly hg b J h C k).mono' hF.continuous.aestronglyMeasurable (ae_of_all _ hb)
  have h3 : MemLp (fun φ => (WithLp.toLp 2 (spinGradient F φ) : EuclideanSpace ℝ X)) 2 μ := by
    refine ((memLp_poly hg b J h C k).const_mul (Fintype.card X : ℝ)).mono' (FormDomain.gradE_measurable F).aestronglyMeasurable (ae_of_all _ fun φ => ?_)
    refine (norm_toLp_le _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    by_cases hφ : DifferentiableAt ℝ F φ
    · exact hd φ hφ
    · have e : spinGradient F φ = 0 := funext fun x => by simp [spinGradient, fderiv_zero_of_not_differentiableAt hφ]
      rw [e, norm_zero]
      exact hC φ
  refine ⟨h2, h3, ?_⟩
  have hlaw : μ = gibbsMeasure (Phi44Eps.spinEnergy g b J h) := ferroLaw_eq_gibbsMeasure hg hg' b J h
  have hp : IsProbabilityMeasure μ := isProbabilityMeasure_ferroLaw hg b J h
  clear_value μ
  subst hlaw
  obtain ⟨V, hV, e⟩ := lipschitzInFormDomain X _ (contDiff_spinEnergy g b J h) hp F hF h2 h3
  have e2 : V = h3.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [e, h3.coeFn_toLp] with φ h4 h5
    rw [h5, ← h4]
  exact e2 ▸ hV

end Phi44Eps.Proofs
