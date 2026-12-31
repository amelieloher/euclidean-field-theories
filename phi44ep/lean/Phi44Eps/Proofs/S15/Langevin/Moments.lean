module

public import Phi44Eps.Defs.Core.FreeState
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.Foundations.Green.Inverse
import Phi44Eps.Proofs.Foundations.OneSite.ByParts
import Phi44Eps.Proofs.Foundations.OneSite.SecondMoment
import Phi44Eps.Proofs.Foundations.Periodisation.Images

/-!
# The fourth moments on the tori are bounded

For `0 < g < ∞` and masses in a bounded set the fourth moments of the spins are bounded uniformly in the torus (`exists_fourth_moment_bound`; `paper/phi44eps.tex`, (e.ferro.second), lines
976–979, and line 5702). The row sums of the interaction of a torus are at most those of `ℤ³`, so the second moments are bounded by `secondMomentByRowSum`, and the integration by parts at one
site bounds the fourth.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.TorusLimit

open OneSite

variable {ε : ℝ}

/-- The row sums of the interaction are bounded uniformly in the torus. -/
private theorem sum_abs_torusMatrix_le (hε : 0 ≤ ε) (hε1 : ε < 1) (n : ℕ) [NeZero n] (lam : ℝ) (x : TorusSite n) :
    ∑ y, |torusMatrix n ε lam 0 x y| ≤ (∑' z, |kineticKernel ε z|) + |lam| := by
  have hs : Summable fun z => |kineticKernel ε z| := (Green.summable_kineticKernel hε hε1).abs
  have h1 : ∀ a : TorusSite n, Summable fun z : Site => if torusProj n z = a then |kineticKernel ε z| else 0 := fun a =>
    hs.of_nonneg_of_le (fun z => by split_ifs <;> positivity) fun z => by split_ifs <;> simp
  have h2 : ∀ a : TorusSite n, |torusKineticKernel n ε a| ≤ ∑' z : Site, if torusProj n z = a then |kineticKernel ε z| else 0 := fun a => by
    rw [← (Periodisation.hasSum_torusKineticKernel n hε hε1 a).tsum_eq, ← Real.norm_eq_abs]
    refine tsum_of_norm_bounded (h1 a).hasSum fun z => ?_
    split_ifs <;> simp
  have h3 : ∑ a : TorusSite n, |torusKineticKernel n ε a| ≤ ∑' z, |kineticKernel ε z| :=
    (Finset.sum_le_sum fun a _ => h2 a).trans_eq (Periodisation.hasSum_of_fibres n fun a => (h1 a).hasSum).tsum_eq.symm
  calc ∑ y, |torusMatrix n ε lam 0 x y| ≤ ∑ y, (|torusKineticKernel n ε (x - y)| + if x = y then |lam| else 0) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [torusMatrix, abs_neg, Pi.zero_apply, add_zero]
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        split_ifs <;> simp
    _ = ∑ a, |torusKineticKernel n ε a| + |lam| := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ x)]
        congr 1
        exact (Equiv.subLeft x).sum_comp fun a => |torusKineticKernel n ε a|
    _ ≤ _ := add_le_add_left h3 _

theorem torusKineticKernel_neg (n : ℕ) [NeZero n] (ε : ℝ) (x : TorusSite n) : torusKineticKernel n ε (-x) = torusKineticKernel n ε x :=
  (torusFourier n).2.2.2.2.2.1 _ x

private theorem torusMatrix_symm (n : ℕ) [NeZero n] (ε lam : ℝ) : (torusMatrix n ε lam 0).IsSymm := by
  refine Matrix.IsSymm.ext fun x y => ?_
  simp only [torusMatrix, Pi.zero_apply, add_zero]
  rw [← neg_sub x y, torusKineticKernel_neg, if_congr (eq_comm (a := y) (b := x)) rfl rfl]

/-- **The fourth moments are bounded uniformly in the torus.** -/
theorem exists_fourth_moment_bound (hε : 0 ≤ ε) (hε1 : ε < 1) {g : ℝ≥0∞} (hg : 0 < g) (hg' : g < ⊤) (L : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (n : ℕ) [NeZero n] (lam : ℝ), |lam| ≤ L → IsProbabilityMeasure (torusLaw n ε g lam 0 0) ∧
      ∀ x : TorusSite n, Integrable (fun φ : TorusField n => φ x ^ 4) (torusLaw n ε g lam 0 0) ∧ ∫ φ, φ x ^ 4 ∂torusLaw n ε g lam 0 0 ≤ M := by
  have hG : 0 < g.toReal := ENNReal.toReal_pos hg.ne' hg'.ne
  set K : ℝ := (∑' z, |kineticKernel ε z|) + |L| with hK
  have hK0 : 0 ≤ K := add_nonneg (tsum_nonneg fun _ => abs_nonneg _) (abs_nonneg _)
  set M₂ : ℝ := (1 + K) / g.toReal + 1 with hM₂
  have hM1 : 1 ≤ M₂ := le_add_of_nonneg_left (by positivity)
  have hM2 : 1 + K * M₂ + 0 * √M₂ ≤ g.toReal * M₂ ^ 2 := by
    have h1 : 1 + K ≤ g.toReal * M₂ := by
      rw [hM₂, mul_add, mul_div_cancel₀ _ hG.ne', mul_one]
      linarith only [hG]
    nlinarith only [h1, hM1, hK0]
  refine ⟨(1 + K * M₂) / g.toReal, by positivity, fun n _ lam hlam => ⟨isProbabilityMeasure_ferroLaw hg _ _ _, fun x => ?_⟩⟩
  have hsym := torusMatrix_symm n ε lam
  have hrow : ∀ x : TorusSite n, ∑ y, |torusMatrix n ε lam 0 x y| ≤ K := fun x =>
    (sum_abs_torusMatrix_le hε hε1 n lam x).trans (add_le_add_right (hlam.trans (le_abs_self L)) _)
  have hsec := secondMomentByRowSum (TorusSite n) g (-lam) (torusMatrix n ε lam 0) 0 K 0 M₂ hg hg' hsym hrow (fun _ => by simp) (by linarith only [hM1]) hM2
  rw [torusLaw]
  set J := torusMatrix n ε lam 0
  have hprob := isProbabilityMeasure_ferroLaw hg (-lam) J 0
  set μ := ferroLaw g (-lam) J 0 with hμ
  have h4 : Integrable (fun φ : TorusField n => φ x ^ 4) μ := integrable_ferroLaw hg _ J 0 (by fun_prop) (expBounded_pow (expBounded_apply x) 4)
  have h2i : ∀ y, Integrable (fun φ : TorusField n => φ x * φ y) μ := fun y =>
    integrable_ferroLaw hg _ J 0 (by fun_prop) (expBounded_mul (expBounded_apply x) (expBounded_apply y))
  refine ⟨h4, ?_⟩
  have ibp := (siteIntegrationByParts (TorusSite n) g (-lam) J 0 hg hg' hsym x (fun φ => φ x) (fun _ => 1) (by fun_prop) (by fun_prop) (expBounded_apply x)
    (expBounded_const 1) fun φ => by simpa only [Function.update_self] using hasDerivAt_id' (φ x)).2.2
  rw [← hμ] at ibp
  have e : ∀ φ : TorusField n, φ x * (g.toReal * φ x ^ 3 - ∑ y, J x y * φ y - (0 : TorusField n) x) = g.toReal * φ x ^ 4 - ∑ y, J x y * (φ x * φ y) := fun φ => by
    rw [Pi.zero_apply, sub_zero, mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun y _ => by ring
  simp only [e] at ibp
  rw [integral_sub (h4.const_mul _) (integrable_finsetSum _ fun y _ => (h2i y).const_mul _), integral_finsetSum _ fun y _ => (h2i y).const_mul _] at ibp
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul] at ibp
  have h5 : ∀ y, |∫ φ, φ x * φ y ∂μ| ≤ M₂ := fun y =>
    calc |∫ φ, φ x * φ y ∂μ| ≤ ∫ φ, |φ x * φ y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ φ, (φ x ^ 2 + φ y ^ 2) / 2 ∂μ := by
        refine integral_mono (h2i y).abs (((hsec x).1.add (hsec y).1).div_const 2) fun φ => ?_
        rw [abs_mul, ← sq_abs (φ x), ← sq_abs (φ y)]
        linarith [sq_nonneg (|φ x| - |φ y|)]
      _ = ((∫ φ, φ x ^ 2 ∂μ) + ∫ φ, φ y ^ 2 ∂μ) / 2 := by rw [integral_div, integral_add (hsec x).1 (hsec y).1]
      _ ≤ M₂ := by linarith only [(hsec x).2, (hsec y).2]
  have h6 : ∑ y, J x y * ∫ φ, φ x * φ y ∂μ ≤ K * M₂ := by
    calc ∑ y, J x y * ∫ φ, φ x * φ y ∂μ ≤ ∑ y, |J x y| * M₂ := Finset.sum_le_sum fun y _ =>
          (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (h5 y) (abs_nonneg _)))
      _ ≤ K * M₂ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hrow x) (by linarith only [hM1])
  rw [le_div_iff₀ hG]
  linarith only [ibp, h6]

end Phi44Eps.Proofs.TorusLimit
