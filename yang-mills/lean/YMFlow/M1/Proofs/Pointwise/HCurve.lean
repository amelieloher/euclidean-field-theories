module

public import YMFlow.M1.Proofs.Pointwise.HLog
public import YMFlow.M1.Proofs.Pointwise.Curve
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.Taylor.Taylor02

@[expose] public section

open MeasureTheory
open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ} {ι : Type} [Fintype ι]

theorem rrM_shift (M : Lib.SUChart.Mat N) (X : Lie N) (s τ : ℝ) :
    Lib.SUChart.rrM N M ((s + τ) • X) = Lib.SUChart.rrM N (NormedSpace.exp (Lib.SUChart.iota N (s • X)) * M) (τ • X) := by
  unfold Lib.SUChart.rrM
  rw [exp_matL_add_smul, mul_assoc]

/-- The second derivative along a line of `ρ(exp(τ X) W)` at `0`. -/
theorem iteratedDeriv_two_rrM_le {W : Lib.SUChart.Mat N} {Bm : ℝ}
    (hB : ‖iteratedFDeriv ℝ 2 (Lib.SUChart.rrM N W) 0‖ ≤ Bm) (X : Lie N) :
    iteratedDeriv 2 (fun τ : ℝ => Lib.SUChart.rrM N W (τ • X)) 0 ≤ Bm * ‖X‖ ^ 2 := by
  have hr : ContDiff ℝ ∞ (Lib.SUChart.rrM N W) := contDiff_rrM_single W
  have h1 := Lib.Taylor.iteratedFDeriv_comp_clm_at (n := 2) (ContinuousLinearMap.toSpanSingleton ℝ X)
    (x := 0) (f := Lib.SUChart.rrM N W) (hr.contDiffAt.of_le (by norm_cast)) le_rfl
  have e : (fun τ : ℝ => Lib.SUChart.rrM N W (τ • X)) =
      Lib.SUChart.rrM N W ∘ (ContinuousLinearMap.toSpanSingleton ℝ X) := by
    funext τ; simp
  rw [e, iteratedDeriv_eq_iteratedFDeriv, h1]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, zero_smul]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ 2 (Lib.SUChart.rrM N W) _).le_opNorm _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right hB (pow_nonneg (norm_nonneg _) _)

/-- The pointwise convexity inequality: `ψ'' ψ ≥ ψ'^2 - γ B S ψ^2` at `0`. -/
theorem psi_second_le {γ : ℝ} (hγ : 0 ≤ γ) (A : ι → Lie N) (M : ι → Lib.SUChart.Mat N) {Bm : ℝ}
    (hB : ∀ e, ‖iteratedFDeriv ℝ 2 (Lib.SUChart.rrM N (M e)) 0‖ ≤ Bm) :
    (iteratedDeriv 1 (fun τ : ℝ => gH N ι γ (τ • A, M)) 0) ^ 2 -
        γ * (Bm * ∑ e, ‖A e‖ ^ 2) * (gH N ι γ (0 • A, M)) ^ 2 ≤
      iteratedDeriv 2 (fun τ : ℝ => gH N ι γ (τ • A, M)) 0 * gH N ι γ (0 • A, M) := by
  set Fn : ℝ → ℝ := fun τ => ∑ e, Lib.SUChart.rrM N (M e) (τ • A e) with hFn
  have hr : ∀ e, ContDiff ℝ ∞ (fun τ : ℝ => Lib.SUChart.rrM N (M e) (τ • A e)) := fun e =>
    (contDiff_rrM_single (M e)).comp (ContinuousLinearMap.toSpanSingleton ℝ (A e)).contDiff
  have hF : ContDiff ℝ ∞ Fn := ContDiff.sum fun e _ => hr e
  have hF1 : ∀ τ, HasDerivAt Fn (deriv Fn τ) τ := fun τ =>
    ((hF.differentiable (by simp)) τ).hasDerivAt
  have hdF : Differentiable ℝ (deriv Fn) := by
    have := hF.differentiable_iteratedDeriv 1 (by exact_mod_cast (show (1 : ℕ∞) < ⊤ from by simp))
    rwa [iteratedDeriv_one] at this
  set ψ : ℝ → ℝ := fun τ => gH N ι γ (τ • A, M) with hψ
  have hψe : ∀ τ, ψ τ = Real.exp (-(γ * Fn τ)) := fun τ => rfl
  have hψd : ∀ τ, HasDerivAt ψ (ψ τ * (-(γ * deriv Fn τ))) τ := fun τ => by
    have h := ((hF1 τ).const_mul γ).neg.exp
    exact h.congr_deriv (by simp only [Pi.neg_apply, hψe])
  have hψ1 : deriv ψ = fun τ => ψ τ * (-(γ * deriv Fn τ)) := funext fun τ => (hψd τ).deriv
  have hψ2 : ∀ τ, HasDerivAt (deriv ψ) (ψ τ * (-(γ * deriv Fn τ)) * (-(γ * deriv Fn τ)) +
      ψ τ * (-(γ * deriv (deriv Fn) τ))) τ := fun τ => by
    rw [hψ1]
    exact (hψd τ).mul (((hdF τ).hasDerivAt).const_mul γ).neg
  have hq : iteratedDeriv 2 ψ 0 = ψ 0 * (-(γ * deriv Fn 0)) * (-(γ * deriv Fn 0)) +
      ψ 0 * (-(γ * deriv (deriv Fn) 0)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hψ2 0).deriv
  have hp : iteratedDeriv 1 ψ 0 = ψ 0 * (-(γ * deriv Fn 0)) := by
    rw [iteratedDeriv_one]; exact (hψd 0).deriv
  have hF2 : deriv (deriv Fn) 0 ≤ Bm * ∑ e, ‖A e‖ ^ 2 := by
    have e1 : deriv (deriv Fn) 0 = iteratedDeriv 2 Fn 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [e1, hFn, iteratedDeriv_fun_sum (fun e _ => (hr e).contDiffAt.of_le (by norm_cast))]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => iteratedDeriv_two_rrM_le (hB e) (A e)
  have hψ0 : 0 < ψ 0 := Real.exp_pos _
  have h0 : gH N ι γ (0 • A, M) = ψ 0 := by simp [hψ]
  rw [h0, hq, hp]
  have h3 : 0 ≤ γ * ψ 0 ^ 2 := mul_nonneg hγ (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left hF2 h3]

end YMFlow.M1.Pointwise
