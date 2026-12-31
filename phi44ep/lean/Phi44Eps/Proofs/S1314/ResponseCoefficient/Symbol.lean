module

public import Phi44Eps.Defs.Core.Kernels
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Phi44Eps.Proofs.Foundations.Fourier.BrillouinTorus
import Phi44Eps.Proofs.Foundations.Fourier.Coefficients
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S8.Cutoff.Symbol
import Phi44Eps.Proofs.S8.Response.Weak
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The symbol of `K_R`

Paper `paper/phi44eps.tex`, lines 5133 and 5143: `K̂_R(p) = e^{-R² ω₀(p)}` satisfies `K̂_R(p) (R|p|)² ≤ C` on `[-π,π]³`, the integral of `K̂_R(p) (1 + R|p|)` is at most `C R⁻³`, and a sum of
`w(t) K_R(d(t))` is the integral of `K̂_R` against `∑ w(t) cos(p·d(t))`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.ResponseWave

/-! ### The angle -/

theorem momentumDot_eq_inner (p : Space) (x : Site) : momentumDot p x = inner ℝ p (siteToSpace x) := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- `1 - cos(p·x) ≤ |p|² |x|²/2`. -/
theorem abs_cos_sub_one_le (p : Space) (x : Site) : |Real.cos (momentumDot p x) - 1| ≤ ‖p‖ ^ 2 * siteNorm x ^ 2 / 2 := by
  have h1 : |momentumDot p x| ≤ ‖p‖ * siteNorm x := by
    rw [momentumDot_eq_inner]
    exact abs_real_inner_le_norm _ _
  have h2 : momentumDot p x ^ 2 ≤ (‖p‖ * siteNorm x) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.cos_le_one _))]
  have h3 := Real.one_sub_sq_div_two_le_cos (x := momentumDot p x)
  rw [mul_pow] at h2
  linarith

/-! ### The symbol -/

/-- The symbol `e^{-R² ω₀(p)}` of `K_R`. -/
@[expose] noncomputable def symbol (R : ℝ) (p : Space) : ℝ := Real.exp (-R ^ 2 * lapSymbol p)

theorem symbol_pos (R : ℝ) (p : Space) : 0 < symbol R p := Real.exp_pos _

theorem symbol_le_one (R : ℝ) (p : Space) : symbol R p ≤ 1 := Real.exp_le_one_iff.2 (by
  rw [neg_mul]
  exact neg_nonpos.2 (mul_nonneg (sq_nonneg _) (Fourier.lapSymbol_nonneg p)))

theorem continuous_symbol (R : ℝ) : Continuous (symbol R) := Real.continuous_exp.comp (continuous_const.mul Fourier.continuous_lapSymbol)

/-- The Fourier series of `K_R`. -/
theorem hasSum_symbol (R : ℝ) (p : Space) : HasSum (fun x => smoothingKernel R x * Real.cos (momentumDot p x)) (symbol R p) :=
  Cutoff.hasSum_laplaceKernel_mul_cos (F := fun s => Real.exp (-R ^ 2 * s)) (by fun_prop) (Kernels.hasSum_heatKernel (sq_nonneg R)).summable p

/-- `ω₀(p) ≥ |p|²/4` on `[-π,π]³`. -/
theorem norm_sq_le {p : Space} (hp : p ∈ brillouinZone) : ‖p‖ ^ 2 ≤ 4 * lapSymbol p := by
  rw [EuclideanSpace.norm_sq_eq, lapSymbol, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 := Real.cos_le_one_sub_mul_cos_sq (abs_le.2 (hp k))
  have h2 : (1 : ℝ) / 8 ≤ 2 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [Real.pi_le_four, Real.pi_pos]
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (p k))
  rw [Real.norm_eq_abs, sq_abs]
  linarith

/-- `K̂_R(p) (R|p|)² ≤ 4`. -/
theorem symbol_mul_sq_le (R : ℝ) {p : Space} (hp : p ∈ brillouinZone) : symbol R p * (R * ‖p‖) ^ 2 ≤ 4 := by
  have h1 : (R * ‖p‖) ^ 2 ≤ 4 * (R ^ 2 * lapSymbol p) := by
    rw [mul_pow]
    linarith [mul_le_mul_of_nonneg_left (norm_sq_le hp) (sq_nonneg R)]
  have h2 := Real.add_one_le_exp (R ^ 2 * lapSymbol p)
  have h3 : symbol R p * Real.exp (R ^ 2 * lapSymbol p) = 1 := by
    rw [symbol, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have h4 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans h2) (by norm_num : (0 : ℝ) ≤ 4))) (symbol_pos R p).le
  linarith

private theorem integrableOn_of_continuous {f : Space → ℝ} (hf : Continuous f) : IntegrableOn f brillouinZone :=
  hf.continuousOn.integrableOn_compact Fourier.isCompact_brillouinZone

/-- The integral of `K̂_R(p) (1 + R|p|)` is at most `C R⁻³`. -/
theorem exists_integral_symbol_le : ∃ C > (0 : ℝ), ∀ R : ℝ, 2 ≤ R → (2 * Real.pi)⁻¹ ^ 3 * ∫ p in brillouinZone, symbol R p * (1 + R * ‖p‖) ≤ C / R ^ 3 := by
  obtain ⟨D, hD, h⟩ := InsertionResponse.exists_kernel_le
  refine ⟨4 * (8 * D), by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  -- half of the exponent absorbs the factor
  have h1 (p : Space) (hp : p ∈ brillouinZone) : symbol R p * (1 + R * ‖p‖) ≤ 4 * (symbol (R / 2) p * Real.cos (momentumDot p 0)) := by
    have hu : 0 ≤ R ^ 2 * lapSymbol p := mul_nonneg (sq_nonneg _) (Fourier.lapSymbol_nonneg p)
    have e : symbol R p = symbol (R / 2) p * Real.exp (-(3 / 4 * (R ^ 2 * lapSymbol p))) := by
      rw [symbol, symbol, ← Real.exp_add]
      congr 1
      ring
    have h2 : (R * ‖p‖) ^ 2 ≤ 4 * (R ^ 2 * lapSymbol p) := by
      rw [mul_pow]
      linarith [mul_le_mul_of_nonneg_left (norm_sq_le hp) (sq_nonneg R)]
    have h3 : 1 + R * ‖p‖ ≤ 4 * Real.exp (3 / 4 * (R ^ 2 * lapSymbol p)) := by
      have h4 := Real.add_one_le_exp (3 / 4 * (R ^ 2 * lapSymbol p))
      nlinarith [sq_nonneg (R * ‖p‖ - 2)]
    rw [Fourier.momentumDot_zero_right, Real.cos_zero, mul_one, e, mul_assoc, mul_comm 4]
    refine mul_le_mul_of_nonneg_left ?_ (symbol_pos _ p).le
    have h5 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-(3 / 4 * (R ^ 2 * lapSymbol p)))).le
    rwa [mul_left_comm _ (4 : ℝ), ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h5
  have h2 : ∫ p in brillouinZone, symbol R p * (1 + R * ‖p‖) ≤ ∫ p in brillouinZone, 4 * (symbol (R / 2) p * Real.cos (momentumDot p 0)) := by
    refine setIntegral_mono_on (integrableOn_of_continuous ?_) (integrableOn_of_continuous ?_) Fourier.measurableSet_brillouinZone h1
    · exact (continuous_symbol R).mul (by fun_prop)
    · exact continuous_const.mul ((continuous_symbol _).mul (Real.continuous_cos.comp (Fourier.continuous_momentumDot 0)))
  rw [integral_const_mul] at h2
  have h3 : smoothingKernel (R / 2) 0 = (2 * Real.pi)⁻¹ ^ 3 * ∫ p in brillouinZone, symbol (R / 2) p * Real.cos (momentumDot p 0) := rfl
  have h4 := h (R / 2) (by linarith) 0
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
  rw [mul_left_comm, ← h3]
  refine (mul_le_mul_of_nonneg_left h4 (by norm_num)).trans_eq ?_
  field_simp
  norm_num

/-! ### Sums of waves -/

variable {T : Type} {w : T → ℝ}

theorem summable_wave (hw : Summable w) (d : T → Site) (p : Space) : Summable fun t => w t * Real.cos (momentumDot p (d t)) :=
  hw.abs.of_norm_bounded fun t => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

theorem continuous_wave (hw : Summable w) (d : T → Site) : Continuous fun p => ∑' t, w t * Real.cos (momentumDot p (d t)) :=
  continuous_tsum (fun t => continuous_const.mul (Real.continuous_cos.comp (Fourier.continuous_momentumDot (d t)))) hw.abs fun t p => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

/-- **A sum against `K_R` as an integral over the momenta.** -/
theorem integral_symbol_wave [Countable T] (hw : Summable w) (d : T → Site) (R : ℝ) :
    (2 * Real.pi)⁻¹ ^ 3 * ∫ p in brillouinZone, symbol R p * ∑' t, w t * Real.cos (momentumDot p (d t)) = ∑' t, w t * smoothingKernel R (d t) := by
  have hfin : IsFiniteMeasure ((volume : Measure Space).restrict brillouinZone) := isFiniteMeasure_restrict.2 Fourier.isCompact_brillouinZone.measure_lt_top.ne
  have h := hasSum_integral_of_dominated_convergence (μ := (volume : Measure Space).restrict brillouinZone)
    (F := fun t p => symbol R p * (w t * Real.cos (momentumDot p (d t)))) (f := fun p => symbol R p * ∑' t, w t * Real.cos (momentumDot p (d t))) (fun t _ => |w t|)
    (fun t => ((continuous_symbol R).mul (continuous_const.mul (Real.continuous_cos.comp (Fourier.continuous_momentumDot (d t))))).aestronglyMeasurable)
    (fun t => .of_forall fun p => ?_) (.of_forall fun _ => hw.abs) (integrable_const _) (.of_forall fun p => (summable_wave hw d p).hasSum.mul_left _)
  · rw [← h.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun t => ?_
    have h1 : smoothingKernel R (d t) = (2 * Real.pi)⁻¹ ^ 3 * ∫ p in brillouinZone, symbol R p * Real.cos (momentumDot p (d t)) := rfl
    rw [h1, mul_left_comm (w t), ← integral_const_mul (w t)]
    simp only [mul_left_comm (w t)]
  · rw [norm_mul, norm_mul, Real.norm_of_nonneg (symbol_pos R p).le]
    exact (mul_le_of_le_one_left (by positivity) (symbol_le_one R p)).trans (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _))

end Phi44Eps.Proofs.ResponseWave
