module

public import YMFlow.M456.Proofs.RootComparisons.Path
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.SUChart.SUChart02

/-!
# x.rootcomparisons: algebra for (e.rootderivative)

Conjugation and products of unitary matrices near the identity, the four positions of the differentiated
link in a plaquette (`hol_case0` … `hol_case3`), and a derivative bounded by a Lipschitz constant at the
point (`abs_deriv_le`).
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.RootComparisons

open YMFlow Filter Topology
open scoped Matrix.Norms.Frobenius

variable {N : ℕ}

theorem norm_inv_sub_one (a : SU N) : ‖Lib.SUChart.mat a⁻¹ - 1‖ = ‖Lib.SUChart.mat a - 1‖ := by
  have h := norm_inv_sub_inv a 1
  rwa [inv_one] at h

theorem norm_conj_sub_one (a f : SU N) : ‖Lib.SUChart.mat (a * f * a⁻¹) - 1‖ = ‖Lib.SUChart.mat f - 1‖ := by
  have e : Lib.SUChart.mat (a * f * a⁻¹) - 1 = Lib.SUChart.mat a * (Lib.SUChart.mat f - 1) * Lib.SUChart.mat a⁻¹ := by
    rw [Lib.Resolvent.mat_mul, Lib.Resolvent.mat_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Lib.Resolvent.mat_inv, YMFlow.Lib.SUChart.self_mul_star]
  rw [e, norm_mul_right, norm_mul_left]

theorem norm_conj_sub (a f : SU N) : ‖Lib.SUChart.mat (a * f * a⁻¹) - Lib.SUChart.mat f‖ ≤ 2 * ‖Lib.SUChart.mat a - 1‖ * ‖Lib.SUChart.mat f - 1‖ := by
  have e : Lib.SUChart.mat (a * f * a⁻¹) - Lib.SUChart.mat f = (Lib.SUChart.mat a - 1) * (Lib.SUChart.mat f - 1) * Lib.SUChart.mat a⁻¹ + (Lib.SUChart.mat f - 1) * (Lib.SUChart.mat a⁻¹ - 1) := by
    simp only [Lib.Resolvent.mat_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    rw [Lib.Resolvent.mat_inv, YMFlow.Lib.SUChart.self_mul_star]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul_right]
  have h1 := Matrix.frobenius_norm_mul (Lib.SUChart.mat a - 1) (Lib.SUChart.mat f - 1)
  have h2 := Matrix.frobenius_norm_mul (Lib.SUChart.mat f - 1) (Lib.SUChart.mat a⁻¹ - 1)
  rw [norm_inv_sub_one] at h2
  linarith [mul_comm ‖Lib.SUChart.mat f - 1‖ ‖Lib.SUChart.mat a - 1‖]

theorem norm_left_mul_sub (g H : SU N) :
    ‖Lib.SUChart.mat (g * H) - Lib.SUChart.mat H - (Lib.SUChart.mat g - 1)‖ ≤ ‖Lib.SUChart.mat g - 1‖ * ‖Lib.SUChart.mat H - 1‖ := by
  have e : Lib.SUChart.mat (g * H) - Lib.SUChart.mat H - (Lib.SUChart.mat g - 1) = (Lib.SUChart.mat g - 1) * (Lib.SUChart.mat H - 1) := by
    simp only [Lib.Resolvent.mat_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
  rw [e]
  exact Matrix.frobenius_norm_mul _ _

theorem norm_right_mul_sub (H g : SU N) :
    ‖Lib.SUChart.mat (H * g) - Lib.SUChart.mat H - (Lib.SUChart.mat g - 1)‖ ≤ ‖Lib.SUChart.mat H - 1‖ * ‖Lib.SUChart.mat g - 1‖ := by
  have e : Lib.SUChart.mat (H * g) - Lib.SUChart.mat H - (Lib.SUChart.mat g - 1) = (Lib.SUChart.mat H - 1) * (Lib.SUChart.mat g - 1) := by
    simp only [Lib.Resolvent.mat_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  rw [e]
  exact Matrix.frobenius_norm_mul _ _

/-- The differentiated link is the first link of the plaquette. -/
theorem hol_case0 (a b c d e : SU N) :
    ‖Lib.SUChart.mat ((e * a) * b * c⁻¹ * d⁻¹) - Lib.SUChart.mat (a * b * c⁻¹ * d⁻¹) - (Lib.SUChart.mat e - 1)‖ ≤
      ‖Lib.SUChart.mat e - 1‖ * ‖Lib.SUChart.mat (a * b * c⁻¹ * d⁻¹) - 1‖ := by
  have h : (e * a) * b * c⁻¹ * d⁻¹ = e * (a * b * c⁻¹ * d⁻¹) := by group
  rw [h]
  exact norm_left_mul_sub _ _

/-- The differentiated link is the second link of the plaquette. -/
theorem hol_case1 (a b c d e : SU N) :
    ‖Lib.SUChart.mat (a * (e * b) * c⁻¹ * d⁻¹) - Lib.SUChart.mat (a * b * c⁻¹ * d⁻¹) - (Lib.SUChart.mat e - 1)‖ ≤
      ‖Lib.SUChart.mat e - 1‖ * (‖Lib.SUChart.mat (a * b * c⁻¹ * d⁻¹) - 1‖ + 2 * ‖Lib.SUChart.mat a - 1‖) := by
  set H := a * b * c⁻¹ * d⁻¹
  have h : a * (e * b) * c⁻¹ * d⁻¹ = (a * e * a⁻¹) * H := by simp only [H]; group
  rw [h]
  have e1 : Lib.SUChart.mat ((a * e * a⁻¹) * H) - Lib.SUChart.mat H - (Lib.SUChart.mat e - 1) =
      (Lib.SUChart.mat ((a * e * a⁻¹) * H) - Lib.SUChart.mat H - (Lib.SUChart.mat (a * e * a⁻¹) - 1)) + (Lib.SUChart.mat (a * e * a⁻¹) - Lib.SUChart.mat e) := by abel
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_left_mul_sub (a * e * a⁻¹) H
  rw [norm_conj_sub_one] at h1
  have h2 := norm_conj_sub a e
  nlinarith [norm_nonneg (Lib.SUChart.mat e - 1), norm_nonneg (Lib.SUChart.mat a - 1)]

/-- The differentiated link is the third link of the plaquette (traversed backwards). -/
theorem hol_case2 (a b c d e : SU N) :
    ‖Lib.SUChart.mat (a * b * (e * c)⁻¹ * d⁻¹) - Lib.SUChart.mat (a * b * c⁻¹ * d⁻¹) - (Lib.SUChart.mat e⁻¹ - 1)‖ ≤
      ‖Lib.SUChart.mat e - 1‖ * (‖Lib.SUChart.mat (a * b * c⁻¹ * d⁻¹) - 1‖ + 2 * ‖Lib.SUChart.mat d - 1‖) := by
  set H := a * b * c⁻¹ * d⁻¹
  have h : a * b * (e * c)⁻¹ * d⁻¹ = H * (d * e⁻¹ * d⁻¹) := by simp only [H]; group
  rw [h]
  have e1 : Lib.SUChart.mat (H * (d * e⁻¹ * d⁻¹)) - Lib.SUChart.mat H - (Lib.SUChart.mat e⁻¹ - 1) =
      (Lib.SUChart.mat (H * (d * e⁻¹ * d⁻¹)) - Lib.SUChart.mat H - (Lib.SUChart.mat (d * e⁻¹ * d⁻¹) - 1)) + (Lib.SUChart.mat (d * e⁻¹ * d⁻¹) - Lib.SUChart.mat e⁻¹) := by
    abel
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_right_mul_sub H (d * e⁻¹ * d⁻¹)
  rw [norm_conj_sub_one, norm_inv_sub_one] at h1
  have h2 := norm_conj_sub d e⁻¹
  rw [norm_inv_sub_one] at h2
  nlinarith [norm_nonneg (Lib.SUChart.mat e - 1), norm_nonneg (Lib.SUChart.mat d - 1)]

/-- The differentiated link is the fourth link of the plaquette (traversed backwards). -/
theorem hol_case3 (a b c d e : SU N) :
    ‖Lib.SUChart.mat (a * b * c⁻¹ * (e * d)⁻¹) - Lib.SUChart.mat (a * b * c⁻¹ * d⁻¹) - (Lib.SUChart.mat e⁻¹ - 1)‖ ≤
      ‖Lib.SUChart.mat e - 1‖ * ‖Lib.SUChart.mat (a * b * c⁻¹ * d⁻¹) - 1‖ := by
  have h : a * b * c⁻¹ * (e * d)⁻¹ = (a * b * c⁻¹ * d⁻¹) * e⁻¹ := by group
  rw [h]
  have := norm_right_mul_sub (a * b * c⁻¹ * d⁻¹) e⁻¹
  rw [norm_inv_sub_one] at this
  linarith [mul_comm ‖Lib.SUChart.mat (a * b * c⁻¹ * d⁻¹) - 1‖ ‖Lib.SUChart.mat e - 1‖]

/-- `‖P H P⁻¹ - H‖ ≤ 2 ‖P - 1‖ ‖H - 1‖`. -/
theorem norm_conj_sub' (P H : SU N) :
    ‖Lib.SUChart.mat (P * H * P⁻¹) - Lib.SUChart.mat H‖ ≤ 2 * ‖Lib.SUChart.mat P - 1‖ * ‖Lib.SUChart.mat H - 1‖ := norm_conj_sub P H

/-- A derivative at `0` whose function is Lipschitz at `0` up to a quadratic term. -/
theorem abs_deriv_le {h : ℝ → ℝ} {d K K₂ : ℝ} (hd : HasDerivAt h d 0) (hK : 0 ≤ K) (hK2 : 0 ≤ K₂)
    (hb : ∀ t, |h t - h 0| ≤ K * |t| + K₂ * t ^ 2) : |d| ≤ K := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hf := hd.hasFDerivAt
  have hlip : ∀ᶠ t in 𝓝 (0 : ℝ), ‖h t - h 0‖ ≤ (K + ε) * ‖t - 0‖ := by
    have hball : Metric.ball (0 : ℝ) (ε / (K₂ + 1)) ∈ 𝓝 (0 : ℝ) :=
      Metric.ball_mem_nhds _ (div_pos hε (by linarith))
    filter_upwards [hball] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    rw [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs]
    have h1 := hb t
    have h2 : K₂ * t ^ 2 ≤ ε * |t| := by
      have h3 : K₂ * |t| ≤ ε := by
        have h4 : K₂ * |t| ≤ (K₂ + 1) * |t| := by nlinarith [abs_nonneg t]
        have h5 : (K₂ + 1) * |t| < ε := by
          rw [lt_div_iff₀ (by linarith)] at ht; linarith
        linarith
      have : K₂ * t ^ 2 = (K₂ * |t|) * |t| := by rw [← sq_abs]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right h3 (abs_nonneg t)
    linarith
  have := hf.le_of_lip' (by positivity) hlip
  rwa [ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs] at this

end YMFlow.M456.Proofs.RootComparisons
