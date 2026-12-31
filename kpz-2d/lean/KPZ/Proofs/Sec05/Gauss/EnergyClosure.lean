module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
Extending the weighted contact inequalities to the Gaussian ground state
and its orthogonal complement by smooth cutoff.
-/

open Filter MeasureTheory Metric
open scoped ContDiff Topology

namespace KPZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private noncomputable def gauss_energy_cutoff : ContDiffBump (0 : E) :=
  ⟨1, 2, by norm_num, by norm_num⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gauss_bump_deriv_global :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : E, ‖fderiv ℝ ((gauss_energy_cutoff (E := E)) : E → ℝ) x‖ ≤ B := by
  let F := fderiv ℝ ((gauss_energy_cutoff (E := E)) : E → ℝ)
  have hc : HasCompactSupport F := (gauss_energy_cutoff (E := E)).hasCompactSupport.fderiv ℝ
  have H : Continuous (fun x : E => ‖F x‖) :=
    (((gauss_energy_cutoff (E := E)).contDiff (n := 1)).continuous_fderiv one_ne_zero).norm
  obtain ⟨B, hB⟩ := ((show IsCompact (tsupport F) from hc).image H).bddAbove
  refine ⟨max 0 B, le_max_left _ _, fun x => ?_⟩
  change ‖F x‖ ≤ _
  by_cases hx : x ∈ tsupport F
  · exact (hB ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_left _ _

private noncomputable def gauss_cutoff_test (g : E → ℝ) (k : ℕ) (x : E) : ℝ :=
  (gauss_energy_cutoff (E := E)) (((k : ℝ) + 1)⁻¹ • x) * g x

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gauss_cutoff_test_smooth {g : E → ℝ} (hg : ContDiff ℝ 1 g) (k : ℕ) :
    ContDiff ℝ 1 (gauss_cutoff_test g k) :=
  ((gauss_energy_cutoff (E := E)).contDiff.comp (contDiff_const_smul _)).mul hg

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gauss_cutoff_test_compact (g : E → ℝ) (k : ℕ) :
    HasCompactSupport (gauss_cutoff_test g k) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E) (2 * ((k : ℝ) + 1))) ?_
  intro x hx
  by_contra hn
  have hh : 2 * ((k : ℝ) + 1) < ‖x‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hn
  have hnorm : 2 ≤ dist (((k : ℝ) + 1)⁻¹ • x) (0 : E) := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul]
    exact (le_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)).2 hh.le
  exact hx (by
    simp only [gauss_cutoff_test, (gauss_energy_cutoff (E := E)).zero_of_le_dist hnorm, zero_mul])

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gauss_cutoff_test_eventual (g : E → ℝ) (x : E) :
    ∀ᶠ k : ℕ in atTop, gauss_cutoff_test g k =ᶠ[𝓝 x] g := by
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop N] with k hk
  let s : ℝ := ((k : ℝ) + 1)⁻¹
  have hn : ‖s • x‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by dsimp only [s]; positivity)]
    change ((k : ℝ) + 1)⁻¹ * ‖x‖ < 1
    rw [← div_eq_inv_mul, div_lt_one (by positivity : 0 < (k : ℝ) + 1)]
    exact hN.trans_le (by exact_mod_cast (hk.trans (Nat.le_succ k)))
  have h := (gauss_energy_cutoff (E := E)).eventuallyEq_one_of_mem_ball
    (show s • x ∈ ball (0 : E) (gauss_energy_cutoff (E := E)).rIn by
      simpa only [Metric.mem_ball, dist_zero_right, gauss_energy_cutoff] using hn)
  have h' := (continuous_const_smul s).continuousAt (x := x).eventually h
  filter_upwards [h'] with y hy
  change (gauss_energy_cutoff (E := E)) (s • y) = 1 at hy
  rw [gauss_cutoff_test]
  change (gauss_energy_cutoff (E := E)) (s • y) * g y = _
  rw [hy, one_mul]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gauss_cutoff_test_value (g : E → ℝ) (k : ℕ) (x : E) :
    gauss_cutoff_test g k x ^ 2 ≤ g x ^ 2 := by
  rw [gauss_cutoff_test, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ (gauss_energy_cutoff (E := E)).nonneg (gauss_energy_cutoff (E := E)).le_one)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gauss_cutoff_test_deriv {g : E → ℝ} (hg : Differentiable ℝ g)
    {B : ℝ} (hB : 0 ≤ B) (hBb : ∀ x : E, ‖fderiv ℝ ((gauss_energy_cutoff (E := E)) : E → ℝ) x‖ ≤ B)
    (k : ℕ) (x : E) :
    ‖fderiv ℝ (gauss_cutoff_test g k) x‖ ^ 2 ≤
      2 * B ^ 2 * g x ^ 2 + 2 * ‖fderiv ℝ g x‖ ^ 2 := by
  let s : ℝ := ((k : ℝ) + 1)⁻¹
  have hS : 0 ≤ s := by dsimp only [s]; positivity
  have hs : s ≤ 1 := (inv_le_one₀ (a := (k : ℝ) + 1) (by positivity)).mpr
    (by linarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  let D : E →L[ℝ] E := s • ContinuousLinearMap.id ℝ E
  let α (y : E) := (gauss_energy_cutoff (E := E)) (D y)
  have hα := (((gauss_energy_cutoff (E := E)).contDiff (n := 1)).differentiable one_ne_zero (D x)).hasFDerivAt.comp x
    D.hasFDerivAt
  have he : fderiv ℝ α x = (fderiv ℝ ((gauss_energy_cutoff (E := E)) : E → ℝ) (D x)).comp D := hα.fderiv
  have hαnorm : ‖fderiv ℝ α x‖ ≤ B := by
    rw [he]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hD : ‖D‖ ≤ 1 := by
      dsimp only [D]
      rw [norm_smul, Real.norm_of_nonneg hS]
      exact (mul_le_of_le_one_right hS (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E))).trans hs
    exact (mul_le_mul (hBb _) hD (norm_nonneg _) hB).trans_eq (mul_one B)
  have hprod : fderiv ℝ (gauss_cutoff_test g k) x =
      α x • fderiv ℝ g x + g x • fderiv ℝ α x :=
    (hα.differentiableAt.hasFDerivAt.mul (hg x).hasFDerivAt).fderiv
  have H : ‖fderiv ℝ (gauss_cutoff_test g k) x‖ ≤ ‖fderiv ℝ g x‖ + |g x| * B := by
    rw [hprod]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs (g x), Real.norm_of_nonneg (show 0 ≤ α x from
      (gauss_energy_cutoff (E := E)).nonneg)]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (gauss_energy_cutoff (E := E)).le_one)
      (mul_le_mul_of_nonneg_left hαnorm (abs_nonneg _))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) H 2
  have h := sq_nonneg (‖fderiv ℝ g x‖ - |g x| * B)
  nlinarith only [hsq, h, sq_abs (g x)]

/-- A form estimate with bounded coefficients extends from compact tests to
continuously differentiable functions with square-integrable value and derivative. -/
public theorem gauss_energy_estimate_extend {W A C g : E → ℝ}
    (hW : Continuous W) (hA : Continuous A) (hC : Continuous C)
    {K : ℝ} (hK : 0 ≤ K) (hW₀ : ∀ x, ‖W x‖ ≤ K)
    (hA₀ : ∀ x, ‖A x‖ ≤ K) (hC₀ : ∀ x, ‖C x‖ ≤ K)
    (hg : ContDiff ℝ 1 g) (hg₀ : Integrable (fun x => g x ^ 2))
    (hg₁ : Integrable (fun x => ‖fderiv ℝ g x‖ ^ 2))
    (hform : ∀ f : E → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      (∫ x, W x * f x ^ 2) ≤ (∫ x, A x * f x ^ 2) + (∫ x, C x * ‖fderiv ℝ f x‖ ^ 2)) :
    (∫ x, W x * g x ^ 2) ≤ (∫ x, A x * g x ^ 2) + (∫ x, C x * ‖fderiv ℝ g x‖ ^ 2) := by
  let f := gauss_cutoff_test g
  have hf (k : ℕ) : ContDiff ℝ 1 (f k) := gauss_cutoff_test_smooth hg k
  have hF (x : E) : ∀ᶠ k in atTop, f k x = g x :=
    (gauss_cutoff_test_eventual g x).mono fun _ he => he.eq_of_nhds
  have hD (x : E) : ∀ᶠ k in atTop, fderiv ℝ (f k) x = fderiv ℝ g x :=
    (gauss_cutoff_test_eventual g x).mono fun _ he => he.fderiv_eq
  have ht (U : E → ℝ) (hU : Continuous U) (hUb : ∀ x, ‖U x‖ ≤ K) :
      Tendsto (fun k : ℕ => ∫ x, U x * f k x ^ 2) atTop (𝓝 (∫ x, U x * g x ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => K * g x ^ 2)
      (fun k => (hU.mul ((hf k).continuous.pow 2)).aestronglyMeasurable) (hg₀.const_mul K) ?_ ?_
    · intro k
      filter_upwards with x
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (hUb x) (gauss_cutoff_test_value g k x) (sq_nonneg _) hK
    · filter_upwards with x
      exact tendsto_const_nhds.congr' ((hF x).mono fun _ he => by simp only [he])
  obtain ⟨B, hB, hBb⟩ := gauss_bump_deriv_global (E := E)
  have hc : Tendsto (fun k : ℕ => ∫ x, C x * ‖fderiv ℝ (f k) x‖ ^ 2) atTop
      (𝓝 (∫ x, C x * ‖fderiv ℝ g x‖ ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => K * (2 * B ^ 2 * g x ^ 2 + 2 * ‖fderiv ℝ g x‖ ^ 2))
      (fun k => (hC.mul (((hf k).continuous_fderiv one_ne_zero).norm.pow 2)).aestronglyMeasurable)
      (((hg₀.const_mul (2 * B ^ 2)).add (hg₁.const_mul 2)).const_mul K) ?_ ?_
    · intro k
      filter_upwards with x
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (hC₀ x) (gauss_cutoff_test_deriv (hg.differentiable one_ne_zero) hB hBb k x)
        (sq_nonneg _) hK
    · filter_upwards with x
      exact tendsto_const_nhds.congr' ((hD x).mono fun _ he => by simp only [he])
  exact le_of_tendsto_of_tendsto' (ht W hW hW₀) ((ht A hA hA₀).add hc)
    (fun k => hform (f k) (hf k) (gauss_cutoff_test_compact g k))

end KPZ
