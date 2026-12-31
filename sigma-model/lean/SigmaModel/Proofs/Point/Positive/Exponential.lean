module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Exponential moment positivity for PointPositive (L7811) -/

public section

open MeasureTheory Filter Finset
open scoped Topology

namespace SigmaModel.PointPositive

noncomputable section

variable {Ω J I : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [Fintype J] [Fintype I]

/-- A monomial in a finite family of scalar functions. -/
@[expose] def monomial (f : J → Ω → ℂ) (k : J → ℕ) (q : Ω) : ℂ := ∏ i, f i q ^ k i

omit [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
theorem monomial_add (f : J → Ω → ℂ) (k j : J → ℕ) (q : Ω) :
    monomial f (k + j) q = monomial f k q * monomial f j q := by
  simp [monomial, Pi.add_apply, pow_add, prod_mul_distrib]

omit [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
private theorem continuous_monomial (f : J → Ω → ℂ) (hf : ∀ i, Continuous (f i))
    (k : J → ℕ) : Continuous (monomial f k) :=
  continuous_finsetProd _ fun i _ => (hf i).pow _

private theorem power_moment_nonneg (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : J → Ω → ℂ) (hf : ∀ i, Continuous (f i))
    (hm : ∀ k, 0 ≤ (∫ q, monomial f k q ∂μ).re)
    (E : Ω → ℝ) (hE : Continuous E) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (e : I → J → ℕ) (he : ∀ q, (E q : ℂ) = ∑ i, (c i : ℂ) * monomial f (e i) q)
    (m : ℕ) (k : J → ℕ) :
    0 ≤ (∫ q, (E q : ℂ) ^ m * monomial f k q ∂μ).re := by
  induction m generalizing k with
  | zero => simpa only [pow_zero, one_mul] using hm k
  | succ m ih =>
    let g (i : I) (q : Ω) := (c i : ℂ) * ((E q : ℂ) ^ m * monomial f (k + e i) q)
    have hg (i : I) : Continuous (g i) :=
      ((Complex.continuous_ofReal.comp hE).pow m |>.mul
        (continuous_monomial f hf _)).const_mul _
    have hsum (q : Ω) : (E q : ℂ) ^ (m + 1) * monomial f k q = ∑ i, g i q := by
      rw [pow_succ]
      nth_rw 2 [he q]
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      dsimp only [g]
      rw [monomial_add]
      ring
    simp_rw [hsum]
    rw [integral_finsetSum _ fun i _ =>
      (hg i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    change 0 ≤ Complex.reLm (∑ i, ∫ q, g i q ∂μ)
    rw [map_sum]
    apply sum_nonneg
    intro i _
    change 0 ≤ (∫ q, g i q ∂μ).re
    simp only [g, integral_const_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (hc i) (ih (k + e i))

private def expPartial (t : ℝ) (N : ℕ) : ℝ :=
  ∑ m ∈ range N, t ^ m / (m.factorial : ℝ)

private theorem abs_expPartial_le (t : ℝ) (N : ℕ) :
    |expPartial t N| ≤ Real.exp |t| := by
  calc
    |expPartial t N| ≤ ∑ m ∈ range N, |t ^ m / (m.factorial : ℝ)| :=
      abs_sum_le_sum_abs _ _
    _ = expPartial |t| N := by
      simp only [expPartial, abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    _ ≤ Real.exp |t| := Real.sum_le_exp_of_nonneg (abs_nonneg _) _

private theorem tendsto_integral_expPartial (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → ℂ} {E : Ω → ℝ} (hf : Continuous f) (hE : Continuous E) :
    Tendsto (fun N => ∫ q, (expPartial (E q) N : ℂ) * f q ∂μ) atTop
      (𝓝 (∫ q, (Real.exp (E q) : ℂ) * f q ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun q => Real.exp |E q| * ‖f q‖)
    ?_ ?_ ?_ ?_
  · intro N
    exact ((Complex.continuous_ofReal.comp
      (continuous_finsetSum _ fun m _ => (hE.pow m).div_const _)).mul hf).aestronglyMeasurable
  · exact (hE.abs.rexp.mul hf.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · intro N
    exact .of_forall fun q => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_expPartial_le _ _) (norm_nonneg _)
  · refine .of_forall fun q => ?_
    have h := (NormedSpace.expSeries_div_hasSum_exp (E q)).tendsto_sum_nat
    rw [← Real.exp_eq_exp_ℝ] at h
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp h).mul_const (f q)

/-- Exponential tilting by a nonnegative linear combination of monomials preserves
nonnegative real parts of all monomial moments, when the tilt exponent is real. -/
theorem integral_exp_monomial_nonneg (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : J → Ω → ℂ) (hf : ∀ i, Continuous (f i))
    (hm : ∀ k, 0 ≤ (∫ q, monomial f k q ∂μ).re)
    (E : Ω → ℝ) (hE : Continuous E) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (e : I → J → ℕ) (he : ∀ q, (E q : ℂ) = ∑ i, (c i : ℂ) * monomial f (e i) q)
    (k : J → ℕ) :
    0 ≤ (∫ q, (Real.exp (E q) : ℂ) * monomial f k q ∂μ).re := by
  apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_integral_expPartial μ (continuous_monomial f hf k) hE))
  refine .of_forall fun N => ?_
  let g (m : ℕ) (q : Ω) := ((m.factorial : ℝ)⁻¹ : ℂ) *
    ((E q : ℂ) ^ m * monomial f k q)
  have hg (m : ℕ) : Continuous (g m) :=
    ((Complex.continuous_ofReal.comp hE).pow m |>.mul
      (continuous_monomial f hf k)).const_mul _
  have hsum (q : Ω) : (expPartial (E q) N : ℂ) * monomial f k q =
      ∑ m ∈ range N, g m q := by
    unfold expPartial
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun m _ => ?_
    simp only [g, Complex.ofReal_natCast, div_eq_mul_inv]
    ring
  change 0 ≤ (∫ q, (expPartial (E q) N : ℂ) * monomial f k q ∂μ).re
  simp_rw [hsum]
  rw [integral_finsetSum _ fun m _ =>
    (hg m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  change 0 ≤ Complex.reLm (∑ m ∈ range N, ∫ q, g m q ∂μ)
  rw [map_sum]
  apply sum_nonneg
  intro m _
  change 0 ≤ (∫ q, g m q ∂μ).re
  simp only [g, integral_const_mul, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (power_moment_nonneg μ f hf hm E hE c hc e he m k)

end

end SigmaModel.PointPositive
