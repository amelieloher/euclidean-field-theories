module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Exponential

/-!
# Normalized density comparison, P2:L2180

Two-sided exponential comparison of nonnegative weights gives a linear bound
for the difference of expectations of bounded tests.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.HistoryLocalAgreement

private theorem abs_sub_le_of_exp_le {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hε : 0 ≤ ε) (hab : a ≤ Real.exp ε * b) (hba : b ≤ Real.exp ε * a) :
    |a - b| ≤ ε * (a + b) := by
  have one_way {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ Real.exp ε * y) :
      x - y ≤ ε * (x + y) := by
    have he : Real.exp (-ε) * x ≤ y := by
      calc
        _ ≤ Real.exp (-ε) * (Real.exp ε * y) :=
          mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
        _ = y := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hlin := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-ε)) hx
    have hy' := mul_nonneg hε hy
    linarith
  exact abs_le.mpr ⟨by linarith [one_way hb ha hba], one_way ha hb hab⟩

section
variable {T V : Type*} [MeasurableSpace T] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {μ : Measure T} {w w' : T → ℝ}

/-- Integrating a test against the density given by a nonnegative real function. -/
theorem integral_realDensity (hw : Measurable w) (hn : ∀ x, 0 ≤ w x) (F : T → V) :
    (∫ x, F x ∂μ.withDensity (fun x => ENNReal.ofReal (w x))) = ∫ x, w x • F x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _)]

/-- Distance between expectations under multiplicatively comparable normalized weights. -/
theorem norm_mean_sub_le_of_exp_le
    (hw : Measurable w) (hw' : Measurable w')
    (hi : Integrable w μ) (hi' : Integrable w' μ)
    (hn : ∀ x, 0 ≤ w x) (hn' : ∀ x, 0 ≤ w' x)
    (hZ : 0 < ∫ x, w x ∂μ) (hZ' : 0 < ∫ x, w' x ∂μ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcomp : ∀ x, w x ≤ Real.exp ε * w' x ∧ w' x ≤ Real.exp ε * w x)
    {F : T → V} (hF : AEStronglyMeasurable F μ) (hbound : ∀ x, ‖F x‖ ≤ 1) :
    ‖(∫ x, F x ∂μ.withDensity (fun x => ENNReal.ofReal (w x / ∫ y, w y ∂μ))) -
      ∫ x, F x ∂μ.withDensity (fun x => ENNReal.ofReal (w' x / ∫ y, w' y ∂μ))‖ ≤ 4 * ε := by
  let Z := ∫ x, w x ∂μ
  let Z' := ∫ x, w' x ∂μ
  let f x := w x / Z
  let f' x := w' x / Z'
  have hfn x : 0 ≤ f x := div_nonneg (hn x) hZ.le
  have hfn' x : 0 ≤ f' x := div_nonneg (hn' x) hZ'.le
  have hf := hi.div_const Z
  have hf' := hi'.div_const Z'
  have hfi : (∫ x, f x ∂μ) = 1 := by simp [f, integral_div, Z, hZ.ne']
  have hfi' : (∫ x, f' x ∂μ) = 1 := by simp [f', integral_div, Z', hZ'.ne']
  have hZc : Z ≤ Real.exp ε * Z' := by
    rw [← integral_const_mul]
    exact integral_mono hi (hi'.const_mul _) (fun x => (hcomp x).1)
  have hZc' : Z' ≤ Real.exp ε * Z := by
    rw [← integral_const_mul]
    exact integral_mono hi' (hi.const_mul _) (fun x => (hcomp x).2)
  have hscaled {a b U W : ℝ} (hU : 0 < U) (hW : 0 < W) (hb : 0 ≤ b)
      (hab : a ≤ Real.exp ε * b) (hWU : W ≤ Real.exp ε * U) :
      a / U ≤ Real.exp (2 * ε) * (b / W) := by
    rw [div_le_iff₀ hU, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hW, two_mul, Real.exp_add]
    calc
      a * W ≤ (Real.exp ε * b) * W := mul_le_mul_of_nonneg_right hab hW.le
      _ ≤ (Real.exp ε * b) * (Real.exp ε * U) :=
        mul_le_mul_of_nonneg_left hWU (by positivity)
      _ = _ := by ring
  have hdiff (x : T) : |f x - f' x| ≤ (2 * ε) * (f x + f' x) :=
    abs_sub_le_of_exp_le (hfn x) (hfn' x) (by positivity)
      (hscaled hZ hZ' (hn' x) (hcomp x).1 hZc')
      (hscaled hZ' hZ (hn x) (hcomp x).2 hZc)
  rw [integral_realDensity (hw.div_const Z) hfn,
    integral_realDensity (hw'.div_const Z') hfn']
  have htest {u : T → ℝ} (hu : Measurable u) (hui : Integrable u μ)
      (hun : ∀ x, 0 ≤ u x) : Integrable (fun x => u x • F x) μ :=
    hui.mono' (hu.aestronglyMeasurable.smul hF) (ae_of_all _ fun x => by
      rw [norm_smul, Real.norm_of_nonneg (hun x)]
      exact mul_le_of_le_one_right (hun x) (hbound x))
  have h1 := htest (hw.div_const Z) hf hfn
  have h2 := htest (hw'.div_const Z') hf' hfn'
  rw [← integral_sub h1 h2]
  calc
    _ ≤ ∫ x, ‖f x • F x - f' x • F x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (2 * ε) * (f x + f' x) ∂μ := by
      refine integral_mono (h1.sub h2).norm ((hf.add hf').const_mul _) fun x => ?_
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hbound x)).trans (hdiff x)
    _ = 4 * ε := by rw [integral_const_mul, integral_add hf hf', hfi, hfi']; ring

end
end SigmaModel.HistoryLocalAgreement
