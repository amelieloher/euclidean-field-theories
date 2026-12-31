module

public import SigmaModel.Statements.Pin.Growth
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Finite row majorants for the labelwise moments in L4653–L4659 and L4677. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.PinGrowthProof

variable {Ω I E : Type*} [MeasurableSpace Ω] [Fintype I] [NormedAddCommGroup E]
  {μ : Measure Ω} {p : ℝ}

/-- The finite maximum bounds each individual moment. -/
theorem lp_le_sup (f : I → Ω → E) (i : I) :
    eLpNorm (f i) (ENNReal.ofReal p) μ ≤ pinSup μ p f :=
  Finset.le_sup (f := fun i => eLpNorm (f i) (ENNReal.ofReal p) μ) (Finset.mem_univ i)

theorem sup_ne_top {f : I → Ω → E} (hf : ∀ i, MemLp (f i) (ENNReal.ofReal p) μ) :
    pinSup μ p f ≠ ⊤ := by
  unfold pinSup
  apply ne_of_lt
  exact Finset.sup_lt_iff (by simp) |>.mpr fun i _ => (hf i).eLpNorm_lt_top

/-- Minkowski for a finite sum of nonnegative weighted norms. -/
theorem row_norm (hp : 1 ≤ p) {f : I → Ω → E}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {H : ℝ≥0∞} (h : ∀ i, eLpNorm (f i) (ENNReal.ofReal p) μ ≤ H) :
    eLpNorm (fun q => ∑ i, w i * ‖f i q‖) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (∑ i, w i) * H := by
  have he : (fun q => ∑ i, w i * ‖f i q‖) =
      ∑ i, w i • (fun q => ‖f i q‖) := by ext q; simp
  rw [he, ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), Finset.sum_mul]
  refine (eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg (hw i), eLpNorm_norm _ (hf i)]
  exact mul_le_mul_right (h i) _

/-- A signed matrix with absolute row budget B acts on any vector-valued field. -/
theorem row_action {Y : Type*} [NormedSpace ℝ E] (hp : 1 ≤ p)
    (f : I → Ω → E) (P : Y → I → ℝ) {B : ℝ} (hP : ∀ y, ∑ i, |P y i| ≤ B)
    (y : Y) :
    eLpNorm (fun q => ∑ i, P y i • f i q) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal B * pinSup μ p f := by
  have he : (fun q => ∑ i, P y i • f i q) = ∑ i, P y i • f i := by ext q; simp
  rw [he]
  refine (eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
  simp only [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs]
  calc
    _ ≤ ∑ i, ENNReal.ofReal |P y i| * pinSup μ p f :=
      Finset.sum_le_sum fun i _ => mul_le_mul_right (lp_le_sup f i) _
    _ = ENNReal.ofReal (∑ i, |P y i|) * pinSup μ p f := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _), Finset.sum_mul]
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (hP y)) _

/-- Passing from order p to p/2 for a squared length. -/
theorem norm_sq_lp (hp : 0 < p) (f : Ω → E) (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun q => ‖f q‖ ^ 2) (ENNReal.ofReal (p/2)) μ =
      eLpNorm f (ENNReal.ofReal p) μ ^ 2 := by
  have h := eLpNorm_norm_rpow (p := ENNReal.ofReal (p/2)) f hf (by norm_num : (0:ℝ) < 2)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ p/2), div_mul_cancel₀ _ (by norm_num)] at h
  simpa only [Real.rpow_two, ENNReal.rpow_two] using h

end SigmaModel.PinGrowthProof
