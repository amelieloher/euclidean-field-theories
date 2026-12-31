module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import SigmaModel.Proofs.Euclid.Cumulants.ProductBounds

/-!
# Moment bounds for `ScaledRemainder` (P2:L2714–2716)

A function has a moment bound at the exponent `q` if it is measurable and its `q` norm is at most
`M`. Sums, powers and products, under a probability measure.
-/

public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.ScaledRemainder

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ} {q r : ℝ≥0∞} {M N : ℝ}

/-- `f` is measurable and its `q` norm is at most `M`. -/
structure Mom (μ : Measure Ω) (q : ℝ≥0∞) (f : Ω → ℝ) (M : ℝ) : Prop where
  meas : AEStronglyMeasurable f μ
  nonneg : 0 ≤ M
  le : eLpNorm f q μ ≤ ENNReal.ofReal M

theorem Mom.memLp (h : Mom μ q f M) : MemLp f q μ :=
  h.le.trans_lt ENNReal.ofReal_lt_top

theorem Mom.toReal_le (h : Mom μ q f M) : (eLpNorm f q μ).toReal ≤ M :=
  ENNReal.toReal_le_of_le_ofReal h.nonneg h.le

theorem Mom.mono_const (h : Mom μ q f M) (hMN : M ≤ N) : Mom μ q f N :=
  ⟨h.meas, h.nonneg.trans hMN, h.le.trans (ENNReal.ofReal_le_ofReal hMN)⟩

theorem Mom.mono_exp [IsProbabilityMeasure μ] (h : Mom μ q f M) (hr : r ≤ q) : Mom μ r f M :=
  ⟨h.meas, h.nonneg, (eLpNorm_le_eLpNorm_of_exponent_le hr).trans h.le⟩

theorem mom_of_memLp (h : MemLp f q μ) (hM : (eLpNorm f q μ).toReal ≤ M) : Mom μ q f M :=
  ⟨h.aestronglyMeasurable, ENNReal.toReal_nonneg.trans hM, by
    rw [← ENNReal.ofReal_toReal h.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal hM⟩

theorem mom_const [IsProbabilityMeasure μ] (hq : q ≠ 0) (c : ℝ) : Mom μ q (fun _ => c) |c| := by
  refine ⟨aestronglyMeasurable_const, abs_nonneg _, ?_⟩
  rw [eLpNorm_const c hq (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow,
    mul_one, Real.enorm_eq_ofReal_abs]

theorem Mom.add (hf : Mom μ q f M) (hg : Mom μ q g N) (hq : 1 ≤ q) :
    Mom μ q (fun x => f x + g x) (M + N) := by
  refine ⟨hf.meas.add hg.meas, add_nonneg hf.nonneg hg.nonneg, ?_⟩
  rw [ENNReal.ofReal_add hf.nonneg hg.nonneg]
  exact (eLpNorm_add_le hq).trans (add_le_add hf.le hg.le)

theorem Mom.const_mul (hf : Mom μ q f M) (c : ℝ) : Mom μ q (fun x => c * f x) (|c| * M) := by
  refine ⟨hf.meas.const_mul c, mul_nonneg (abs_nonneg _) hf.nonneg, ?_⟩
  have h : (fun x => c * f x) = c • f := rfl
  rw [h, eLpNorm_const_smul, ENNReal.ofReal_mul (abs_nonneg _), Real.enorm_eq_ofReal_abs]
  exact mul_le_mul_right hf.le _

theorem mom_sum [IsProbabilityMeasure μ] (hq : 1 ≤ q) {ι : Type*} (s : Finset ι)
    {f : ι → Ω → ℝ} {M : ι → ℝ} (h : ∀ i ∈ s, Mom μ q (f i) (M i)) :
    Mom μ q (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using mom_const (μ := μ) (zero_lt_one.trans_le hq).ne' 0
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj)) hq

theorem Mom.of_abs_le (hg : Mom μ q g M) (hf : AEStronglyMeasurable f μ)
    (h : ∀ x, |f x| ≤ g x) : Mom μ q f M :=
  ⟨hf, hg.nonneg, (eLpNorm_mono_real hf fun x => (Real.norm_eq_abs _).trans_le (h x)).trans
    hg.le⟩

theorem Mom.abs (hf : Mom μ q f M) : Mom μ q (fun x => |f x|) M := by
  refine ⟨by simpa only [Real.norm_eq_abs] using hf.meas.norm, hf.nonneg, ?_⟩
  have h : (fun x => |f x|) = fun x => ‖f x‖ := rfl
  rw [h, eLpNorm_norm _ hf.meas]
  exact hf.le

/-- Hölder for a product of factors at a common exponent. -/
theorem mom_prod [IsProbabilityMeasure μ] {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    {M : ι → ℝ} (h : ∀ i ∈ s, Mom μ q (f i) (M i)) (hr : (s.card : ℝ≥0∞) * r ≤ q) :
    Mom μ r (fun x => ∏ i ∈ s, f i x) (∏ i ∈ s, M i) := by
  have hm : AEStronglyMeasurable (fun x => ∏ i ∈ s, f i x) μ :=
    Finset.aestronglyMeasurable_fun_prod s fun i hi => (h i hi).meas
  refine ⟨hm, prod_nonneg fun i hi => (h i hi).nonneg, ?_⟩
  have he : r ≤ (s.card • q⁻¹)⁻¹ := by
    rw [ENNReal.le_inv_iff_mul_le, nsmul_eq_mul, ← mul_assoc, mul_comm r]
    exact (mul_le_mul_left hr _).trans (ENNReal.mul_inv_le_one _)
  refine (eLpNorm_le_eLpNorm_of_exponent_le he).trans
    ((EuclidCumulants.product_eLpNorm s f q fun i hi => (h i hi).memLp).trans ?_)
  rw [ENNReal.ofReal_prod_of_nonneg fun i hi => (h i hi).nonneg]
  exact Finset.prod_le_prod fun i hi => (h i hi).le

theorem Mom.pow [IsProbabilityMeasure μ] (hf : Mom μ q f M) (n : ℕ)
    (hr : (n : ℝ≥0∞) * r ≤ q) : Mom μ r (fun x => f x ^ n) (M ^ n) := by
  simpa only [prod_const, card_range] using
    mom_prod (μ := μ) (range n) (f := fun _ => f) (M := fun _ => M) (fun _ _ => hf)
      (by rwa [card_range])

theorem Mom.mul [IsProbabilityMeasure μ] (hf : Mom μ q f M) (hg : Mom μ q g N)
    (hr : 2 * r ≤ q) : Mom μ r (fun x => f x * g x) (M * N) := by
  have h := mom_prod (μ := μ) (univ : Finset (Fin 2)) (f := ![f, g]) (M := ![M, N]) (q := q)
    (r := r) (fun i _ => by fin_cases i <;> assumption) (by simpa using hr)
  simpa [Fin.prod_univ_two] using h

end SigmaModel.ScaledRemainder
