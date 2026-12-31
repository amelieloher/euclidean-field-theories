module

public import KPZ.Proofs.Sec06.Futures.Sampling
public import KPZ.Proofs.Sec06.Futures.Moments
public import KPZ.Proofs.Sec06.Futures.Replacement
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Conditional future readout from a measurable Markov endpoint kernel and
an integrable height weight (the proof of Lemma 6.7). -/

open MeasureTheory ProbabilityTheory Set KPZ.Trial
open scoped ENNReal

namespace KPZ.Futures

section Readout

variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

/-- Integrate a test against the sampled endpoint and then against the noise. -/
@[expose] public noncomputable def conditionalReadout (P : Measure B) (κ : Kernel (A × B) C)
    (w : A × B → ℝ) (f : C → ℝ) (a : A) : ℝ :=
  ∫ b, w (a,b) * ∫ X, f X ∂κ (a,b) ∂P

public theorem conditionalReadout_slice_measurable {I : Type*} [MeasurableSpace I]
    (P : Measure B) [IsFiniteMeasure P] (κ : Kernel (A × B) C) [IsMarkovKernel κ]
    {w : A × B → ℝ} (hw : Measurable w) {f : I × C → ℝ} (hf : Measurable f) (a : A) :
    Measurable (fun i => conditionalReadout P κ w (fun X => f (i,X)) a) := by
  have hp : Measurable (fun z : I × B => (a,z.2)) := measurable_const.prodMk measurable_snd
  let k : Kernel (I × B) C := κ.comap (fun z => (a,z.2)) hp
  let g (z : I × B) (X : C) := f (z.1,X)
  have hg : Measurable (Function.uncurry g) :=
    hf.comp (measurable_fst.fst.prodMk measurable_snd)
  have he : Measurable (fun z : I × B => ∫ X, f (z.1,X) ∂k z) :=
    (hg.stronglyMeasurable.integral_kernel_prod_right (κ := k)).measurable
  have hw' : Measurable (fun z : I × B => w (a,z.2)) := hw.comp hp
  have hh : Measurable (fun z : I × B => w (a,z.2) * ∫ X, f (z.1,X) ∂k z) :=
    hw'.mul he
  simpa only [conditionalReadout, k, Kernel.comap_apply] using
    hh.stronglyMeasurable.integral_prod_right'.measurable

private theorem innerIntegral_bound (κ : Kernel (A × B) C) [IsMarkovKernel κ]
    {f : C → ℝ} {M : ℝ} (hM : ∀ X, |f X| ≤ M) (z : A × B) :
    |∫ X, f X ∂κ z| ≤ M := by
  have hh := norm_integral_le_of_norm_le_const (μ := κ z)
    (ae_of_all _ fun X => (Real.norm_eq_abs _).trans_le (hM X))
  rwa [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] at hh

private theorem weightedInner_integrable (P : Measure B)
    (κ : Kernel (A × B) C) [IsMarkovKernel κ] {w : A × B → ℝ} {a : A}
    (hi : Integrable (fun b => w (a,b)) P)
    {f : C → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ X, |f X| ≤ M) :
    Integrable (fun b => w (a,b) * ∫ X, f X ∂κ (a,b)) P := by
  have hm : Measurable (fun b => ∫ X, f X ∂κ (a,b)) :=
    (hf.stronglyMeasurable.integral_kernel (κ := κ)).measurable.comp
      ((measurable_const (a := a)).prodMk measurable_id)
  apply (hi.abs.const_mul M).mono' (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable)
  filter_upwards with b
  rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_left (innerIntegral_bound κ hM _) (abs_nonneg _)

public theorem conditionalReadout_abs (P : Measure B)
    (κ : Kernel (A × B) C) [IsMarkovKernel κ] {w : A × B → ℝ} {a : A}
    (hi : Integrable (fun b => w (a,b)) P)
    {f : C → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ X, |f X| ≤ M) :
    |conditionalReadout P κ w f a| ≤ M * ∫ b, |w (a,b)| ∂P := by
  unfold conditionalReadout
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul]
  apply integral_mono_ae (weightedInner_integrable P κ hi hf hM).abs (hi.abs.const_mul M)
  filter_upwards with b
  rw [abs_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_left (innerIntegral_bound κ hM _) (abs_nonneg _)

public theorem conditionalReadout_smul (P : Measure B) (κ : Kernel (A × B) C)
    (w : A × B → ℝ) (f : C → ℝ) (a : A) (M : ℝ) :
    conditionalReadout P κ w (fun x => M * f x) a = M * conditionalReadout P κ w f a := by
  unfold conditionalReadout
  simp_rw [integral_const_mul, mul_left_comm (w _) M]
  exact integral_const_mul _ _

public theorem conditionalReadout_sub (P : Measure B) (κ : Kernel (A × B) C) [IsMarkovKernel κ]
    {w : A × B → ℝ} {a : A} (hi : Integrable (fun b => w (a,b)) P)
    {f g : C → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M N : ℝ} (hM : ∀ X, |f X| ≤ M) (hN : ∀ X, |g X| ≤ N) :
    conditionalReadout P κ w (fun x => f x - g x) a =
      conditionalReadout P κ w f a - conditionalReadout P κ w g a := by
  unfold conditionalReadout
  simp_rw [integral_sub (Trial.integrable_bounded hf hM) (Trial.integrable_bounded hg hN), mul_sub]
  exact integral_sub (weightedInner_integrable P κ hi hf hM) (weightedInner_integrable P κ hi hg hN)

end Readout

end KPZ.Futures
