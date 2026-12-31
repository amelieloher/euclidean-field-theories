module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Free energy on the particle space

The free part of the resolvent form in Step 3 of the proof of Lemma 8.4.
-/

open MeasureTheory

namespace KPZ

private theorem moments_integral_directional_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) (v : E) :
    (∫ x, fderiv ℝ f x v ∂μ) = 0 := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfc hf (by simp)
  have he := LipschitzWith.integral_lineDeriv_mul_eq (μ := μ)
    (LipschitzWith.const (1 : ℝ)) hC hfc (-v)
  have hdf (x : E) := (hf.differentiable (by simp) x).lineDeriv_eq_fderiv (v := v)
  have hconst (x : E) : lineDeriv ℝ (fun _ : E => (1 : ℝ)) x (-v) = 0 := by
    rw [(differentiableAt_const (c := (1 : ℝ))).lineDeriv_eq_fderiv]
    simp
  simpa only [hconst, zero_mul, integral_zero, neg_neg, hdf, mul_one] using he.symm

private theorem moments_directional_contDiff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (v : E) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ f x v) :=
  (hf.contDiff_fderiv_apply (m := (⊤ : ℕ∞)) (by simp)).comp
    (contDiff_id.prodMk (contDiff_const (c := v)))

public theorem moments_integral_directional_mul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f g : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (v : E) :
    (∫ x, fderiv ℝ f x v * g x ∂μ) = -(∫ x, f x * fderiv ℝ g x v ∂μ) := by
  have he := moments_integral_directional_eq_zero (μ := μ) (hf.mul hg)
    (f := fun x => f x * g x) hfc.mul_right v
  have hd (x : E) :
      fderiv ℝ (fun x => f x * g x) x v =
        fderiv ℝ f x v * g x + f x * fderiv ℝ g x v := by
    change fderiv ℝ (f * g) x v = _
    rw [fderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  simp_rw [hd] at he
  rw [integral_add] at he
  · linarith only [he]
  · exact ((moments_directional_contDiff hf v).continuous.mul hg.continuous).integrable_of_hasCompactSupport (hfc.fderiv_apply ℝ v).mul_right
  · exact (hf.continuous.mul (moments_directional_contDiff hg v).continuous).integrable_of_hasCompactSupport hfc.mul_right

private theorem moments_integral_second_directional_mul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) (v : E) :
    (∫ x, fderiv ℝ (fun y => fderiv ℝ f y v) x v * f x ∂μ) =
      -(∫ x, (fderiv ℝ f x v) ^ 2 ∂μ) := by
  simpa only [pow_two] using moments_integral_directional_mul
    (moments_directional_contDiff hf v) (hfc.fderiv_apply ℝ v) hf v (μ := μ)

/-- Repeated differentiation along the finitely many coordinate vectors. -/
@[expose] public noncomputable def moments_coordinateLaplacian {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
    (b : ι → E) (f : E → ℝ) (x : E) : ℝ :=
  ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (b i)) x (b i)

public theorem moments_free_energy {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] (b : ι → E) {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) (lam : ℝ) :
    (∫ x, (lam * f x - moments_coordinateLaplacian b f x / 2) * f x ∂μ) =
      lam * (∫ x, f x ^ 2 ∂μ) + (∫ x, ∑ i, (fderiv ℝ f x (b i)) ^ 2 ∂μ) / 2 := by
  let D (i : ι) (x : E) := fderiv ℝ f x (b i)
  let D₂ (i : ι) (x : E) := fderiv ℝ (D i) x (b i)
  have hc (i : ι) : ContDiff ℝ (⊤ : ℕ∞) (D i) :=
    (hf.contDiff_fderiv_apply (m := (⊤ : ℕ∞)) (by simp)).comp
      (contDiff_id.prodMk (contDiff_const (c := b i)))
  have hcs (i : ι) : HasCompactSupport (D i) := hfc.fderiv_apply ℝ _
  have hc₂ (i : ι) : Continuous (D₂ i) :=
    ((hc i).contDiff_fderiv_apply (m := (⊤ : ℕ∞)) (by simp)).continuous.comp
      (continuous_id.prodMk (continuous_const (y := b i)))
  have hi (i : ι) : Integrable (fun x => D₂ i x * f x) μ :=
    ((hc₂ i).mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left
  have hi' (i : ι) : Integrable (fun x => (D i x) ^ 2) μ :=
    ((hc i).continuous.pow 2).integrable_of_hasCompactSupport (by
      simpa only [pow_two] using (hcs i).mul_right (f' := D i))
  have hs : Integrable (fun x => f x ^ 2) μ :=
    (hf.continuous.pow 2).integrable_of_hasCompactSupport (by
      simpa only [pow_two] using hfc.mul_right (f' := f))
  have hsum : Integrable (fun x => ∑ i, D₂ i x * f x) μ :=
    integrable_finsetSum _ (fun i _ => hi i)
  simp_rw [moments_coordinateLaplacian, sub_mul, div_mul_eq_mul_div, Finset.sum_mul]
  change (∫ x, lam * f x * f x - (∑ i, D₂ i x * f x) / 2 ∂μ) =
    lam * (∫ x, f x ^ 2 ∂μ) + (∫ x, ∑ i, (D i x) ^ 2 ∂μ) / 2
  simp_rw [mul_assoc, ← pow_two]
  rw [integral_sub (hs.const_mul lam) (hsum.div_const _), integral_const_mul, integral_div,
    integral_finsetSum _ (fun i _ => hi i), integral_finsetSum _ (fun i _ => hi' i)]
  have he (i : ι) : (∫ x, D₂ i x * f x ∂μ) = -(∫ x, (D i x) ^ 2 ∂μ) :=
    moments_integral_second_directional_mul hf hfc (b i)
  simp_rw [he, Finset.sum_neg_distrib, neg_div, sub_neg_eq_add]

end KPZ
