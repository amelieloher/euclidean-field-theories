module

public import Phi44.Proofs.S12.Average.Variance
public import Phi44.Proofs.S12.Average.ScoreBound
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# Complex scores in finite rows

The observation score is real. Apply the row covariance estimate to the
real and imaginary parts of the observable in Step 3 (paper line 4254).
-/

open Filter MeasureTheory ProbabilityTheory

namespace Phi44.Proofs.Average

private theorem score_integral_re {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℂ} {B : Ω → ℝ}
    (hF : MemLp F 2 μ) (hB : MemLp B 2 μ) :
    let D : ℂ := ∫ x, (B x - ∫ y, B y ∂μ) • F x ∂μ
    D.re = covariance (fun x => (F x).re) B μ ∧ D.im = covariance (fun x => (F x).im) B μ := by
  intro D
  let A (x : Ω) := B x - ∫ y, B y ∂μ
  have hA : MemLp A 2 μ := hB.sub (memLp_const _)
  have hc : MemLp (fun x => (A x : ℂ)) 2 μ := Complex.ofRealCLM.comp_memLp' hA
  have hi : Integrable (fun x => A x • F x) μ := hc.integrable_mul hF
  have hAc (m : ℝ) : ∫ x, A x * m ∂μ = 0 := by
    rw [integral_mul_const, integral_sub (hB.integrable (by norm_num)) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self, zero_mul]
  have hreal (u : Ω → ℝ) (hu : MemLp u 2 μ) :
      ∫ x, A x * u x ∂μ = covariance u B μ := by
    rw [covariance_comm]
    unfold covariance
    change _ = ∫ x, A x * (u x - ∫ y, u y ∂μ) ∂μ
    simp_rw [mul_sub]
    have hi : Integrable (fun x => A x * u x) μ := hA.integrable_mul hu
    rw [integral_sub hi ((hA.integrable (by norm_num)).mul_const _),
      hAc, sub_zero]
  constructor
  · have hh := Complex.reCLM.integral_comp_comm hi
    change (∫ x, (A x • F x).re ∂μ) = D.re at hh
    rw [← hh]
    simpa only [Complex.smul_re, smul_eq_mul] using hreal (fun x => (F x).re) hF.re
  · have hh := Complex.imCLM.integral_comp_comm hi
    change (∫ x, (A x • F x).im ∂μ) = D.im at hh
    rw [← hh]
    simpa only [Complex.smul_im, smul_eq_mul] using hreal (fun x => (F x).im) hF.im

private theorem variance_complex_parts {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → ℂ} (hF : MemLp F 2 μ) :
    varianceC μ F = variance (fun x => (F x).re) μ + variance (fun x => (F x).im) μ := by
  have er : (∫ x, (F x).re ∂μ) = (∫ x, F x ∂μ).re :=
    integral_re (hF.integrable (by norm_num))
  have ei : (∫ x, (F x).im ∂μ) = (∫ x, F x ∂μ).im :=
    integral_im (hF.integrable (by norm_num))
  have hre : MemLp (fun x => (F x).re) 2 μ := hF.re
  have him : MemLp (fun x => (F x).im) 2 μ := hF.im
  have hri : Integrable (fun x => (F x).re ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hre.integrable_norm_pow (p := 2) (by decide)
  have hii : Integrable (fun x => (F x).im ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using him.integrable_norm_pow (p := 2) (by decide)
  rw [varianceC_eq _ hF, variance_eq_sub hre, variance_eq_sub him]
  change _ = (∫ x, (F x).re ^ 2 ∂μ) - (∫ x, (F x).re ∂μ) ^ 2 +
    ((∫ x, (F x).im ^ 2 ∂μ) - (∫ x, (F x).im ∂μ) ^ 2)
  rw [er, ei]
  simp only [Complex.sq_norm, Complex.normSq_apply, ← sq]
  rw [integral_add hri hii]
  ring

/-- A directional variance bound implies the same bound for the full
complex covariance row, with the complex variance of the observable. -/
public theorem complex_score_row_sq_le {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → ℂ} (hF : MemLp F 2 μ)
    (B : Ω → V → ℝ) (hB : ∀ i, MemLp (fun x => B x i) 2 μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hVar : ∀ e : V → ℝ, variance (fun x => ∑ i, e i * B x i) μ ≤ C * ∑ i, e i ^ 2) :
    ∑ i, ‖∫ x, (B x i - ∫ y, B y i ∂μ) • F x ∂μ‖ ^ 2 ≤ C * varianceC μ F := by
  have hp (i : V) := score_integral_re hF (hB i)
  have hre : MemLp (fun x => (F x).re) 2 μ := hF.re
  have him : MemLp (fun x => (F x).im) 2 μ := hF.im
  have hRe := covariance_row_sq_le hre B hB C hC hVar
  have hIm := covariance_row_sq_le him B hB C hC hVar
  simp only [Complex.sq_norm, Complex.normSq_apply, ← sq, (hp _).1, (hp _).2, Finset.sum_add_distrib]
  rw [variance_complex_parts hF, mul_add]
  exact add_le_add hRe hIm

end Phi44.Proofs.Average
