module

public import SigmaModel.Proofs.Spin.Rough.Moments
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Combining the score residual with an exceptional event at L4064–L4068. -/

public section

open MeasureTheory
open scoped ENNReal NNReal
namespace SigmaModel.LiftErrorApproxProof

/-- A bounded coefficient multiplies a scalar Lp test with its uniform norm. -/
theorem eLpNorm_weighted_sum {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} (hp : 1 ≤ p) (S : Finset I)
    (u f : I → Ω → ℝ) {A B : ℝ} (hA : 0 ≤ A)
    (hu : ∀ i ∈ S, Measurable (u i)) (hf : ∀ i ∈ S, Measurable (f i))
    (hAB : ∀ i ∈ S, ∀ q, |u i q| ≤ A)
    (hF : ∀ i ∈ S, eLpNorm (f i) p μ ≤ ENNReal.ofReal B) :
    eLpNorm (fun q => ∑ i ∈ S, u i q * f i q) p μ ≤
      ENNReal.ofReal ((S.card : ℝ)*A*B) := by
  have h (i : I) (hi : i ∈ S) :
      eLpNorm (fun q => u i q * f i q) p μ ≤ ENNReal.ofReal (A*B) := by
    calc
      _ ≤ eLpNorm (fun q => A * f i q) p μ := by
        apply eLpNorm_mono ((hu i hi).mul (hf i hi)).aestronglyMeasurable
        intro q
        change ‖u i q * f i q‖ ≤ ‖A * f i q‖
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hA]
        exact mul_le_mul_of_nonneg_right (hAB i hi q) (abs_nonneg _)
      _ = ENNReal.ofReal A * eLpNorm (f i) p μ := by
        rw [show (fun q => A * f i q) = A • f i from rfl, eLpNorm_const_smul,
          Real.enorm_eq_ofReal hA]
      _ ≤ ENNReal.ofReal (A*B) := by rw [ENNReal.ofReal_mul hA]; gcongr; exact hF i hi
  calc
    _ ≤ ∑ i ∈ S, eLpNorm (fun q => u i q * f i q) p μ := by
      rw [show (fun q => ∑ i ∈ S, u i q * f i q) =
          ∑ i ∈ S, fun q => u i q * f i q by ext q; simp]
      exact eLpNorm_sum_le (μ := μ) (f := fun i q => u i q * f i q) (s := S) hp
    _ ≤ ∑ _ ∈ S, ENNReal.ofReal (A*B) := Finset.sum_le_sum h
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]

/-- On the good event the residual is the sum of a score error and a uniformly
small approximation error. On its complement the actual residual has a polynomial bound. -/
theorem error_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℝ≥0} (hp : 1 ≤ p) {r f : Ω → ℝ} (hr : Measurable r) (hf : Measurable f)
    {good : Set Ω} (hg : MeasurableSet good) {A B Q R : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hgood : ∀ q ∈ good, |r q - f q| ≤ A) (hbad : ∀ q ∉ good, |r q| ≤ B)
    (hprob : μ goodᶜ ≤ ENNReal.ofReal Q) (hnorm : eLpNorm f p μ ≤ ENNReal.ofReal R) :
    eLpNorm r p μ ≤ ENNReal.ofReal (R+A+B*Q^(1/(p:ℝ))) := by
  let v := good.indicator f
  have hv : Measurable v := hf.indicator hg
  have hvnorm : eLpNorm v p μ ≤ eLpNorm f p μ := by
    apply eLpNorm_mono hv.aestronglyMeasurable
    intro q
    by_cases hq : q ∈ good <;> simp [v,hq]
  have he := SpinRough.norm_le_on_good hp (hr.sub hv).stronglyMeasurable hg hA hB hQ
    (f := r-v) (fun q hq => by simpa [v,hq] using hgood q hq)
    (fun q hq => by simpa [v,hq] using hbad q hq) hprob
  calc
    _ = eLpNorm (v+(r-v)) p μ := by congr 1; ext q; simp
    _ ≤ eLpNorm v p μ + eLpNorm (r-v) p μ :=
      eLpNorm_add_le (by exact_mod_cast hp)
    _ ≤ ENNReal.ofReal R + ENNReal.ofReal (A+B*Q^(1/(p:ℝ))) :=
      add_le_add (hvnorm.trans hnorm) he
    _ = _ := by rw [← ENNReal.ofReal_add hR (by positivity)]; congr 1; ring

end SigmaModel.LiftErrorApproxProof
