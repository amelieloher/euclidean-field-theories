module

public import KPZ.Proofs.Sec05.ContactSquare.Integrability
import KPZ.Proofs.Sec05.ContactSquare.Annealed
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Averaging the deterministic contact bound

The incoming factor is integrated against the mixture of product measures.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace KPZ.ContactSquare

public theorem abs_integral_random_product_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Ω → Measure Plane)
    [∀ ω, IsProbabilityMeasure (A ω)] (hA : Measurable A)
    {n : ℕ} (f : (Fin n → Plane) → ℝ) (hf : Measurable f)
    {M : ℝ} (hM : ∀ X, |f X| ≤ M)
    (w : (Fin n → Plane) → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ X, |f X| ≤ c * w X)
    {J : ℝ≥0∞} (hJ : J ≠ ⊤)
    (hW : (∫⁻ X, ENNReal.ofReal (w X)
      ∂(P.bind fun ω => Measure.pi fun _ : Fin n => A ω)) ≤ J) :
    |∫ ω, ∫ X, f X ∂Measure.pi (fun _ : Fin n => A ω) ∂P| ≤ c * J.toReal := by
  let μ (ω : Ω) := Measure.pi (fun _ : Fin n => A ω)
  let Q (ω : Ω) := ∫ X, f X ∂μ ω
  have hQi : Integrable Q P :=
    integrable_random_product_test P A hA (ae_of_all _ fun _ => inferInstance) f hf hM
  have hinner (ω : Ω) :
      ENNReal.ofReal |Q ω| ≤ ∫⁻ X, ENNReal.ofReal |f X| ∂μ ω := by
    let : IsProbabilityMeasure (μ ω) := by change IsProbabilityMeasure (Measure.pi _); infer_instance
    have hi : Integrable f (μ ω) := Integrable.of_bound hf.aestronglyMeasurable M
      (ae_of_all _ fun X => by simpa only [Real.norm_eq_abs] using hM X)
    rw [← ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ fun _ => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs (f := f))
  have hQ : ENNReal.ofReal |∫ ω, Q ω ∂P| ≤ ENNReal.ofReal c * J := calc
    _ ≤ ENNReal.ofReal (∫ ω, |Q ω| ∂P) :=
      ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs (f := Q))
    _ = ∫⁻ ω, ENNReal.ofReal |Q ω| ∂P :=
      ofReal_integral_eq_lintegral_ofReal hQi.abs (ae_of_all _ fun _ => abs_nonneg _)
    _ ≤ ∫⁻ ω, ∫⁻ X, ENNReal.ofReal |f X| ∂μ ω ∂P := lintegral_mono hinner
    _ = ∫⁻ X, ENNReal.ofReal |f X| ∂(P.bind μ) :=
      (Measure.lintegral_bind (measurable_probability_pi A hA n).aemeasurable
        (continuous_abs.measurable.comp hf).ennreal_ofReal.aemeasurable).symm
    _ ≤ ∫⁻ X, ENNReal.ofReal c * ENNReal.ofReal (w X) ∂(P.bind μ) := by
      apply lintegral_mono
      intro X
      change ENNReal.ofReal |f X| ≤ ENNReal.ofReal c * ENNReal.ofReal (w X)
      rw [← ENNReal.ofReal_mul hc]
      exact ENNReal.ofReal_le_ofReal (hb X)
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right hW _
  have htop : ENNReal.ofReal c * J ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc,
    ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.toReal_mono htop hQ

end KPZ.ContactSquare
