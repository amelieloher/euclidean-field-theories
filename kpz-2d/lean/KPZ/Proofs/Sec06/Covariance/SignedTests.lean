module

public import KPZ.Statements.Sec06.ObservationExpansion
import KPZ.Proofs.Sec06.Futures.Variation

/-! Testing the observation expansion on bounded functions and comparing
the signed coefficients as in Steps 2 and 4 of the proof of Lemma 6.10. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.CovarianceExpansion

variable {N : ℕ}

private theorem signed_univ {σ : SignedMeasure (Fin N → Plane)} :
    weightedVariation 1 σ = σ.totalVariation univ := by
  simp [weightedVariation]

public theorem signed_test_bound (σ : SignedMeasure (Fin N → Plane))
    {f : (Fin N → Plane) → ℝ} {M V : ℝ} (hM : 0 ≤ M) (hV : 0 ≤ V)
    (hf : ∀ X, |f X| ≤ M) (hσ : weightedVariation 1 σ ≤ ENNReal.ofReal V) :
    |integrateSigned σ f| ≤ M * V := by
  apply (Futures.signedIntegral_abs_bound σ hf).trans
  apply mul_le_mul_of_nonneg_left _ hM
  rw [signed_univ] at hσ
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hσ).trans_eq (ENNReal.toReal_ofReal hV)

public theorem signed_integral_sub_test (σ : SignedMeasure (Fin N → Plane))
    {f g : (Fin N → Plane) → ℝ} {M : ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ X, |f X| ≤ M) (hgb : ∀ X, |g X| ≤ M) :
    integrateSigned σ (fun X => f X - g X) = integrateSigned σ f - integrateSigned σ g :=
  VectorMeasure.integral_sub (Futures.signedIntegrable_bounded σ hf hfb)
    (Futures.signedIntegrable_bounded σ hg hgb)

public theorem signed_integral_const_mul_test (σ : SignedMeasure (Fin N → Plane))
    (c : ℝ) {f : (Fin N → Plane) → ℝ} :
    integrateSigned σ (fun X => c * f X) = c * integrateSigned σ f :=
  VectorMeasure.integral_smul f σ (ContinuousLinearMap.mul ℝ ℝ) c

/-- An observation expansion may be evaluated on any bounded measurable periodic
test. Its remainder grows linearly in the bound for the test. -/
public theorem observation_test_expansion
    {η : Mollifier} {d v T : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height} {a : ObservationShape}
    {ν : SignedMeasure (Fin a.positions → Plane)} {A : ℕ → SignedMeasure (Fin a.positions → Plane)}
    {C u M : ℝ} {k : ℕ}
    (ho : IsObservation η d v μ P ξ T a ν)
    (hA : ExpansionError (weightedVariation 1) k C u ν A)
    (hC : 0 ≤ C) (hu : 0 ≤ u) (hM : 0 < M)
    {f : (Fin a.positions → Plane) → ℝ} (hf : Measurable f)
    (hfp : IsPeriodicTest l f) (hfb : ∀ X, |f X| ≤ M) :
    Integrable (observationSampleIntegral η d v ξ T a f) (observationInputLaw μ P) ∧
    |(∫ z, observationSampleIntegral η d v ξ T a f z ∂observationInputLaw μ P) -
      expansionPolynomial k u (fun j => integrateSigned (A j) f)| ≤ M * (C * u ^ (k + 1)) := by
  let g (X : Fin a.positions → Plane) := M⁻¹ * f X
  have hg : Measurable g := hf.const_mul _
  have hgp : IsPeriodicTest l g := fun β hβ X => by dsimp only [g]; rw [hfp β hβ X]
  have hgb (X : Fin a.positions → Plane) : |g X| ≤ 1 := by
    dsimp only [g]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hM)]
    exact (mul_le_mul_of_nonneg_left (hfb X) (inv_nonneg.mpr hM.le)).trans_eq (inv_mul_cancel₀ hM.ne')
  obtain ⟨hi, hI⟩ := ho.2 g hg hgp hgb
  have he (z : Height × (Ω × Ω)) : observationSampleIntegral η d v ξ T a f z =
      M * observationSampleIntegral η d v ξ T a g z := by
    unfold observationSampleIntegral
    dsimp only [g]
    rw [integral_const_mul]
    simp only [← mul_assoc]
    field_simp
  have he' : (∫ z, observationSampleIntegral η d v ξ T a f z ∂observationInputLaw μ P) =
      integrateSigned ν f := by
    simp_rw [he]
    rw [integral_const_mul, ← hI, signed_integral_const_mul_test, ← mul_assoc,
      mul_inv_cancel₀ hM.ne', one_mul]
  refine ⟨(hi.const_mul M).congr (ae_of_all _ fun z => (he z).symm), ?_⟩
  rw [he']
  let R := ν - expansionPolynomial k u A
  have hR : integrateSigned R f =
      integrateSigned ν f - expansionPolynomial k u (fun j => integrateSigned (A j) f) := by
    unfold R integrateSigned expansionPolynomial
    rw [VectorMeasure.integral_sub_vectorMeasure
      (Futures.signedIntegrable_bounded ν hf hfb) (Futures.signedIntegrable_bounded _ hf hfb),
      VectorMeasure.integral_finsetSum_vectorMeasure
        (fun _ _ => Futures.signedIntegrable_bounded _ hf hfb)]
    simp only [VectorMeasure.integral_smul_vectorMeasure]
  rw [← hR]
  exact signed_test_bound R hM.le (by positivity) hfb hA

end KPZ.CovarianceExpansion
