module

public import Phi44.Proofs.P1.OU.ItoTorus
public import Phi44.Proofs.P1.OU.PiecewiseItoCharacteristic
public import Phi44.Proofs.P1.OU.SlowBracketEnvelope

/-!
# The Itô bracket of a smooth torus observable

The coordinate Brownian derivative of the real part of a smooth
observable is √2 times the real part of its field derivative.
This identifies the bracket of paper line 4997 and transfers the
integrable slow-gradient envelope to the Euclidean Wiener formulation.
-/

open Filter MeasureTheory Set

namespace Phi44.Proofs

open TorusRev

variable {L : ℕ} [NeZero L]

private noncomputable def ou_field_coordinates :
    (ℝ × TorusE L) →L[ℝ] (ℝ × TorusField L) :=
  (ContinuousLinearMap.fst ℝ ℝ (TorusE L)).prod
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : TorusSite L => ℝ)).toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ ℝ (TorusE L)))

/-- The real observable on the time-augmented Euclidean torus field. -/
@[expose] public noncomputable def ouRealTorusObservable (f : ℝ × TorusField L → ℂ) :
    ℝ × TorusE L → ℝ :=
  fun p => (f (p.1, WithLp.ofLp p.2)).re

/-- Smoothness is preserved by the real-part projection and the Euclidean
change of field coordinates. -/
public theorem ou_real_torus_observable_contDiff {n : WithTop ℕ∞} {f : ℝ × TorusField L → ℂ}
    (hf : ContDiff ℝ n f) : ContDiff ℝ n (ouRealTorusObservable f) :=
  Complex.reCLM.contDiff.comp (hf.comp (ou_field_coordinates (L := L)).contDiff)

/-- The noise vector uses the spatial derivatives only, and the factor
√2 comes from the Langevin noise normalization. -/
public theorem ou_torus_noise_vector_sq {f : ℝ × TorusField L → ℂ}
    (hf : Differentiable ℝ f) (t : ℝ) (x : TorusE L) :
    ‖ouItoNoiseVector ouTorusItoNoise (ouRealTorusObservable f) (t, x)‖ ^ 2 =
      2 * ∑ i, (partialAt (fun z => f (t, z)) i (WithLp.ofLp x)).re ^ 2 := by
  let C := ou_field_coordinates (L := L)
  let y := WithLp.ofLp x
  have hF : HasFDerivAt (ouRealTorusObservable f)
      (Complex.reCLM.comp ((fderiv ℝ f (t, y)).comp C)) (t, x) :=
    Complex.reCLM.hasFDerivAt.comp (t, x) ((hf (t, y)).hasFDerivAt.comp (t, x) C.hasFDerivAt)
  have hSpatial : HasFDerivAt (fun z => f (t, z))
      ((fderiv ℝ f (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ (TorusField L))) y :=
    (hf (t, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)
  have hNoise (i : TorusSite L) :
      C (ouTorusItoNoise (EuclideanSpace.basisFun (TorusSite L) ℝ i)) =
        √2 • (0, (Pi.single i (1 : ℝ) : TorusField L)) := by
    rw [EuclideanSpace.basisFun_apply]
    apply Prod.ext
    · simp [C, ou_field_coordinates, ouTorusItoNoise]
    · funext j
      change √2 * (EuclideanSpace.single i (1 : ℝ)) j = √2 * ((Pi.single i (1 : ℝ) : TorusField L)) j
      rw [PiLp.single_apply, Pi.single_apply]
  have he (i : TorusSite L) :
      fderiv ℝ (ouRealTorusObservable f) (t, x)
        (ouTorusItoNoise (EuclideanSpace.basisFun (TorusSite L) ℝ i)) =
          √2 * (partialAt (fun z => f (t, z)) i y).re := by
    rw [hF.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hNoise, map_smul,
      Complex.reCLM_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, partialAt, hSpatial.fderiv, ContinuousLinearMap.comp_apply]
    rfl
  rw [ouItoNoiseVector, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (fderiv ℝ (ouRealTorusObservable f) (t, x)
    (ouTorusItoNoise (EuclideanSpace.basisFun (TorusSite L) ℝ i))) ^ 2 = _
  rw [he, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- A weak gradient formula almost everywhere in the Gibbs law supplies
the integrable envelope needed by the joined torus Itô estimate. -/
public theorem ou_torus_noise_vector_envelope {μ : Measure (TorusField L)}
    (f : ℝ × TorusField L → ℂ) (hf : Differentiable ℝ f)
    {r t : ℝ} (J : Finset (TorusSite L)) (c : TorusSite L → ℝ → ℂ)
    (hc : ∀ j ∈ J, ContinuousOn (c j) (Icc r t))
    (G : TorusSite L → TorusField L → TorusSite L → ℂ)
    (hG : ∀ j ∈ J, ∀ i, MemLp (fun z => G j z i) 2 μ)
    (hDeriv : ∀ w ∈ Icc r t, ∀ i, ∀ᵐ z ∂μ,
      partialAt (fun z => f (w, z)) i z = ∑ j ∈ J, c j w * G j z i) :
    let ν := μ.map (WithLp.toLp 2)
    ∃ B : TorusE L → ℝ, Integrable B ν ∧
      ∀ w ∈ Icc r t, ∀ᵐ x ∂ν, ‖ouItoNoiseVector ouTorusItoNoise (ouRealTorusObservable f) (w, x)‖ ^ 2 ≤ B x := by
  intro ν
  obtain ⟨D, hDi, hDom⟩ := ou_slow_bracket_envelope J G hG c hc
  let e := MeasurableEquiv.toLp 2 (TorusField L)
  have hmap : MeasurePreserving e μ ν := ⟨e.measurable, rfl⟩
  have hpres : MeasurePreserving e.symm ν μ := hmap.symm
  refine ⟨fun x => 2 * D (e.symm x), ((hpres.integrable_comp_emb e.symm.measurableEmbedding).mpr hDi).const_mul _, fun w hw => ?_⟩
  have hAE : ∀ᵐ z ∂μ, ∀ i, partialAt (fun z => f (w, z)) i z = ∑ j ∈ J, c j w * G j z i :=
    eventually_all.mpr (hDeriv w hw)
  filter_upwards [hpres.quasiMeasurePreserving.ae hAE] with x hx
  rw [ou_torus_noise_vector_sq hf]
  have hThis : ∑ i, (partialAt (fun z => f (w, z)) i (WithLp.ofLp x)).re ^ 2 ≤
      ∑ i, ‖∑ j ∈ J, c j w * G j (WithLp.ofLp x) i‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    have hxi := hx i
    change partialAt (fun z => f (w, z)) i (WithLp.ofLp x) =
      ∑ j ∈ J, c j w * G j (WithLp.ofLp x) i at hxi
    rw [hxi]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact Complex.abs_re_le_norm _)
  exact mul_le_mul_of_nonneg_left (hThis.trans (hDom w hw (WithLp.ofLp x))) (by norm_num)

end Phi44.Proofs
