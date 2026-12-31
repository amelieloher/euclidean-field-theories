module

public import Phi44Eps.Proofs.S1112.Bounds.VertexAlgebra
import Phi44Eps.Proofs.S1112.Bounds.Dilation
import Phi44Eps.Proofs.S10.Calculus.Signed
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fourier calculus of the displacements

Paper lines 4411–4415 and 4473–4486. A positive displacement law can be
applied to the two positive parts of a signed measure separately.
-/

open MeasureTheory Set Finset
open scoped ENNReal RealInnerProductSpace

namespace Phi44Eps.Proofs.Bounds

@[expose] public noncomputable def displaceMeasure {m : ℕ} [NeZero m] (N : Measure Space) (P : Measure (Fin m → Space)) : Measure (Fin m → Space) :=
    ((Measure.pi fun _ : Fin m => N).prod P).map fun w => pinConfig (w.1 + w.2)

private theorem signedDiff_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (f : X → Y) (hf : Measurable f) : (signedDiff P Q).map f = signedDiff (P.map f) (Q.map f) := by
  simpa only [ENNReal.ofReal_one, one_smul] using (signedDiff_scale P Q f hf (c := 1) zero_le_one).symm

private theorem signedDiff_prod_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : Measure X) (P Q : Measure Y) [IsFiniteMeasure A] [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    (signedDiff A 0).prod (signedDiff P Q) (ContinuousLinearMap.mul ℝ ℝ) = signedDiff (A.prod P) (A.prod Q) := by
  apply VectorMeasure.prod_eq_of_forall_apply_prod
  intro s t hs ht
  rw [signedDiff_apply _ _ (hs.prod ht), signedDiff_apply _ _ hs, signedDiff_apply _ _ ht]
  simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  change (A s).toReal * (P t).toReal - (A s).toReal * (Q t).toReal = ((A s).toReal - ((0 : Measure X) s).toReal) * ((P t).toReal - (Q t).toReal)
  simp only [Measure.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, sub_zero]
  ring

public theorem displaceAll_eq {m : ℕ} [NeZero m] (N : Measure Space) [IsFiniteMeasure N] (P Q : Measure (Fin m → Space)) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    displaceAll N (signedDiff P Q) = signedDiff (displaceMeasure N P) (displaceMeasure N Q) := by
  rw [displaceAll, signedConv, signedDiff_prod_left, signedDiff_map _ _ _ (by fun_prop), signedDiff_map _ _ _ (by unfold pinConfig; fun_prop), displaceMeasure, displaceMeasure,
    Measure.map_map (by unfold pinConfig; fun_prop) (by fun_prop), Measure.map_map (by unfold pinConfig; fun_prop) (by fun_prop)]
  rfl

public theorem displaceMeasure_finite {m : ℕ} [NeZero m] (N : Measure Space) [IsFiniteMeasure N] (P : Measure (Fin m → Space)) [IsFiniteMeasure P] :
    IsFiniteMeasure (displaceMeasure N P) := by unfold displaceMeasure; infer_instance

private theorem pi_even {m : ℕ} {N : Measure Space} [IsFiniteMeasure N] (hN : IsEvenMeasure N) : IsEvenMeasure (Measure.pi fun _ : Fin m => N) := by
  unfold IsEvenMeasure
  have he : (fun z : Fin m → Space => -z) = fun z i => -z i := rfl
  rw [he, Measure.pi_map_pi (fun i => (measurable_neg : Measurable fun x : Space => -x).aemeasurable)]
  simp only [show N.map (fun x => -x) = N from hN]

private theorem star_sine_zero {m : ℕ} {N : Measure Space} [IsFiniteMeasure N] (hN : IsEvenMeasure N) (q : Fin m → Space) :
    ∫ z, Real.sin (∑ i, ⟪q i, z i⟫) ∂Measure.pi (fun _ : Fin m => N) = 0 := by
  have hf : Continuous (fun z : Fin m → Space => Real.sin (∑ i, ⟪q i, z i⟫)) := Real.continuous_sin.comp (continuous_config_phase q)
  have hh : ∫ z, Real.sin (∑ i, ⟪q i, z i⟫) ∂(Measure.pi (fun _ : Fin m => N)).map (fun z => -z) = ∫ z, Real.sin (∑ i, ⟪q i, (-z) i⟫) ∂Measure.pi (fun _ : Fin m => N) := integral_map measurable_neg.aemeasurable hf.aestronglyMeasurable
  rw [show (Measure.pi (fun _ : Fin m => N)).map (fun z => -z) = Measure.pi (fun _ : Fin m => N) from pi_even hN] at hh
  simp only [Pi.neg_apply, inner_neg_right, sum_neg_distrib, Real.sin_neg, integral_neg] at hh
  linarith

public theorem displaceMeasure_fourier {m : ℕ} [NeZero m] (N : Measure Space) [IsFiniteMeasure N] (P : Measure (Fin m → Space)) [IsFiniteMeasure P]
    (hN : IsEvenMeasure N) (q : Fin m → Space) (hq : ∑ i, q i = 0) :
    configFourier (displaceMeasure N P) q = (∏ i, measureFourier N (q i)) * configFourier P q := by
  let A := Measure.pi fun _ : Fin m => N
  let phase : (Fin m → Space) → ℝ := fun z => ∑ i, ⟪q i, z i⟫
  have hphase : Continuous phase := continuous_config_phase q
  have hc : Continuous (fun z : Fin m → Space => Real.cos (∑ i, ⟪q i, z i⟫)) := Real.continuous_cos.comp hphase
  have hs : Continuous (fun z : Fin m → Space => Real.sin (∑ i, ⟪q i, z i⟫)) := Real.continuous_sin.comp hphase
  have hci (ρ : Measure (Fin m → Space)) [IsFiniteMeasure ρ] : Integrable (fun z => Real.cos (phase z)) ρ := .of_bound hc.aestronglyMeasurable 1 (.of_forall fun _ => Real.abs_cos_le_one _)
  have hsi (ρ : Measure (Fin m → Space)) [IsFiniteMeasure ρ] : Integrable (fun z => Real.sin (phase z)) ρ := .of_bound hs.aestronglyMeasurable 1 (.of_forall fun _ => Real.abs_sin_le_one _)
  rw [configFourier, displaceMeasure, integral_map (by unfold pinConfig; fun_prop) hc.aestronglyMeasurable]
  have hp (w : (Fin m → Space) × (Fin m → Space)) : (∑ i, ⟪q i, pinConfig (w.1 + w.2) i⟫) = phase w.1 + phase w.2 := by
    rw [config_phase_pin q _ hq]
    simp only [phase, Pi.add_apply, inner_add_right, sum_add_distrib]
  simp_rw [hp, Real.cos_add]
  rw [integral_sub ((hci A).mul_prod (hci P)) ((hsi A).mul_prod (hsi P)), integral_prod_mul (fun z : Fin m → Space => Real.cos (phase z)) (fun z : Fin m → Space => Real.cos (phase z)), integral_prod_mul (fun z : Fin m → Space => Real.sin (phase z)) (fun z : Fin m → Space => Real.sin (phase z))]
  have hh : ∫ z, Real.cos (phase z) ∂A = ∏ i, measureFourier N (q i) := by
    have H := star_fourier (fun _ : Fin m => N) (fun _ => hN) q hq
    rw [configFourier, starConfig, integral_map (by unfold pinConfig; fun_prop) hc.aestronglyMeasurable] at H
    simp_rw [config_phase_pin q _ hq] at H
    exact H
  rw [hh, show (∫ z, Real.sin (phase z) ∂A) = 0 from star_sine_zero hN q, zero_mul, sub_zero]
  rfl

public theorem displaceAll_fourier {m : ℕ} [NeZero m] (N : Measure Space) [IsFiniteMeasure N] (μ : SignedMeasure (Fin m → Space))
    (hN : IsEvenMeasure N) (q : Fin m → Space) (hq : ∑ i, q i = 0) :
    signedConfigFourier (displaceAll N μ) q = (∏ i, measureFourier N (q i)) * signedConfigFourier μ q := by
  let P := μ.toJordanDecomposition.posPart
  let Q := μ.toJordanDecomposition.negPart
  have he : μ = signedDiff P Q := by
    rw [signedDiff, dite_eq_left ⟨inferInstance, inferInstance⟩]
    exact μ.toSignedMeasure_toJordanDecomposition.symm
  have := displaceMeasure_finite N P
  have := displaceMeasure_finite N Q
  rw [he, displaceAll_eq, signed_config_diff_fourier, displaceMeasure_fourier N P hN q hq, displaceMeasure_fourier N Q hN q hq,
    signed_config_diff_fourier]
  ring

end Phi44Eps.Proofs.Bounds
