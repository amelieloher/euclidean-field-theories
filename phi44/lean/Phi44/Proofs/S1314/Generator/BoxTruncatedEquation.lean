module

public import Phi44.Proofs.S1314.Generator.BoxAverageSmooth
public import Phi44.Proofs.S1314.Generator.CylinderCoordinates
import all Phi44.Proofs.S1314.Generator.BoxAverage
import all Phi44.Proofs.S1314.Generator.BoxFlow
import all Phi44.Proofs.S1314.Generator.CylinderCoordinates
import Phi44.Proofs.S1314.Generator.BoxBackward
import Phi44.Proofs.S1314.Generator.BoxPotential

/-! The finite-box identity in Lemma 13.2, with variance rate two. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set InnerProductSpace
open scoped ContDiff Gradient Laplacian BoundedContinuousFunction NNReal ENNReal

namespace Phi44.Proofs.Generator

open TorusRev.Infra TorusRev.Infra.HelfferSjostrand TorusRev.Wiener

/-- The box driver corresponding to the variance rate two of the Langevin equation. -/
@[expose] public def boxDriver (S : Finset Site) : Measure (PathSpace (BoxE S)) :=
  (wienerMeasure S).map (fun w : WienerPath S => (Real.sqrt 2 • w : PathSpace (BoxE S)))

private theorem measurable_scaled_wiener (S : Finset Site) :
    Measurable (fun w : WienerPath S => (Real.sqrt 2 • w : PathSpace (BoxE S))) :=
  (continuous_const_smul _).measurable

public instance (S : Finset Site) : IsProbabilityMeasure (boxDriver S) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_scaled_wiener S).aemeasurable).2 inferInstance

private theorem boxDriver_integrable (S : Finset Site) {T : ℝ} (hT : 0 < T) :
    Integrable (fun w : PathSpace (BoxE S) => ‖boxForcingOn w T‖ ^ 3) (boxDriver S) := by
  let G (w : PathSpace (BoxE S)) := ‖boxForcingOn w T‖ ^ 3
  have he (w : WienerPath S) :
      boxForcingOn (Real.sqrt 2 • w) T = Real.sqrt 2 • boxForcingOn w T := by
    apply ContinuousMap.ext
    intro s
    change (Real.sqrt 2 : ℝ) • w (s : ℝ).toNNReal - Real.sqrt 2 • w 0 =
      Real.sqrt 2 • (w (s : ℝ).toNNReal - w 0)
    exact (smul_sub _ _ _).symm
  have hC : Continuous (fun w : PathSpace (BoxE S) => boxForcingOn w T) := by
    change Continuous (fun w : C(ℝ≥0, BoxE S) => boxForcingOn w T)
    have hEval : Continuous (fun p : C(ℝ≥0, BoxE S) × ℝ≥0 => p.1 p.2) := continuous_eval
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (hEval.comp
      (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_subtype_val |>.comp continuous_snd))).sub
      (hEval.comp (continuous_fst.prodMk continuous_const))
  have h₃ := (boxForcingOn_memLp_four S hT).mono_exponent (by norm_num : (3 : ℝ≥0∞) ≤ 4)
  have hi := (h₃.integrable_norm_pow (p := 3) (by decide)).const_mul (Real.sqrt 2 ^ 3)
  have hm : Continuous G := hC.norm.pow 3
  apply (integrable_map_measure (g := G) hm.aestronglyMeasurable
    (measurable_scaled_wiener S).aemeasurable).2
  change Integrable (fun w : WienerPath S => ‖boxForcingOn (Real.sqrt 2 • w) T‖ ^ 3) (wienerMeasure S)
  simpa only [he, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.norm_of_nonneg (norm_nonneg _)] using hi

private def boxObservation {S : Finset Site} {n : ℕ} (sites : Fin n → S) :
    BoxE S →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => PiLp.proj 2 (𝕜 := ℝ) (fun _ : S => ℝ) (sites i)

private theorem bounded_observation {S : Finset Site} {n : ℕ} (sites : Fin n → S)
    (f : (Fin n → ℝ) →ᵇ ℝ) (hf : ContDiff ℝ ∞ f)
    (hb : ∃ A, ∀ j ≤ 2, ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ A) :
    SemigroupC1b ((f : (Fin n → ℝ) → ℝ) ∘ boxObservation sites) := by
  let L := boxObservation sites
  let F := (f : (Fin n → ℝ) → ℝ) ∘ L
  obtain ⟨A, hA⟩ := hb
  refine ⟨(hf.comp L.contDiff).of_le (by simp), ⟨‖f‖, fun x => f.norm_coe_le_norm (L x)⟩,
    ⟨A * ‖L‖, fun x => ?_⟩⟩
  have h := (hA 1 (by decide) (L x))
  rw [norm_iteratedFDeriv_one] at h
  change ‖∇ F x‖ ≤ _
  rw [← (toDual ℝ _).norm_map, toDual_gradient,
    fderiv_comp x (hf.differentiable (by simp) (L x)) L.differentiableAt, L.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

private theorem force_sum_generator (S : Finset Site) (m g : ℝ) {u : BoxE S → ℝ}
    (hu : ContDiff ℝ 2 u) (φ : Field) :
    generator (boxPotential S m g) u (spinVec S φ) =
      ∑ x ∈ S, (spinPartial (spinPartial (u ∘ spinVec S) x) x φ +
        langevinDrift m g (zeroExterior S φ) x * spinPartial (u ∘ spinVec S) x φ) := by
  let e := EuclideanSpace.basisFun S ℝ
  rw [generator_eq_sum e _ hu, ← Finset.sum_coe_sort S]
  apply Finset.sum_congr rfl
  intro i _
  have hd := hu.differentiable (by norm_num)
  have hd₁ : spinPartial (u ∘ spinVec S) i = (dd (e i) u) ∘ spinVec S :=
    funext (spinPartial_euclidean hd i)
  have hd₂ := (contDiff_dd hu (m := 1) (by norm_num) (e i)).differentiable one_ne_zero
  have hV : dd (e i) (boxPotential S m g) (spinVec S φ) =
      -langevinDrift m g (zeroExterior S φ) i := by
    rw [← inner_gradient_dd, EuclideanSpace.inner_basisFun_real, boxPotential_gradient_coordinate]
    suffices he : extend S (spinVec S φ) = zeroExterior S φ by rw [he]
    funext x
    by_cases hx : x ∈ S
    · simp [extend, zeroExterior, hx, spinVec]
    · simp [extend, zeroExterior, hx]
  rw [hd₁, spinPartial_euclidean hd₂ i]
  change dd (e i) (dd (e i) u) (spinVec S φ) - _ =
    dd (e i) (dd (e i) u) (spinVec S φ) + _
  rw [hV, Function.comp_apply, smul_eq_mul]
  ring

/-- The truncated box expectation and its generator satisfy the pointwise
backward equation in line 4497. -/
public theorem box_truncated_generator (hwalk : WalkBounds.Stmt)
    {S : Finset Site} {n : ℕ} {m g T : ℝ} (hg : 0 < g) (hT : 0 < T)
    (sites : Fin n → S) (f : (Fin n → ℝ) →ᵇ ℝ) (hf : ContDiff ℝ ∞ f)
    (hb : ∃ A, ∀ j ≤ 2, ∀ z, ‖iteratedFDeriv ℝ j f z‖ ≤ A) :
    let U (x : BoxE S) := boxTruncated m g hg.le sites (boxDriver S) f x T
    let F (φ : Field) := U (spinVec S φ)
    (ContDiff ℝ 2 U ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j U x‖ ≤ C * (1 + ‖x‖)) ∧
    ∀ φ : Field, F φ -
      (∑ x ∈ S, (spinPartial (spinPartial F x) x φ +
        langevinDrift m g (zeroExterior S φ) x * spinPartial F x φ)) =
      f (fun i => φ (sites i)) -
        Real.exp (-T) * boxAverage m g hg.le sites (boxDriver S) f (spinVec S φ) T := by
  let U (x : BoxE S) := boxTruncated m g hg.le sites (boxDriver S) f x T
  have hU := box_truncated_contDiff_two (m := m) hg.le hwalk hT.le sites f hf hb
    (boxDriver S) (boxDriver_integrable S hT)
  refine ⟨hU, ?_⟩
  let P (t : ℝ) (x : BoxE S) := boxAverage m g hg.le sites (boxDriver S) f x t
  let F := (f : (Fin n → ℝ) → ℝ) ∘ boxObservation sites
  have hF := bounded_observation sites f hf hb
  let V := boxPotential S m g
  let K := boxCurvatureBound S m
  have hV := boxPotential_smooth S m g
  have hess := boxPotential_hessian_bound S m g hg.le
  have hP (t : ℝ) :
      P t = gradientBrownianAverage V hV K hess t.toNNReal F hF.gradientBrownian_integrable := by
    funext x
    rw [gradientBrownianAverage_of_path V hV K hess hF.contDiff.continuous.measurable t.toNNReal]
    let L (w : PathSpace (BoxE S)) := f (observed m g hg.le sites x w t)
    have hm : Continuous L :=
      f.continuous.comp (continuous_pi fun i =>
        box_path_continuous_driver S m g hg.le x t (sites i))
    have hmap : P t x = ∫ w : WienerPath S, L (Real.sqrt 2 • w) ∂wienerMeasure S :=
      integral_map (f := L) (measurable_scaled_wiener S).aemeasurable hm.aestronglyMeasurable
    rw [hmap]
    apply integral_congr_ae
    refine ae_of_all _ fun w => congrArg f (funext fun i => ?_)
    change boxPath S m g hg.le x (Real.sqrt 2 • w) t (sites i) =
      (gradientDiffusionPath V hV K hess x (Real.sqrt 2 • w) t.toNNReal) (sites i)
    have hclip : boxPath S m g hg.le x (Real.sqrt 2 • w) t =
        boxPath S m g hg.le x (Real.sqrt 2 • w) (t.toNNReal : ℝ) := by
      simp only [boxPath, Real.toNNReal_coe]
    rw [hclip, box_path_eq_gradient_diffusion]
    exact dite_eq_left (sites i).property
  have H := discounted_brownian_backward V hV K hess (boxPotential_weight_integrable S m g hg)
    hF hT.le P hP U hU.1 (fun _ => rfl)
  intro φ
  change U (spinVec S φ) -
    (∑ x ∈ S, (spinPartial (spinPartial (U ∘ spinVec S) x) x φ +
      langevinDrift m g (zeroExterior S φ) x * spinPartial (U ∘ spinVec S) x φ)) =
    F (spinVec S φ) - Real.exp (-T) * P T (spinVec S φ)
  rw [← force_sum_generator S m g hU.1 (φ := φ)]
  exact H (spinVec S φ)

end Phi44.Proofs.Generator
