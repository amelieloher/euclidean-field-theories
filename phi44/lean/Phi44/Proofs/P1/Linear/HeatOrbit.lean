module

public import Phi44.Defs.P1b.Dynamics
import Phi44.Proofs.P1.Linear.HeatMultiplier
import Phi44.Proofs.P1.Linear.SchwartzTensor
import Phi44.Proofs.P1.Linear.SchwartzSlice
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Backward heat tests for the linear equation

The forward heat orbit on Schwartz tests is the Fourier multiplier from
paper line 4991. Its backward parametrisation cancels the drift in line 204.
-/

open Filter Function Real Set Topology
open scoped SchwartzMap FourierTransform LineDeriv Laplacian ContDiff

namespace Phi44.Proofs.Linear

private noncomputable def realPart : 𝓢(Space, ℂ) →L[ℝ] SchwartzTestFn :=
  SchwartzMap.postcompCLM Complex.reCLM

private noncomputable def complexify : SchwartzTestFn →L[ℝ] 𝓢(Space, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM

private noncomputable def inverseRealFourier : 𝓢(Space, ℂ) →L[ℝ] SchwartzTestFn :=
  realPart ∘L FourierTransform.fourierInvCLM ℝ 𝓢(Space, ℂ)

private noncomputable def diffusionSymbol (c : ℝ) : ℝ := c * (2 * π) ^ 2

private noncomputable def heatFrequency (a t : ℝ) (u : 𝓢(Space, ℂ)) : 𝓢(Space, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x => heatMultiplier a (t, x)) u

/-- The forward heat evolution of a real Schwartz test. -/
public noncomputable def heatEvolution (c t : ℝ) (f : SchwartzTestFn) : SchwartzTestFn :=
  inverseRealFourier (heatFrequency (diffusionSymbol c) t (𝓕 (complexify f)))

private noncomputable def timeBump (t : ℝ) : ContDiffBump t :=
  ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def schwartzTimeBump (t : ℝ) : 𝓢(ℝ, ℝ) :=
  (timeBump t).hasCompactSupport.toSchwartzMap (timeBump t).contDiff

private theorem timeBump_eventually_eq_one (t : ℝ) :
    (schwartzTimeBump t : ℝ → ℝ) =ᶠ[𝓝 t] fun _ => 1 := by
  filter_upwards [Metric.ball_mem_nhds t (by norm_num : (0 : ℝ) < 1)] with s hs
  exact (timeBump t).one_of_mem_closedBall (Metric.ball_subset_closedBall hs)

private noncomputable def jointFrequency (a t : ℝ) (u : 𝓢(Space, ℂ)) : 𝓢(ℝ × Space, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (heatMultiplier a) (schwartzTensor (schwartzTimeBump t) u)

private theorem heatFrequency_eventually_eq_slice (a t : ℝ) (u : 𝓢(Space, ℂ)) :
    (fun s => heatFrequency a s u) =ᶠ[𝓝 t] schwartzSlice (jointFrequency a t u) := by
  filter_upwards [timeBump_eventually_eq_one t] with s hs
  ext x
  simp only [heatFrequency, jointFrequency, schwartzSlice_apply,
    SchwartzMap.smulLeftCLM_apply_apply (heatMultiplier_slice_growth a s),
    SchwartzMap.smulLeftCLM_apply_apply (heatMultiplier_growth a), schwartzTensor_apply, hs, one_smul]

private theorem continuous_heatFrequency (a : ℝ) (u : 𝓢(Space, ℂ)) :
    Continuous (heatFrequency a · u) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact ((continuous_schwartzSlice (jointFrequency a t u)).continuousAt (x := t)).congr
    (heatFrequency_eventually_eq_slice a t u).symm

private theorem heatFrequency_derivative_slice {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (u : 𝓢(Space, ℂ)) :
    schwartzSlice (∂_{((1, 0) : ℝ × Space)} (jointFrequency a t u)) t =
      SchwartzMap.smulLeftCLM ℂ (fun x : Space => -a * ‖x‖ ^ 2) (heatFrequency a t u) := by
  have hg : (fun x : Space => -a * ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  let G := jointFrequency a t u
  ext x
  have hline : HasDerivAt (fun s : ℝ => G (s, x)) ((∂_{((1, 0) : ℝ × Space)} G) (t, x)) t := by
    have hh : HasDerivAt (fun s : ℝ => (s, x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact G.differentiableAt.hasFDerivAt.comp_hasDerivAt t hh
  have he : (fun s : ℝ => G (s, x)) =ᶠ[𝓝 t] fun s => heatMultiplier a (s, x) • u x := by
    filter_upwards [timeBump_eventually_eq_one t] with s hs
    simp only [G, jointFrequency, SchwartzMap.smulLeftCLM_apply_apply (heatMultiplier_growth a),
      schwartzTensor_apply, hs, one_smul]
  have hderiv := ((heatMultiplier_hasDerivAt ha ht x).smul_const (u x)).congr_of_eventuallyEq he
  rw [schwartzSlice_apply, SchwartzMap.smulLeftCLM_apply_apply hg,
    heatFrequency, SchwartzMap.smulLeftCLM_apply_apply (heatMultiplier_slice_growth a t),
    smul_smul]
  exact hline.deriv.symm.trans hderiv.deriv

private theorem realPart_lineDeriv (m : Space) (u : 𝓢(Space, ℂ)) :
    realPart (∂_{m} u) = ∂_{m} (realPart u) := by
  ext x
  simp only [realPart, SchwartzMap.postcompCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change Complex.reCLM (fderiv ℝ u x m) = fderiv ℝ (Complex.reCLM ∘ u) x m
  rw [(Complex.reCLM.hasFDerivAt.comp x u.differentiableAt.hasFDerivAt).fderiv]
  rfl

private theorem realPart_laplacian (u : 𝓢(Space, ℂ)) :
    realPart (Δ u) = Δ (realPart u) := by
  rw [SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ Space),
    SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ Space), map_sum]
  simp only [realPart_lineDeriv]

private theorem inverseRealFourier_symbol (c : ℝ) (u : 𝓢(Space, ℂ)) :
    inverseRealFourier (SchwartzMap.smulLeftCLM ℂ (fun x : Space => -diffusionSymbol c * ‖x‖ ^ 2) u) =
      c • Δ (inverseRealFourier u) := by
  have hg : (fun x : Space => ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  have he : (fun x : Space => -diffusionSymbol c * ‖x‖ ^ 2) =
      (-diffusionSymbol c) • (fun x : Space => ‖x‖ ^ 2) := rfl
  rw [he, SchwartzMap.smulLeftCLM_smul hg, smul_apply, map_smul]
  change (-diffusionSymbol c) • realPart (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun x : Space => ‖x‖ ^ 2) u)) =
    c • Δ (realPart (𝓕⁻ u))
  rw [← realPart_laplacian, SchwartzMap.laplacian_eq_fourierMultiplierCLM,
    SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq, map_smul, smul_smul]
  unfold diffusionSymbol
  rw [mul_neg]

public theorem continuous_heatEvolution (c : ℝ) (f : SchwartzTestFn) :
    Continuous (fun t => heatEvolution c t f) :=
  inverseRealFourier.continuous.comp (continuous_heatFrequency (diffusionSymbol c) _)

@[simp] public theorem heatEvolution_zero (c : ℝ) (f : SchwartzTestFn) :
    heatEvolution c 0 f = f := by
  have he : (fun x : Space => heatMultiplier (diffusionSymbol c) (0, x)) = fun _ => 1 := by
    funext x
    simp only [heatMultiplier, mul_zero, zero_mul, decayExtension_eq_exp (by norm_num : -1 ≤ (0 : ℝ)),
      neg_zero, Real.exp_zero]
  unfold heatEvolution heatFrequency
  rw [he, SchwartzMap.smulLeftCLM_const, one_smul, ContinuousLinearMap.id_apply]
  change realPart (𝓕⁻ (𝓕 (complexify f))) = f
  rw [FourierTransform.fourierInv_fourier_eq]
  ext x
  exact Complex.ofReal_re _

public theorem hasDerivAt_heatEvolution {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (f : SchwartzTestFn) (L : RealDistribution) :
    HasDerivAt (fun s => L (heatEvolution c s f)) (L (c • Δ (heatEvolution c t f))) t := by
  let a := diffusionSymbol c
  let u := 𝓕 (complexify f)
  have ha : 0 ≤ a := mul_nonneg hc (sq_nonneg _)
  have h := hasDerivAt_schwartzSlice (jointFrequency a t u) (L ∘L inverseRealFourier) t
  rw [heatFrequency_derivative_slice ha ht, ContinuousLinearMap.comp_apply, inverseRealFourier_symbol] at h
  exact h.congr_of_eventuallyEq
    ((heatFrequency_eventually_eq_slice a t u).fun_comp (L ∘L inverseRealFourier))

/-- The heat evolution at fixed time is a continuous linear map on Schwartz tests. -/
public noncomputable def heatEvolutionCLM (c t : ℝ) : SchwartzTestFn →L[ℝ] SchwartzTestFn :=
  inverseRealFourier ∘L
    SchwartzMap.smulLeftCLM ℂ (fun x => heatMultiplier (diffusionSymbol c) (t, x)) ∘L
    FourierTransform.fourierCLM ℝ 𝓢(Space, ℂ) ∘L complexify

@[simp] public theorem heatEvolutionCLM_apply (c t : ℝ) (f : SchwartzTestFn) :
    heatEvolutionCLM c t f = heatEvolution c t f := by
  unfold heatEvolutionCLM heatEvolution heatFrequency
  rfl

private theorem complexify_lineDeriv (m : Space) (u : SchwartzTestFn) :
    complexify (∂_{m} u) = ∂_{m} (complexify u) := by
  ext x
  simp only [complexify, SchwartzMap.postcompCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change Complex.ofRealCLM (fderiv ℝ u x m) = fderiv ℝ (Complex.ofRealCLM ∘ u) x m
  rw [(Complex.ofRealCLM.hasFDerivAt.comp x u.differentiableAt.hasFDerivAt).fderiv]
  rfl

private theorem complexify_laplacian (u : SchwartzTestFn) :
    complexify (Δ u) = Δ (complexify u) := by
  rw [SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ Space),
    SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ Space), map_sum]
  simp only [complexify_lineDeriv]

private theorem fourier_laplacian (u : 𝓢(Space, ℂ)) :
    𝓕 (Δ u) = -(2 * π) ^ 2 • SchwartzMap.smulLeftCLM ℂ (fun x : Space => ‖x‖ ^ 2) (𝓕 u) := by
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_smul, FourierTransform.fourier_fourierInv_eq]

/-- The forward heat evolution commutes with the Schwartz Laplacian. -/
public theorem heatEvolution_laplacian (c t : ℝ) (f : SchwartzTestFn) :
    heatEvolution c t (Δ f) = Δ (heatEvolution c t f) := by
  let a := diffusionSymbol c
  let v := complexify f
  let m := fun x : Space => heatMultiplier a (t, x)
  let q := fun x : Space => ‖x‖ ^ 2
  change realPart (𝓕⁻ (heatFrequency a t (𝓕 (complexify (Δ f))))) =
    Δ (realPart (𝓕⁻ (heatFrequency a t (𝓕 v))))
  rw [complexify_laplacian, ← realPart_laplacian]
  congr 1
  apply (show LeftInverse (𝓕⁻ : 𝓢(Space, ℂ) → 𝓢(Space, ℂ)) 𝓕 from
    FourierTransform.fourierInv_fourier_eq).injective
  rw [FourierTransform.fourier_fourierInv_eq,
    fourier_laplacian (𝓕⁻ (heatFrequency a t (𝓕 v))), FourierTransform.fourier_fourierInv_eq,
    fourier_laplacian]
  change SchwartzMap.smulLeftCLM ℂ m (-(2 * π) ^ 2 • SchwartzMap.smulLeftCLM ℂ q (𝓕 v)) =
    -(2 * π) ^ 2 • SchwartzMap.smulLeftCLM ℂ q (SchwartzMap.smulLeftCLM ℂ m (𝓕 v))
  rw [map_smul,
    SchwartzMap.smulLeftCLM_smulLeftCLM_apply (heatMultiplier_slice_growth a t) (by fun_prop),
    SchwartzMap.smulLeftCLM_smulLeftCLM_apply (by fun_prop) (heatMultiplier_slice_growth a t),
    mul_comm m q]

end Phi44.Proofs.Linear
