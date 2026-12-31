module

public import Phi44.Defs.P1b.Dynamics
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Laws of mild evaluations

A scalar projection of finitely many mild evaluations is the sum of an
initial test and a white-noise test. Their independent Gaussian laws
determine the law of the projection.
-/

open MeasureTheory ProbabilityTheory Finset

namespace Phi44.Proofs.Linear

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} {η ν : ℝ}
  {ξ : (ℝ × Space → ℝ) → Ω → ℝ} {D : ℝ → Ω → RealDistribution}
  {ξ' : (ℝ × Space → ℝ) → Ω' → ℝ} {D' : ℝ → Ω' → RealDistribution}

private theorem initial_hasLaw (h : IsLinearSolution η ν ξ D P) (f : SchwartzTestFn) :
    HasLaw (fun ω => D 0 ω f) (gaussianReal 0 (freeFieldCovariance ν f f).toNNReal) P := by
  have hg := h.initial_gaussian.hasGaussianLaw_eval f
  refine ⟨hg.aemeasurable, ?_⟩
  rw [hg.map_eq_gaussianReal, variance_eq_integral hg.aemeasurable]
  change gaussianReal (∫ ω, D 0 ω f ∂P) (∫ ω, (D 0 ω f - ∫ v, D 0 v f ∂P) ^ 2 ∂P).toNNReal = _
  rw [h.initial_mean f]
  simp only [sub_zero, pow_two, h.initial_covariance f f]

private theorem mild_scalar_hasLaw (h : IsLinearSolution η ν ξ D P)
    (u : SchwartzTestFn) {v : ℝ × Space → ℝ} (hv : MemLp v 2 continuumNoiseIntensity) :
    HasLaw (fun ω => D 0 ω u + √(2 * η) * ξ v ω)
      ((gaussianReal 0 (freeFieldCovariance ν u u).toNNReal).prod
        (gaussianReal 0 (∫ z, v z ^ 2 ∂continuumNoiseIntensity).toNNReal) |>.map
          (fun p => p.1 + √(2 * η) * p.2)) P := by
  have := h.initial_gaussian.isProbabilityMeasure
  have hindep := h.indep.comp (measurable_pi_apply u)
    (measurable_pi_apply (⟨v, hv⟩ : NoiseTest continuumNoiseIntensity))
  have hl := hindep.hasLaw_prod (initial_hasLaw h u) (h.noise.hasLaw v hv)
  have hm : Measurable (fun p : ℝ × ℝ => p.1 + √(2 * η) * p.2) := by fun_prop
  exact (⟨hm.aemeasurable, rfl⟩ : HasLaw _ _ _).fun_comp hl

private theorem whiteNoise_smul_ae {T : Type*} [MeasurableSpace T]
    {μ : Measure T} {W : (T → ℝ) → Ω → ℝ} (h : IsWhiteNoise μ W P) (c : ℝ)
    {f : T → ℝ} (hf : MemLp f 2 μ) :
    W (c • f) =ᵐ[P] fun ω => c * W f ω := by
  have hzero := h.linear (-1) 0 0 MemLp.zero MemLp.zero
  rw [smul_zero, zero_add] at hzero
  have hh := h.linear c f 0 hf MemLp.zero
  rw [add_zero] at hh
  filter_upwards [hzero, hh] with ω h₀ hω
  linarith

private theorem whiteNoise_sum_ae {T : Type*} [MeasurableSpace T]
    {μ : Measure T} {W : (T → ℝ) → Ω → ℝ} (h : IsWhiteNoise μ W P)
    {ι : Type*} (s : Finset ι) (v : ι → T → ℝ) (hv : ∀ i ∈ s, MemLp (v i) 2 μ) :
    W (∑ i ∈ s, v i) =ᵐ[P] fun ω => ∑ i ∈ s, W (v i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty, zero_smul, zero_mul] using whiteNoise_smul_ae h 0 MemLp.zero
  | insert j s hj ih =>
    have hv' : ∀ i ∈ s, MemLp (v i) 2 μ := fun i hi => hv i (mem_insert_of_mem hi)
    have hlin := h.linear 1 (v j) (∑ i ∈ s, v i) (hv j (mem_insert_self _ _))
      (memLp_finsetSum' s hv')
    rw [one_smul] at hlin
    filter_upwards [hlin, ih hv'] with ω hω hsum
    simp only [sum_insert hj, hω, one_mul, hsum]

/-- A mild evaluation with a square-integrable test is a.e.-measurable. -/
public theorem mild_eval_aemeasurable (h : IsLinearSolution η ν ξ D P)
    {X : Ω → ℝ} {u : SchwartzTestFn} {v : ℝ × Space → ℝ} (hv : MemLp v 2 continuumNoiseIntensity)
    (hX : X =ᵐ[P] fun ω => D 0 ω u + √(2 * η) * ξ v ω) : AEMeasurable X P :=
  (mild_scalar_hasLaw h u hv).aemeasurable.congr hX.symm

private theorem mild_projection_ae {ι : Type*} [Fintype ι]
    (h : IsLinearSolution η ν ξ D P) (u : ι → SchwartzTestFn) (v : ι → ℝ × Space → ℝ)
    (hv : ∀ i, MemLp (v i) 2 continuumNoiseIntensity) (c : ι → ℝ) {X : Ω → ι → ℝ}
    (hX : ∀ i, (fun ω => X ω i) =ᵐ[P] fun ω => D 0 ω (u i) + √(2 * η) * ξ (v i) ω) :
    (fun ω => ∑ i, c i * X ω i) =ᵐ[P] fun ω =>
      D 0 ω (∑ i, c i • u i) + √(2 * η) * ξ (∑ i, c i • v i) ω := by
  have hsum := whiteNoise_sum_ae h.noise univ (fun i => c i • v i)
    (fun i _ => (hv i).const_smul (c i))
  have hsmul := ae_all_iff.mpr (fun i => whiteNoise_smul_ae h.noise (c i) (hv i))
  filter_upwards [ae_all_iff.mpr hX, hsum, hsmul] with ω hω hs hc
  simp only [hω, map_sum, map_smul, smul_eq_mul, hs, hc, mul_add, sum_add_distrib, Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

/-- Two collections of evaluations represented by the same mild tests have the same joint law. -/
public theorem map_eq_of_mild_evals {ι : Type*} [Fintype ι]
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsLinearSolution η ν ξ D P) (h' : IsLinearSolution η ν ξ' D' Q)
    (u : ι → SchwartzTestFn) (v : ι → ℝ × Space → ℝ)
    (hv : ∀ i, MemLp (v i) 2 continuumNoiseIntensity) (X : Ω → ι → ℝ) (Y : Ω' → ι → ℝ)
    (hX : ∀ i, (fun ω => X ω i) =ᵐ[P] fun ω => D 0 ω (u i) + √(2 * η) * ξ (v i) ω)
    (hY : ∀ i, (fun ω => Y ω i) =ᵐ[Q] fun ω => D' 0 ω (u i) + √(2 * η) * ξ' (v i) ω) :
    P.map X = Q.map Y := by
  classical
  have hx : AEMeasurable X P := .of_eval fun i => mild_eval_aemeasurable h (hv i) (hX i)
  have hy : AEMeasurable Y Q := .of_eval fun i => mild_eval_aemeasurable h' (hv i) (hY i)
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hx).2 inferInstance
  have : IsProbabilityMeasure (Q.map Y) := (Measure.isProbabilityMeasure_map_iff hy).2 inferInstance
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hx,
    AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hy]
  let c (i : ι) : ℝ := L (Pi.single i 1)
  have hL (z : ι → ℝ) : L z = ∑ i, c i * z i := by
    rw [← L.sum_comp_single]
    apply sum_congr rfl
    intro i _
    change L ((ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i) (z i)) = _
    rw [show z i = z i • (1 : ℝ) by simp, map_smul, map_smul]
    change z i * c i = c i * (z i * 1)
    rw [mul_one, mul_comm]
  have hv' : MemLp (∑ i, c i • v i) 2 continuumNoiseIntensity :=
    memLp_finsetSum' univ (fun i _ => (hv i).const_smul (c i))
  have hProjX := mild_projection_ae h u v hv c hX
  have hProjY := mild_projection_ae h' u v hv c hY
  simp only [Function.comp_def, hL]
  rw [Measure.map_congr hProjX, Measure.map_congr hProjY,
    (mild_scalar_hasLaw h _ hv').map_eq, (mild_scalar_hasLaw h' _ hv').map_eq]

end Phi44.Proofs.Linear
