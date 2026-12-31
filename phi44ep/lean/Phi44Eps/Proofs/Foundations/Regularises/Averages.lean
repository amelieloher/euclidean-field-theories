module

public import Phi44Eps.Proofs.Foundations.DiffusionGradient.Average
import Phi44Eps.Proofs.Foundations.DiffusionGradient.Flow
import Phi44Eps.Proofs.Foundations.Reversible.DriverLaw
import Phi44Eps.Proofs.Foundations.Semigroup.Main
import Phi44Eps.Proofs.Foundations.SemigroupOfDynamics.Main
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic.Linarith

/-!
# The averages over the flow of a diffusion

For the flow `Φ` of a diffusion let `P_t F = flowAverage Φ P t F`. For continuous functions which grow at most polynomially:
* `integrable_flow`, `integrable_flowAverage`: the integrals which occur are finite;
* `integral_mul_flowAverage`: `∫ G P_t F dμ = ∫ P_t G F dμ`, from the symmetry of the semigroup of the form;
* `flowAverage_add`: `P_s P_t f = P_{s+t} f` at every point, for `f` of class `C¹`; both sides are continuous, and `μ` charges every open set;
* `continuous_flowAverage_time`: `P_t F(u)` is continuous in `t` for bounded `F`;
* `sq_flowAverage_le`: `(P_t F)² ≤ P_t F²`.

Background for paper `paper/phi44eps.tex`, lines 6588–6606.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter InnerProductSpace
open scoped NNReal Matrix Topology ENNReal

namespace Phi44Eps.Proofs.Regularises

open Reversible _root_.Phi44Eps.Proofs.DiffusionGradient

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- The law `e^{-U}` charges every nonempty open set. -/
theorem isOpenPosMeasure_gibbs {U : (X → ℝ) → ℝ} (hU : Continuous U) : (gibbsMeasure U).IsOpenPosMeasure := by
  refine Measure.AbsolutelyContinuous.isOpenPosMeasure (μ := volume) (withDensity_absolutelyContinuous' ?_ (ae_of_all _ fun φ => ?_))
  · exact (Real.continuous_exp.comp hU.neg).measurable.ennreal_ofReal.aemeasurable
  · exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

variable {B : Matrix X X ℝ} {U : (X → ℝ) → ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : X → ℝ≥0 → Ω → ℝ}
  {Φ : Ω → (X → ℝ) → ℝ≥0 → X → ℝ}

omit [IsProbabilityMeasure P] in
/-- For almost every sample the flow is a fixed function of the path of the noise, so means over the samples are means over the paths. -/
private theorem exists_model (hB : IsUnit B.det) (hU : IsGibbsEnergy U) (hΦ : IsDiffusionFlow B U W Φ P) :
    ∃ S : ℝ≥0 → (X → ℝ) → Wiener.WienerPath X → X → ℝ, RandomFlow (gibbsMeasure U) (Wiener.wienerMeasure X) S ∧
      ∀ {F : (X → ℝ) → ℝ}, Continuous F → ∀ t, (∀ u, Integrable (fun w => F (S t u w)) (Wiener.wienerMeasure X) → Integrable (fun ω => F (Φ ω u t)) P) ∧
        flowAverage Φ P t F = DiffusionGradient.average (Wiener.wienerMeasure X) S t F := by
  obtain ⟨S, hS, hid, -⟩ := exists_randomFlow hB hU
  have hZ : AEMeasurable (noiseDriver W) P := aemeasurable_noiseDriver hΦ.noise
  have hlaw := map_noiseDriver hΦ.noise
  have hflow : ∀ᵐ ω ∂P, ∀ t u, Φ ω u t = S t u (noiseDriver W ω) := by
    filter_upwards [ae_continuous_noise hΦ.noise, hΦ.solution] with ω hω hs t u
    have h := hid (noisePath W ω) (noiseDriver W ω) (noiseDriver_apply hω) (Φ ω u) (hs u).2 t
    rwa [(hs u).1] at h
  refine ⟨S, hS, fun {F} hF t => ?_⟩
  have hH (u : X → ℝ) : AEStronglyMeasurable (fun w => F (S t u w)) (P.map (noiseDriver W)) :=
    (hF.comp ((hS.continuous t).comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  have he (u : X → ℝ) : ∀ᵐ ω ∂P, F (Φ ω u t) = F (S t u (noiseDriver W ω)) := hflow.mono fun ω h => by rw [h t u]
  refine ⟨fun u hi => ?_, ?_⟩
  · rw [← hlaw] at hi
    exact ((integrable_map_measure (hH u) hZ).1 hi).congr ((he u).mono fun ω h => h.symm)
  · funext u
    rw [DiffusionGradient.average, ← hlaw, integral_map hZ (hH u)]
    exact integral_congr_ae (he u)

/-! ### Integrability -/

omit [IsProbabilityMeasure P] in
theorem integrable_flow (hB : IsUnit B.det) (hU : IsGibbsEnergy U) (hΦ : IsDiffusionFlow B U W Φ P) {F : (X → ℝ) → ℝ} (hF : HasPolyGrowth F)
    (hFc : Continuous F) (t : ℝ≥0) (u : X → ℝ) : Integrable (fun ω => F (Φ ω u t)) P := by
  have hprob := hU.isProbabilityMeasure
  obtain ⟨S, hS, h⟩ := exists_model hB hU hΦ
  exact (h hFc t).1 u (hS.integrable_comp (integrable_rho_pow hU.moments) hF hFc t u)

theorem integrable_gibbs (hU : IsGibbsEnergy U) {F : (X → ℝ) → ℝ} (hF : HasPolyGrowth F) (hFc : Continuous F) : Integrable F (gibbsMeasure U) := by
  have hprob := hU.isProbabilityMeasure
  exact integrable_of_growth (integrable_rho_pow hU.moments) hF hFc.aestronglyMeasurable

theorem memLp_gibbs (hU : IsGibbsEnergy U) {F : (X → ℝ) → ℝ} (hF : HasPolyGrowth F) (hFc : Continuous F) : MemLp F 2 (gibbsMeasure U) := by
  refine (memLp_two_iff_integrable_sq hFc.aestronglyMeasurable).2 (integrable_gibbs hU ?_ (hFc.pow 2))
  simpa only [sq] using growth_mul hF hF

theorem memLp_flowAverage (hB : IsUnit B.det) (hU : IsGibbsEnergy U) (hΦ : IsDiffusionFlow B U W Φ P) {F : (X → ℝ) → ℝ} (hF : HasPolyGrowth F)
    (hFc : Continuous F) (t : ℝ≥0) : MemLp (flowAverage Φ P t F) 2 (gibbsMeasure U) := by
  have h := (diffusionSemigroupOfDynamics X B U hB hU Ω P W).2 Φ hΦ F (memLp_gibbs hU hF hFc) t
  exact (Lp.memLp _).ae_eq (h.mono fun u hu => hu.2)

/-! ### Symmetry and the law of the semigroup -/

/-- `∫ G P_t F dμ = ∫ P_t G F dμ`. -/
theorem integral_mul_flowAverage (hB : IsUnit B.det) (hU : IsGibbsEnergy U) (hΦ : IsDiffusionFlow B U W Φ P) {F G : (X → ℝ) → ℝ}
    (hF : HasPolyGrowth F) (hFc : Continuous F) (hG : HasPolyGrowth G) (hGc : Continuous G) (t : ℝ≥0) :
    ∫ u, G u * flowAverage Φ P t F u ∂gibbsMeasure U = ∫ u, flowAverage Φ P t G u * F u ∂gibbsMeasure U := by
  have hF2 := memLp_gibbs hU hF hFc
  have hG2 := memLp_gibbs hU hG hGc
  have hd := (diffusionSemigroupOfDynamics X B U hB hU Ω P W).2 Φ hΦ
  have hs := ((diffusionSemigroupProperties X B U hB hU.contDiff (gibbsMeasure U) rfl hU.isProbabilityMeasure).2 (hF2.toLp F)).2.2.2.1 t (hG2.toLp G) t.2
  rw [L2.inner_def, L2.inner_def] at hs
  refine Eq.trans (integral_congr_ae ?_) (hs.trans (integral_congr_ae ?_))
  · filter_upwards [hd F hF2 t, hG2.coeFn_toLp] with u h1 h2
    rw [h1.2, h2]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  · filter_upwards [hd G hG2 t, hF2.coeFn_toLp] with u h1 h2
    rw [h1.2, h2]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]

omit [IsProbabilityMeasure P] in
/-- `P_t f` is of class `C¹` and grows, with its gradient, at most polynomially. -/
theorem isPolyC1_flowAverage (hB : IsUnit B.det) (hU : IsGibbsEnergy U) (hΦ : IsDiffusionFlow B U W Φ P) {f : (X → ℝ) → ℝ} (hf : IsPolyC1 f)
    (t : ℝ≥0) : IsPolyC1 (flowAverage Φ P t f) := by
  have hprob := hU.isProbabilityMeasure
  obtain ⟨S, hS, h⟩ := exists_model hB hU hΦ
  rw [(h hf.contDiff.continuous t).2]
  exact hS.isPolyC1 (integrable_rho_pow hU.moments) hf t

/-- `P_s P_t f = P_{s+t} f`. -/
theorem flowAverage_add (hB : IsUnit B.det) (hU : IsGibbsEnergy U) (hΦ : IsDiffusionFlow B U W Φ P) {f : (X → ℝ) → ℝ} (hf : IsPolyC1 f)
    (s t : ℝ≥0) : flowAverage Φ P s (flowAverage Φ P t f) = flowAverage Φ P (s + t) f := by
  have instRegularisesOpenPos := isOpenPosMeasure_gibbs hU.contDiff.continuous
  have hPt := isPolyC1_flowAverage hB hU hΦ hf t
  have hf2 := memLp_gibbs hU hf.growth hf.contDiff.continuous
  have hP2 := memLp_gibbs hU hPt.growth hPt.contDiff.continuous
  have hd := (diffusionSemigroupOfDynamics X B U hB hU Ω P W).2 Φ hΦ
  have hs := ((diffusionSemigroupProperties X B U hB hU.contDiff (gibbsMeasure U) rfl hU.isProbabilityMeasure).2 (hf2.toLp f)).2.2.1 s t s.2 t.2
  have he : hP2.toLp (flowAverage Φ P t f) = diffusionSemigroup B (gibbsMeasure U) t (hf2.toLp f) := by
    refine Lp.ext (hP2.coeFn_toLp.trans ?_)
    filter_upwards [hd f hf2 t] with u h using h.2.symm
  refine (Continuous.ae_eq_iff_eq (gibbsMeasure U) (isPolyC1_flowAverage hB hU hΦ hPt s).contDiff.continuous
    (isPolyC1_flowAverage hB hU hΦ hf (s + t)).contDiff.continuous).1 ?_
  filter_upwards [hd _ hP2 s, hd f hf2 (s + t)] with u h1 h2
  rw [← h1.2, ← h2.2, he, NNReal.coe_add, hs]

/-! ### Pointwise facts -/

omit [Fintype X] [DecidableEq X] [IsProbabilityMeasure P] in
theorem flowAverage_nonneg {F : (X → ℝ) → ℝ} (hF : ∀ u, 0 ≤ F u) (t : ℝ≥0) (u : X → ℝ) : 0 ≤ flowAverage Φ P t F u :=
  integral_nonneg fun _ => hF _

omit [Fintype X] [DecidableEq X] in
theorem abs_flowAverage_le {F : (X → ℝ) → ℝ} {C : ℝ} (hF : ∀ u, |F u| ≤ C) (t : ℝ≥0) (u : X → ℝ) : |flowAverage Φ P t F u| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω => F (Φ ω u t)) (ae_of_all _ fun ω => hF _)
  rwa [probReal_univ, mul_one] at h

theorem flowAverage_zero (hΦ : IsDiffusionFlow B U W Φ P) (F : (X → ℝ) → ℝ) : flowAverage Φ P 0 F = F := by
  funext u
  have h : (fun ω => F (Φ ω u 0)) =ᵐ[P] fun _ => F u := hΦ.solution.mono fun ω h => by simp only [(h u).1]
  rw [flowAverage, integral_congr_ae h, integral_const, probReal_univ, one_smul]

/-- For a bounded continuous function `P_t F(u)` is continuous in the time. -/
theorem continuous_flowAverage_time (hB : IsUnit B.det) (hU : IsGibbsEnergy U) (hΦ : IsDiffusionFlow B U W Φ P) {F : (X → ℝ) → ℝ}
    (hFc : Continuous F) {C : ℝ} (hF : ∀ u, |F u| ≤ C) (u : X → ℝ) : Continuous fun t => flowAverage Φ P t F u := by
  have hg : HasPolyGrowth F := ⟨C, 0, fun φ => by simpa using hF φ⟩
  refine continuous_of_dominated (bound := fun _ => C) (fun t => (integrable_flow hB hU hΦ hg hFc t u).aestronglyMeasurable)
    (fun t => ae_of_all _ fun ω => hF _) (integrable_const C) ?_
  filter_upwards [hΦ.solution] with ω h
  exact hFc.comp (h u).2.continuous

/-- `(P_t F)² ≤ P_t F²`. -/
theorem sq_flowAverage_le (hB : IsUnit B.det) (hU : IsGibbsEnergy U) (hΦ : IsDiffusionFlow B U W Φ P) {F : (X → ℝ) → ℝ}
    (hF : HasPolyGrowth F) (hFc : Continuous F) (t : ℝ≥0) (u : X → ℝ) : flowAverage Φ P t F u ^ 2 ≤ flowAverage Φ P t (fun v => F v ^ 2) u := by
  have h1 := integrable_flow hB hU hΦ hF hFc t u
  have h2 := integrable_flow hB hU hΦ (F := fun v => F v ^ 2) (by simpa only [sq] using growth_mul hF hF) (hFc.pow 2) t u
  let c := flowAverage Φ P t F u
  have h0 : 0 ≤ ∫ ω, (F (Φ ω u t) - c) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have e : (fun ω => (F (Φ ω u t) - c) ^ 2) = fun ω => F (Φ ω u t) ^ 2 - 2 * c * F (Φ ω u t) + c ^ 2 := by funext ω; ring
  have h3 : Integrable (fun ω => F (Φ ω u t) ^ 2 - 2 * c * F (Φ ω u t)) P := h2.sub (h1.const_mul _)
  rw [e, integral_add h3 (integrable_const _), integral_sub h2 (h1.const_mul _), integral_const_mul, integral_const, probReal_univ, one_smul] at h0
  change 0 ≤ flowAverage Φ P t (fun v => F v ^ 2) u - 2 * c * c + c ^ 2 at h0
  change c ^ 2 ≤ _
  linarith only [h0, sq c]

end Phi44Eps.Proofs.Regularises
