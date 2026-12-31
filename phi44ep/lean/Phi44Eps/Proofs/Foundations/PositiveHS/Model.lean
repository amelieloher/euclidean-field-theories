module

public import Phi44Eps.Statements.Foundations.FndB.Stationary
import Phi44Eps.Proofs.Foundations.DiffusionGradient.Flow
import Phi44Eps.Proofs.Foundations.DiffusionGradient.Main
import Phi44Eps.Proofs.Foundations.Reversible.DriverLaw
import Phi44Eps.Proofs.Foundations.Noise.Brownian
import Phi44Eps.Proofs.Foundations.PositiveHS.Drift
import Phi44Eps.Proofs.Foundations.Semigroup.Main
import Phi44Eps.Proofs.Foundations.SemigroupOfDynamics.Main
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The means of the tangent flow

`IsModel` collects the flow `Φ` of the diffusion with the energy `V` and the matrices `𝒦 = D Jᵀ D⁻¹` of paper `paper/phi44eps.tex`, lines 8136–8143. With `P_t f` the mean over the flow:
* `IsModel.gradient`: `D ∂P_t g (k) = E[𝒦(t) D ∂g(k(t))]`; for `g(k) = ⟨v, D⁻¹ k⟩` this is `E[𝒦(t)] v`;
* `IsModel.mean_add`: `E[𝒦(s+r)] v = E[𝒦(s) (E[𝒦(r)] v)(k(s))]`, the gradient of `P_{s+r} = P_s P_r`. It replaces the Markov property at line 8153.

The proofs of `memLp_gibbs` and `flowAverage_add` are those of `Proofs/Foundations/Regularises/Averages.lean`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Matrix

namespace Phi44Eps.Proofs.PositiveHS

open Reversible _root_.Phi44Eps.Proofs.DiffusionGradient

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A white noise all of whose paths are continuous. -/
public theorem exists_noise (X : Type) [Fintype X] : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : X → ℝ≥0 → Ω → ℝ),
    IsProbabilityMeasure P ∧ IsSiteNoise W P ∧ ∀ ω x, Continuous fun t => W x t ω := by
  obtain ⟨P, B, hP, hB, hBm, hBc⟩ := Noise.exists_continuousBrownian
  let Q : Measure (X → ℝ≥0 → ℝ) := Measure.pi fun _ => P
  have hev (i : X) : MeasurePreserving (fun q : X → ℝ≥0 → ℝ => q i) Q P := measurePreserving_eval _ i
  refine ⟨X → ℝ≥0 → ℝ, inferInstance, Q, fun x t q => B t (q x), inferInstance, ⟨fun i => ?_, ?_⟩, fun q x => hBc (q x)⟩
  · exact ⟨⟨fun I => (hB.hasLaw I).fun_comp (hev i).hasLaw⟩, ae_of_all _ fun q => hBc (q i)⟩
  · exact iIndepFun_pi (X := fun _ (ω : ℝ≥0 → ℝ) (t : ℝ≥0) => B t ω) fun _ => (measurable_pi_iff.2 hBm).aemeasurable

/-- The flow of the diffusion with the energy `V` and the matrices `𝒦`, for every sample of the noise. -/
public structure IsModel {Ω : Type} [MeasurableSpace Ω] (B D Pbar : Matrix X X ℝ) (G : (X → ℝ) → Matrix X X ℝ) (V : (X → ℝ) → ℝ) (W : X → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (Φ : Ω → (X → ℝ) → ℝ≥0 → X → ℝ) (K : Ω → (X → ℝ) → ℝ≥0 → Matrix X X ℝ) : Prop where
  mobility : Bᵀ * B = D
  energy : IsPositivePerturbation D Pbar G V
  flow : IsDiffusionFlow B V W Φ P
  start : ∀ ω k, Φ ω k 0 = k
  continuous : ∀ ω, Continuous fun p : (X → ℝ) × ℝ≥0 => Φ ω p.1 p.2
  continuous_tangent : ∀ ω, Continuous fun p : (X → ℝ) × ℝ≥0 => K ω p.1 p.2
  hasFDerivAt : ∀ ω k t, HasFDerivAt (fun v => Φ ω v t) (Matrix.toLin' (D * (K ω k t)ᵀ * D⁻¹)).toContinuousLinearMap k
  bounds : ∀ ω k t x y, 0 ≤ K ω k t x y ∧ K ω k t x y ≤ NormedSpace.exp ((t : ℝ) • (Pbar - 1)) x y
  equation : ∀ ω k (t : ℝ≥0) x y, K ω k t x y = (1 : Matrix X X ℝ) x y + ∫ s in (0 : ℝ)..t, (K ω k s.toNNReal * (D * G (Φ ω k s.toNNReal) - 1)) x y

/-- The mean `E[𝒦(t) | k(0) = k]`. -/
@[expose] public noncomputable def meanTangent {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (K : Ω → (X → ℝ) → ℝ≥0 → Matrix X X ℝ) (t : ℝ≥0) (k : X → ℝ) : Matrix X X ℝ :=
  fun x y => ∫ ω, K ω k t x y ∂P

/-- The linear function `k ↦ ⟨v, D⁻¹ k⟩`. -/
@[expose] public noncomputable def linearForm (D : Matrix X X ℝ) (v k : X → ℝ) : ℝ := v ⬝ᵥ (D⁻¹ *ᵥ k)

public theorem memLp_gibbs {V : (X → ℝ) → ℝ} (hV : IsGibbsEnergy V) {F : (X → ℝ) → ℝ} (hF : HasPolyGrowth F) (hFc : Continuous F) : MemLp F 2 (gibbsMeasure V) := by
  have hprob := hV.isProbabilityMeasure
  refine (memLp_two_iff_integrable_sq hFc.aestronglyMeasurable).2 (integrable_of_growth (integrable_rho_pow hV.moments) ?_ (hFc.pow 2).aestronglyMeasurable)
  simpa only [sq] using growth_mul hF hF

omit [DecidableEq X] in
public theorem isOpenPosMeasure_gibbs {V : (X → ℝ) → ℝ} (hV : Continuous V) : (gibbsMeasure V).IsOpenPosMeasure := by
  refine Measure.AbsolutelyContinuous.isOpenPosMeasure (μ := volume) (withDensity_absolutelyContinuous' ?_ (ae_of_all _ fun φ => ?_))
  · exact (Real.continuous_exp.comp hV.neg).measurable.ennreal_ofReal.aemeasurable
  · exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

namespace IsModel

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B D Pbar : Matrix X X ℝ} {G : (X → ℝ) → Matrix X X ℝ} {V : (X → ℝ) → ℝ}
  {W : X → ℝ≥0 → Ω → ℝ} {Φ : Ω → (X → ℝ) → ℝ≥0 → X → ℝ} {K : Ω → (X → ℝ) → ℝ≥0 → Matrix X X ℝ}

omit [IsProbabilityMeasure P] in
public theorem isUnit_det (h : IsModel B D Pbar G V W P Φ K) : IsUnit B.det := by
  have h1 := Perturbation.isUnit_det h.energy
  rw [← h.mobility, Matrix.det_mul, Matrix.det_transpose] at h1
  exact isUnit_of_mul_isUnit_left h1

omit [IsProbabilityMeasure P] in
public theorem aemeasurable_flow (h : IsModel B D Pbar G V W P Φ K) (k : X → ℝ) (t : ℝ≥0) : AEMeasurable (fun ω => Φ ω k t) P := by
  obtain ⟨S, hS, hid, -⟩ := exists_randomFlow h.isUnit_det h.energy.energy
  have hZ : AEMeasurable (noiseDriver W) P := aemeasurable_noiseDriver h.flow.noise
  have hc : Continuous fun w => S t k w := (hS.continuous t).comp (continuous_const.prodMk continuous_id)
  refine (hc.measurable.comp_aemeasurable hZ).congr ?_
  filter_upwards [ae_continuous_noise h.flow.noise, h.flow.solution] with ω hω hs
  have h1 := hid (noisePath W ω) (noiseDriver W ω) (noiseDriver_apply hω) (Φ ω k) (hs k).2 t
  rw [(hs k).1] at h1
  exact h1.symm

/-- The formula `D ∂P_t g (k) = E[𝒦(t) D ∂g(k(t))]`. -/
public theorem gradient (h : IsModel B D Pbar G V W P Φ K) {g : (X → ℝ) → ℝ} (hg : IsPolyC1 g) (t : ℝ≥0) (k : X → ℝ) (x : X) :
    Integrable (fun ω => (K ω k t *ᵥ (D *ᵥ spinGradient g (Φ ω k t))) x) P ∧
      (D *ᵥ spinGradient (flowAverage Φ P t g) k) x = ∫ ω, (K ω k t *ᵥ (D *ᵥ spinGradient g (Φ ω k t))) x ∂P := by
  have hD := Perturbation.isUnit_det h.energy
  have hDt := Perturbation.transpose_eq h.energy
  have hDi := Perturbation.inv_transpose h.energy
  have h1 (y : X) := ((diffusionGradient X B V h.isUnit_det h.energy.energy Ω P W Φ h.flow).2 g hg).2.1 t k y
  have e (ω : Ω) (y : X) : ∑ z, spinGradient g (Φ ω k t) z * fderiv ℝ (fun v => Φ ω v t) k (Pi.single y 1) z =
      (D⁻¹ *ᵥ (K ω k t *ᵥ (D *ᵥ spinGradient g (Φ ω k t)))) y := by
    rw [(h.hasFDerivAt ω k t).fderiv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have e1 : D⁻¹ * K ω k t * D = (D * (K ω k t)ᵀ * D⁻¹)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hDt, hDi, mul_assoc]
    rw [e1, Matrix.mulVec_transpose]
    change _ = ∑ z, _
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec_single_one]
    rfl
  simp only [e] at h1
  have e2 (ω : Ω) : (K ω k t *ᵥ (D *ᵥ spinGradient g (Φ ω k t))) x = ∑ y, D x y * (D⁻¹ *ᵥ (K ω k t *ᵥ (D *ᵥ spinGradient g (Φ ω k t)))) y := by
    change _ = (D *ᵥ (D⁻¹ *ᵥ (K ω k t *ᵥ (D *ᵥ spinGradient g (Φ ω k t))))) x
    rw [Matrix.mulVec_mulVec _ D D⁻¹, Matrix.mul_nonsing_inv D hD, Matrix.one_mulVec]
  simp only [e2]
  refine ⟨integrable_finsetSum _ fun y _ => (h1 y).1.const_mul _, ?_⟩
  rw [integral_finsetSum _ fun y _ => (h1 y).1.const_mul _]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, ← (h1 y).2]

omit [IsProbabilityMeasure P] in
private theorem linearForm_hasFDerivAt (h : IsModel B D Pbar G V W P Φ K) (v k : X → ℝ) :
    HasFDerivAt (linearForm D v) (∑ x, (D⁻¹ *ᵥ v) x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x) k := by
  have h1 : linearForm D v = ⇑(∑ x, (D⁻¹ *ᵥ v) x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x) := by
    funext k
    rw [linearForm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Perturbation.inv_transpose h.energy, _root_.sum_apply]
    rfl
  rw [h1]
  exact ContinuousLinearMap.hasFDerivAt _

omit [IsProbabilityMeasure P] in
private theorem spinGradient_linearForm (h : IsModel B D Pbar G V W P Φ K) (v k : X → ℝ) : spinGradient (linearForm D v) k = D⁻¹ *ᵥ v := by
  funext x
  rw [spinGradient, (linearForm_hasFDerivAt h v k).fderiv, _root_.sum_apply]
  simp [Pi.single_apply]

omit [IsProbabilityMeasure P] in
public theorem mulVec_gradient_linearForm (h : IsModel B D Pbar G V W P Φ K) (v k : X → ℝ) : D *ᵥ spinGradient (linearForm D v) k = v := by
  rw [spinGradient_linearForm h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv D (Perturbation.isUnit_det h.energy), Matrix.one_mulVec]

omit [IsProbabilityMeasure P] in
public theorem isPolyC1_linearForm (h : IsModel B D Pbar G V W P Φ K) (v : X → ℝ) : IsPolyC1 (linearForm D v) := by
  let L : (X → ℝ) →L[ℝ] ℝ := ∑ x, (D⁻¹ *ᵥ v) x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x
  have h1 (k : X → ℝ) : HasFDerivAt (linearForm D v) L k := linearForm_hasFDerivAt h v k
  have h0 : linearForm D v = ⇑L := by
    funext k
    rw [linearForm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Perturbation.inv_transpose h.energy, _root_.sum_apply]
    rfl
  refine isPolyC1_of_fderiv (h0 ▸ L.contDiff) ⟨‖L‖, 1, fun k => ?_⟩ ⟨‖L‖, 0, fun k => ?_⟩
  · rw [h0, pow_one]
    exact (L.le_opNorm k).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  · rw [(h1 k).fderiv, pow_zero, mul_one]

/-- `P_s P_t f = P_{s+t} f`. -/
private theorem flowAverage_add (h : IsModel B D Pbar G V W P Φ K) {f : (X → ℝ) → ℝ} (hf : IsPolyC1 f) (s t : ℝ≥0) :
    flowAverage Φ P s (flowAverage Φ P t f) = flowAverage Φ P (s + t) f := by
  have hB := h.isUnit_det
  have hV := h.energy.energy
  have instPositiveHSOpenPos := isOpenPosMeasure_gibbs hV.contDiff.continuous
  have hpoly {f : (X → ℝ) → ℝ} (hf : IsPolyC1 f) := ((diffusionGradient X B V hB hV Ω P W Φ h.flow).2 f hf).1
  have hPt := hpoly hf t
  have hf2 := memLp_gibbs hV hf.growth hf.contDiff.continuous
  have hP2 := memLp_gibbs hV hPt.growth hPt.contDiff.continuous
  have hd := (diffusionSemigroupOfDynamics X B V hB hV Ω P W).2 Φ h.flow
  have hs := ((diffusionSemigroupProperties X B V hB hV.contDiff (gibbsMeasure V) rfl hV.isProbabilityMeasure).2 (hf2.toLp f)).2.2.1 s t s.2 t.2
  have he : hP2.toLp (flowAverage Φ P t f) = diffusionSemigroup B (gibbsMeasure V) t (hf2.toLp f) := by
    refine Lp.ext (hP2.coeFn_toLp.trans ?_)
    filter_upwards [hd f hf2 t] with u h using h.2.symm
  refine (Continuous.ae_eq_iff_eq (gibbsMeasure V) (hpoly hPt s).contDiff.continuous (hpoly hf (s + t)).contDiff.continuous).1 ?_
  filter_upwards [hd _ hP2 s, hd f hf2 (s + t)] with u h1 h2
  rw [← h1.2, ← h2.2, he, NNReal.coe_add, hs]

/-! ### The means -/

public theorem integrable_tangent (h : IsModel B D Pbar G V W P Φ K) (t : ℝ≥0) (k : X → ℝ) (x y : X) : Integrable (fun ω => K ω k t x y) P := by
  have h1 := (h.gradient (isPolyC1_linearForm h (Pi.single y 1)) t k x).1
  simp only [mulVec_gradient_linearForm h, Matrix.mulVec_single_one] at h1
  exact h1

omit [Fintype X] [DecidableEq X] [IsProbabilityMeasure P] in
/-- The mean of `𝒦(t) v`. -/
public theorem _root_.Phi44Eps.Proofs.PositiveHS.meanTangent_mulVec [Fintype X] {t : ℝ≥0} {k : X → ℝ} (hi : ∀ x y, Integrable (fun ω => K ω k t x y) P) (v : X → ℝ) (x : X) :
    Integrable (fun ω => (K ω k t *ᵥ v) x) P ∧ (meanTangent P K t k *ᵥ v) x = ∫ ω, (K ω k t *ᵥ v) x ∂P := by
  refine ⟨integrable_finsetSum _ fun y _ => (hi x y).mul_const _, ?_⟩
  simp only [Matrix.mulVec_apply_eq_sum]
  rw [integral_finsetSum _ fun y _ => (hi x y).mul_const _]
  exact Finset.sum_congr rfl fun y _ => (integral_mul_const _ _).symm

/-- `D ∂P_t ψ = E[𝒦(t)] v` for `ψ(k) = ⟨v, D⁻¹ k⟩`. -/
public theorem gradient_linearForm (h : IsModel B D Pbar G V W P Φ K) (v : X → ℝ) (t : ℝ≥0) (k : X → ℝ) :
    D *ᵥ spinGradient (flowAverage Φ P t (linearForm D v)) k = meanTangent P K t k *ᵥ v := by
  funext x
  rw [(h.gradient (isPolyC1_linearForm h v) t k x).2, (meanTangent_mulVec (h.integrable_tangent t k) v x).2]
  simp only [mulVec_gradient_linearForm h]

public theorem isPolyC1_average (h : IsModel B D Pbar G V W P Φ K) {f : (X → ℝ) → ℝ} (hf : IsPolyC1 f) (t : ℝ≥0) : IsPolyC1 (flowAverage Φ P t f) :=
  ((diffusionGradient X B V h.isUnit_det h.energy.energy Ω P W Φ h.flow).2 f hf).1 t

/-- `E[𝒦(s+r)] v = E[𝒦(s) (E[𝒦(r)] v)(k(s))]`. -/
public theorem mean_add (h : IsModel B D Pbar G V W P Φ K) (v : X → ℝ) (s r : ℝ≥0) (k : X → ℝ) (x : X) :
    (meanTangent P K (s + r) k *ᵥ v) x = ∫ ω, (K ω k s *ᵥ (meanTangent P K r (Φ ω k s) *ᵥ v)) x ∂P := by
  rw [← h.gradient_linearForm v (s + r) k, ← flowAverage_add h (isPolyC1_linearForm h v) s r,
    (h.gradient (h.isPolyC1_average (isPolyC1_linearForm h v) r) s k x).2]
  simp only [h.gradient_linearForm v]

end IsModel

end Phi44Eps.Proofs.PositiveHS
