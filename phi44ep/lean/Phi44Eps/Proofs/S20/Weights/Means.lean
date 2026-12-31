module

public import Phi44Eps.Proofs.S20.Weights.Setting
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.S9.Chain.Coarse
import Phi44Eps.Proofs.S15.Fluctuations.Size
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S20.Chain.Coarse
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Size
import Mathlib.Analysis.Calculus.LineDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Means along the chain, as integrals of nonnegative functions

Paper `paper/phi44eps.tex`, e.lower.chain (line 8681) and the proof of Lemma 20.6(i) (line 8886). Two disintegrations of the joint law of two observations are used.
* `lintegral_fine`: given `h_s` the observation `h_t`, `s ≤ t`, has the law `stepLaw s t h_s`.
* `lintegral_coarse`: given `h_t` the observation `h_s` is `A h_t + ζ` with a Gaussian `ζ` that is independent of `h_t`; this is the law in `coarseMean`. With Jensen's inequality the mean of `(E[f(h_s) | h_t])² g(h_t)` is at most that of `f(h_s)² g(h_t)` (`lintegral_back_sq_le`).

All integrals are lower integrals, so no integrability is needed. `integrable_sq_tilde` says that `w̃(x)²` is integrable for a trial function: `w̃` grows at most polynomially, and `|h_t(z)| ≤ C ρ_t(0)`, whose moments are finite.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.MovingWeights

variable {S : StaticConstants} {G : GoodTorusConstants} {c C : ℝ} {B : LowerBlock} {R : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}

theorem mem_chainLengths (hB : Facts S G c C B R) (t : ℝ) : B.len t ∈ chainLengths ⊤ := mem_chainLengths_top.2 (B.len_pos hB.r_pos t)

private theorem base : IsChainBase (⊤ : ℝ≥0∞) (0 : B.Fld) := ⟨ENNReal.zero_lt_top, fun _ => rfl⟩

/-- The law of `h_t`. -/
theorem lintegral_obs (hB : Facts S G c C B R) (hch : B.IsChain φ H P) (t : ℝ) {u : B.Fld → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ ω, u (H (B.len t) ω) ∂P = ∫⁻ k, u k ∂B.obsLaw t := by
  have hr := mem_chainLengths hB t
  rw [LowerBlock.obsLaw, ← Fluctuations.chain_map_obs hB.ε_pos.le hB.ε_le hB.param base hch hr, lintegral_map hu (hch.measurable_obs _ hr)]

/-- Given `h_s` the observation `h_t` has the law `stepLaw s t h_s`, for `s ≤ t`. -/
theorem lintegral_fine (hB : Facts S G c C B R) (hch : B.IsChain φ H P) {s t : ℝ} (hst : s ≤ t) {u v : B.Fld → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v) :
    ∫⁻ ω, u (H (B.len s) ω) * v (H (B.len t) ω) ∂P = ∫⁻ k, u k * ∫⁻ k', v k' ∂B.stepLaw s t k ∂B.obsLaw s := by
  have hs := mem_chainLengths hB s
  have ht := mem_chainLengths hB t
  have h1 := ObsLaws.joint_law hB.ε_pos.le hB.ε_le hB.param base hch ht.1 (LowerKernel.len_anti hB.r_pos hst) hs.2
  have h2 := congrArg (fun μ : Measure (B.Fld × B.Fld × B.Fld) => ∫⁻ p, u p.1 * v p.2.2 ∂μ) h1
  have hm := (hch.measurable_obs _ hs).prodMk (hch.measurable_field.prodMk (hch.measurable_obs _ ht))
  have huv : Measurable fun p : B.Fld × B.Fld × B.Fld => u p.1 * v p.2.2 := (hu.comp measurable_fst).mul (hv.comp (measurable_snd.comp measurable_snd))
  simp only [lintegral_map huv hm] at h2
  rw [h2, Measure.lintegral_bind (ObsLaws.measurable_pairLaw_mk hB.param.1 _ hs.1).aemeasurable huv.aemeasurable]
  refine lintegral_congr fun k => ?_
  rw [lintegral_map huv measurable_prodMk_left]
  change ∫⁻ a : B.Fld × B.Fld, u k * v a.2 ∂_ = _
  rw [LowerBlock.stepLaw, torusObsLaw, lintegral_map hv measurable_snd]
  exact lintegral_const_mul _ (hv.comp measurable_snd)

/-- The Gaussian law in `coarseMean`, for the levels `s ≤ t`. -/
@[expose] noncomputable def backNoise (B : LowerBlock) (s t : ℝ) : Measure B.Fld :=
  centredGaussian (torusWindowMatrix B.N B.ε (B.len s) ⊤ - torusWindowMatrix B.N B.ε (B.len s) ⊤ * (torusWindowMatrix B.N B.ε (B.len t) ⊤)⁻¹ * torusWindowMatrix B.N B.ε (B.len s) ⊤)

/-- The matrix `D_s D_t⁻¹` in `coarseMean`. -/
@[expose] noncomputable def backMatrix (B : LowerBlock) (s t : ℝ) : B.Mat := torusWindowMatrix B.N B.ε (B.len s) ⊤ * (torusWindowMatrix B.N B.ε (B.len t) ⊤)⁻¹

theorem back_eq (s t : ℝ) (f : B.Fld → ℝ) (k : B.Fld) : B.back s t f k = ∫ z, f (backMatrix B s t *ᵥ k + z) ∂backNoise B s t := rfl

private theorem isProbabilityMeasure_backNoise (B : LowerBlock) (s t : ℝ) : IsProbabilityMeasure (backNoise B s t) :=
  have h := ObsEnergy.isGaussian_centredGaussian (torusWindowMatrix B.N B.ε (B.len s) ⊤ -
    torusWindowMatrix B.N B.ε (B.len s) ⊤ * (torusWindowMatrix B.N B.ε (B.len t) ⊤)⁻¹ * torusWindowMatrix B.N B.ε (B.len s) ⊤)
  h.toIsProbabilityMeasure

private theorem measurable_shift (A : B.Mat) : Measurable fun p : B.Fld × B.Fld => A *ᵥ p.1 + p.2 :=
  ((Chain.measurable_mulVec A).comp measurable_fst).add measurable_snd

theorem measurable_back (s t : ℝ) {f : B.Fld → ℝ} (hf : Measurable f) : Measurable (B.back s t f) := by
  have hP := isProbabilityMeasure_backNoise B s t
  have h : StronglyMeasurable fun k => ∫ z, f (backMatrix B s t *ᵥ k + z) ∂backNoise B s t :=
    (hf.comp (measurable_shift (backMatrix B s t))).stronglyMeasurable.integral_prod_right'
  exact h.measurable

/-- `h_s = D_s D_t⁻¹ h_t + ζ` with a Gaussian `ζ` that is independent of `h_t` (e.lower.chain, line 8681). -/
theorem lintegral_coarse (hB : Facts S G c C B R) (hch : B.IsChain φ H P) {s t : ℝ} (hst : s ≤ t) {u v : B.Fld → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v) :
    ∫⁻ ω, v (H (B.len t) ω) * u (H (B.len s) ω) ∂P = ∫⁻ ω, v (H (B.len t) ω) * ∫⁻ z, u (backMatrix B s t *ᵥ H (B.len t) ω + z) ∂backNoise B s t ∂P := by
  have hP := hch.isProbabilityMeasure
  have hN := isProbabilityMeasure_backNoise B s t
  have hs := mem_chainLengths hB s
  have ht := mem_chainLengths hB t
  have hHs := hch.measurable_obs _ hs
  have hHt := hch.measurable_obs _ ht
  obtain ⟨-, hn, hind⟩ := observationChainCoarse B.N B.ε B.g B.lam ⊤ 0 hB.ε_pos.le hB.ε_le hB.param base Ω P φ H hch _ ht.1 ENNReal.ofReal_lt_top
  have hsc : B.len s ∈ coarseLengths (B.len t) ⊤ := ⟨LowerKernel.len_anti hB.r_pos hst, le_top⟩
  set Z := coarseNoise B.N B.ε (B.len t) ⊤ 0 H (B.len s) with hZdef
  have hZ : Measurable Z := (hHs.sub_const 0).sub ((Chain.measurable_mulVec _).comp (hHt.sub_const 0))
  have hZe (ω : Ω) : backMatrix B s t *ᵥ H (B.len t) ω + Z ω = H (B.len s) ω := by
    rw [hZdef, coarseNoise, sub_zero, sub_zero, ← backMatrix, add_sub_cancel]
  have hlaw : P.map Z = backNoise B s t := by
    rw [(LowerChainPath.map_noise hn hsc hZ).2, max_self]
    rfl
  have hin : IndepFun (H (B.len t)) Z P := hind.comp (φ := fun w : B.Fld × (Set.Ioc 0 (B.len t) → B.Fld) => w.2 ⟨B.len t, ht.1, le_rfl⟩)
    (ψ := fun w : coarseLengths (B.len t) ⊤ → B.Fld => w ⟨B.len s, hsc⟩) ((measurable_pi_apply _).comp measurable_snd) (measurable_pi_apply _)
  have hprod := hin.map_prod_eq_prod_map_map hHt.aemeasurable hZ.aemeasurable
  rw [hlaw] at hprod
  have hF : Measurable fun p : B.Fld × B.Fld => v p.1 * u (backMatrix B s t *ᵥ p.1 + p.2) := (hv.comp measurable_fst).mul (hu.comp (measurable_shift _))
  have h1 : ∫⁻ ω, v (H (B.len t) ω) * u (H (B.len s) ω) ∂P = ∫⁻ p, v p.1 * u (backMatrix B s t *ᵥ p.1 + p.2) ∂(P.map (H (B.len t))).prod (backNoise B s t) := by
    rw [← hprod, lintegral_map hF (hHt.prodMk hZ)]
    simp only [hZe]
  have hG : Measurable fun k : B.Fld => ∫⁻ z, v k * u (backMatrix B s t *ᵥ k + z) ∂backNoise B s t := hF.lintegral_prod_right'
  rw [h1, lintegral_prod _ hF.aemeasurable, lintegral_map hG hHt]
  exact lintegral_congr fun ω => lintegral_const_mul _ (hu.comp ((measurable_shift _).comp measurable_prodMk_left))

/-- Jensen's inequality for the square of a mean, without integrability. -/
private theorem ofReal_sq_integral_le {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f) :
    ENNReal.ofReal ((∫ x, f x ∂μ) ^ 2) ≤ ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
  by_cases h : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ = ⊤
  · rw [h]; exact le_top
  have h2 : Integrable (fun x => f x ^ 2) μ :=
    ⟨(hf.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg _)).2 (lt_top_iff_ne_top.2 h)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (.of_forall fun x => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 h2
  have h4 := variance_nonneg f μ
  rw [variance_eq_sub h3] at h4
  simpa using h4

/-- The mean of `(E[f(h_s) | h_t])² v(h_t)` is at most that of `f(h_s)² v(h_t)`. -/
theorem lintegral_back_sq_le (hB : Facts S G c C B R) (hch : B.IsChain φ H P) {s t : ℝ} (hst : s ≤ t) {f : B.Fld → ℝ} (hf : Measurable f) {v : B.Fld → ℝ≥0∞} (hv : Measurable v) :
    ∫⁻ ω, v (H (B.len t) ω) * ENNReal.ofReal (B.back s t f (H (B.len t) ω) ^ 2) ∂P ≤ ∫⁻ k, ENNReal.ofReal (f k ^ 2) * ∫⁻ k', v k' ∂B.stepLaw s t k ∂B.obsLaw s := by
  have hP := isProbabilityMeasure_backNoise B s t
  have hf2 : Measurable fun k => ENNReal.ofReal (f k ^ 2) := (hf.pow_const 2).ennreal_ofReal
  rw [← lintegral_fine hB hch hst hf2 hv]
  simp only [mul_comm (ENNReal.ofReal (f _ ^ 2))]
  rw [lintegral_coarse hB hch hst hf2 hv]
  refine lintegral_mono fun ω => mul_le_mul_right ?_ _
  exact ofReal_sq_integral_le (backNoise B s t) (hf.comp ((measurable_shift (backMatrix B s t)).comp measurable_prodMk_left))

/-! ### Trial functions -/

theorem measurable_tilde {F : B.Fld → ℝ} (hF : IsTrialFunction F) (t : ℝ) (x : TorusSite B.N) : Measurable fun k => B.tilde t F k x :=
  (measurable_lineDeriv hF.differentiable.continuous).const_add _

private theorem abs_polyLipschitz_le {X : Type*} [Fintype X] {F : (X → ℝ) → ℝ} (h : PolyLipschitz F) : ∃ (a : ℝ) (m : ℕ), 0 ≤ a ∧ ∀ k, |F k| ≤ a * (1 + ‖k‖) ^ m := by
  obtain ⟨A, m, h⟩ := h
  refine ⟨|F 0| + |A|, m + 1, by positivity, fun k => ?_⟩
  have h1 := h k 0
  rw [norm_zero, add_zero, sub_zero] at h1
  have h2 : |F k| ≤ |F 0| + |F k - F 0| := by
    have := abs_add_le (F 0) (F k - F 0)
    rwa [add_sub_cancel] at this
  have h0 : 0 ≤ ‖k‖ := norm_nonneg k
  have h3 : 1 ≤ (1 + ‖k‖) ^ (m + 1) := one_le_pow₀ (by linarith)
  have h4 : A * (1 + ‖k‖) ^ m * ‖k‖ ≤ |A| * (1 + ‖k‖) ^ (m + 1) := by
    rw [pow_succ, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)) (by linarith) h0 (by positivity)
  calc |F k| ≤ |F 0| * (1 + ‖k‖) ^ (m + 1) + |A| * (1 + ‖k‖) ^ (m + 1) := h2.trans (add_le_add (le_mul_of_one_le_right (abs_nonneg _) h3) (h1.trans h4))
    _ = _ := by ring

/-- `w̃(x)` grows at most polynomially. -/
private theorem abs_tilde_le {F : B.Fld → ℝ} (hF : IsTrialFunction F) (t : ℝ) (x : TorusSite B.N) : ∃ (a : ℝ) (m : ℕ), 0 ≤ a ∧ ∀ k, |B.tilde t F k x| ≤ a * (1 + ‖k‖) ^ m := by
  choose a m ha h using fun y => abs_polyLipschitz_le (hF.gradient y)
  set e : B.Fld := cutColumn B.N B.ε (B.len t) x with he
  refine ⟨|zeroWave B.N x| + ∑ y, |e y| * a y, ∑ y, m y, add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) (ha y)), fun k => ?_⟩
  have h0 : 1 ≤ 1 + ‖k‖ := le_add_of_nonneg_right (norm_nonneg k)
  have h1 : B.grad t F k x = ∑ y, e y * spinGradient F k y := by
    rw [LowerBlock.grad, obsGradient, ← he, (hF.differentiable k).lineDeriv_eq_fderiv]
    conv_lhs => rw [← Finset.univ_sum_single e]
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h2 : (Pi.single y (e y) : B.Fld) = e y • Pi.single y 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h2, map_smul, smul_eq_mul, spinGradient]
  rw [LowerBlock.tilde, h1, add_mul, Finset.sum_mul]
  refine (abs_add_le _ _).trans (add_le_add (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ h0)) ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)))
  rw [abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((h y k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h0 ?_) (ha y))) (abs_nonneg _)
  exact Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)

/-- The observation is bounded by its weight at one site. -/
private theorem one_add_norm_le (hr : 0 < B.r₀) (t : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ k : B.Fld, 1 + ‖k‖ ≤ K * B.ρ t k 0 := by
  have hl := B.len_pos hr t
  have h0 (z : TorusSite B.N) : 0 ≤ B.len t ^ (-((3 + alphaExp B.ε) / 2)) * (1 + torusNorm (z - 0) / B.len t) :=
    mul_nonneg (Real.rpow_nonneg hl.le _) (add_nonneg zero_le_one (div_nonneg (norm_nonneg _) hl.le))
  set K : ℝ := ∑ z : TorusSite B.N, B.len t ^ (-((3 + alphaExp B.ε) / 2)) * (1 + torusNorm (z - 0) / B.len t)
  have hK : 0 ≤ K := Finset.sum_nonneg fun z _ => h0 z
  refine ⟨1 + K, by positivity, fun k => ?_⟩
  have hA : 0 ≤ torusSourceAmplitude B.N B.ε (B.len t) 0 k := amplitudeFrom_nonneg hl fun _ => norm_nonneg _
  have h1 : ‖k‖ ≤ torusSourceAmplitude B.N B.ε (B.len t) 0 k * K := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hA hK)).2 fun z => ?_
    refine (abs_le_amplitudeFrom (ε := B.ε) (ρ := fun z : TorusSite B.N => torusNorm (z - 0)) hl (fun z => LowerKernel.torusNorm_nonneg _) (Set.finite_range _).bddAbove z).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun z _ => h0 z) (Finset.mem_univ z)) hA
  rw [LowerBlock.ρ]
  nlinarith

/-- `w̃(x)²` is integrable for a trial function. -/
theorem integrable_sq_tilde (hc : 0 < c) (hB : Facts S G c C B R) {t : ℝ} (ht : t ∈ Set.Icc (-1) B.last) {F : B.Fld → ℝ} (hF : IsTrialFunction F) (x : TorusSite B.N) :
    Integrable (fun k => B.tilde t F k x ^ 2) (B.obsLaw t) := by
  obtain ⟨a, m, ha, h⟩ := abs_tilde_le hF t x
  obtain ⟨K, hK, hk⟩ := one_add_norm_le hB.r_pos t
  obtain ⟨_, _, hs⟩ := exists_size G hc (C := C) (m * 2)
  refine ((hs S B R hB t ht.1 ht.2 0).2.1.const_mul ((a * K ^ m) ^ 2)).mono' ((measurable_tilde hF t x).pow_const 2).aestronglyMeasurable (.of_forall fun k => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) ((h k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hk k) m) ha)) 2).trans_eq ?_
  rw [mul_pow K, pow_mul]
  ring

end Phi44Eps.Proofs.MovingWeights
