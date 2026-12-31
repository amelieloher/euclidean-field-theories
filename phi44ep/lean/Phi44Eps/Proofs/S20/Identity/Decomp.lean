module

public import Phi44Eps.Defs.S20.Trial
public import Phi44Eps.Proofs.S20.Chain.Functional
public import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Law
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Main
import Phi44Eps.Proofs.Foundations.Regularises.Averages
import Phi44Eps.Proofs.S15.Fluctuations.Size
import Phi44Eps.Proofs.S20.Chain.Kernel
import Phi44Eps.Proofs.S20.Chain.Path
import Phi44Eps.Proofs.S20.Identity.Mean
import Phi44Eps.Proofs.S20.Identity.Path
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S9.Chain.Coarse
import Phi44Eps.Proofs.S9.ChainExists.PairLaw
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The path of a block, given its last observation

Paper `paper/phi44eps.tex`, line 8681. On the levels `-1 ≤ t ≤ K-1` of a block the path of the observations is `Q = L h_{K-1} + V` in `C([0,1])`, with a linear map `L` and a noise `V` that is independent of `h_{K-1}` (`PathData`, `exists_pathData`).
The law of `h_{K-1}` has a positive density. So a continuous function `G` with `E[Ψ(Q) | h_{K-1}] = G(h_{K-1})` is `G(k) = E Ψ(L k + V)` for every `k` (`PathData.eq_mean`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

namespace Phi44Eps.Proofs.LowerIdentity

open LowerChainPath

variable {B : LowerBlock} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}

/-- The path of the observations on the levels of a block is `L h_{K-1} + V` with an independent noise `V`. -/
structure PathData (B : LowerBlock) (P : Measure Ω) (H : ℝ → Ω → B.Fld) (L : B.Fld →L[ℝ] C(unitInterval, TorusSite B.N → ℝ)) (V : Ω → C(unitInterval, TorusSite B.N → ℝ)) : Prop where
  prob : IsProbabilityMeasure P
  noise_meas : Measurable V
  obs_meas : ∀ t, Measurable (H (B.len t))
  indep : IndepFun (H (B.len B.last)) V P
  obs_mom : ∀ n : ℕ, Integrable (fun ω => ‖H (B.len B.last) ω‖ ^ n) P
  noise_mom : ∀ n : ℕ, Integrable (fun ω => ‖V ω‖ ^ n) P
  ac : P.map (H (B.len B.last)) ≪ volume
  open_pos : (P.map (H (B.len B.last))).IsOpenPosMeasure
  path : ∀ᵐ ω ∂P, ∀ t ∈ Icc (-1) B.last, evalAt B t (L (H (B.len B.last) ω) + V ω) = B.path H ω t
  col : ∀ t ∈ Icc (-1) B.last, ∀ y, evalAt B t (L (cutColumn B.N B.ε (B.len B.last) y)) = cutColumn B.N B.ε (B.len t) y

theorem isChainBase_top (N : ℕ) [NeZero N] : IsChainBase (X := TorusSite N) ⊤ 0 := ⟨ENNReal.zero_lt_top, fun _ => rfl⟩

private theorem window_single (N : ℕ) [NeZero N] (ε u : ℝ) (y : TorusSite N) : torusWindowMatrix N ε u ⊤ *ᵥ Pi.single y 1 = cutColumn N ε u y := by
  funext z
  rw [Matrix.mulVec_single_one]
  simp [torusWindowMatrix, torusWindowKernel, torusCutKernelTop, cutColumn]

/-- The law of `h_t`. -/
theorem map_obs (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) (hch : B.IsChain φ H P) (t : ℝ) : P.map (H (B.len t)) = B.obsLaw t :=
  Fluctuations.chain_map_obs hε.le hε1 hg (isChainBase_top B.N) hch ⟨B.len_pos hr t, le_top⟩

/-- A function of `h_t` of polynomial growth is integrable. -/
theorem integrable_obs (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) (hch : B.IsChain φ H P) (t : ℝ) {f : B.Fld → ℝ} (hf : Measurable f) {C : ℝ} {m : ℕ}
    (hb : ∀ k, |f k| ≤ C * (1 + ‖k‖) ^ m) : Integrable (fun ω => f (H (B.len t) ω)) P := by
  have h : Integrable f (P.map (H (B.len t))) := by
    rw [map_obs hε hε1 hg hr hch]
    exact integrable_obsLaw hg.1 _ _ _ hf hb
  exact (integrable_map_measure hf.aestronglyMeasurable (hch.measurable_obs _ ⟨B.len_pos hr t, le_top⟩).aemeasurable).1 h

theorem exists_pathData (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) (hch : B.IsChain φ H P) : ∃ L V, PathData B P H L V := by
  have hP := hch.isProbabilityMeasure
  have hl := last_nonneg (B := B) hε
  have hr0 := B.len_pos hr B.last
  have hru : B.len B.last ≤ B.len (-1) := LowerKernel.len_anti hr (by linarith)
  have hb := isChainBase_top B.N
  have hm (t : ℝ) : Measurable (H (B.len t)) := hch.measurable_obs _ ⟨B.len_pos hr t, le_top⟩
  obtain ⟨hS, hn, hind⟩ := observationChainCoarse B.N B.ε B.g B.lam ⊤ 0 hε.le hε1 hg hb Ω P φ H hch _ hr0 ENNReal.ofReal_lt_top
  have hdet : IsUnit (torusWindowMatrix B.N B.ε (B.len B.last) ⊤).det := (Matrix.isUnit_iff_isUnit_det _).1 hS.isUnit
  obtain ⟨V, hV, hVe, hVm, hVi⟩ := exists_path hn (fun s hs => ((hch.measurable_obs s ⟨hr0.trans_le hs.1, le_top⟩).sub_const 0).sub ((Chain.measurable_mulVec _).comp ((hm B.last).sub_const 0)))
    hru fun u hu => ⟨hu.1, le_top⟩
  have hA (x y : TorusSite B.N) : ContinuousOn (fun u => (torusWindowMatrix B.N B.ε u ⊤ * (torusWindowMatrix B.N B.ε (B.len B.last) ⊤)⁻¹) x y) (Icc (B.len B.last) (B.len (-1))) := by
    simp only [Matrix.mul_apply]
    exact continuousOn_finsetSum _ fun z _ => ((Chain.continuousOn_window hε.le hε1 x z).mono fun u hu => hr0.trans_le hu.1).mul continuousOn_const
  refine ⟨matPath _ hru hA, V, hP, hV, hm, ?_, fun n => ?_, hVm, ?_, ?_, ?_, fun t ht y => ?_⟩
  · have hev : Measurable fun p : B.Fld × (Ioc 0 (B.len B.last) → B.Fld) => p.2 ⟨B.len B.last, hr0, le_rfl⟩ := (measurable_pi_apply _).comp measurable_snd
    exact hVi (hind.comp hev measurable_id)
  · refine integrable_obs hε hε1 hg hr hch B.last (f := fun k => ‖k‖ ^ n) (continuous_norm.pow n).measurable (C := 1) (m := n) fun k => ?_
    rw [abs_of_nonneg (by positivity), one_mul]
    exact pow_le_pow_left₀ (norm_nonneg k) (by linarith) n
  · rw [map_obs hε hε1 hg hr hch]
    exact observationLawDensity B.N B.ε B.g B.lam _ hε.le hε1 hg hr0
  · have h := observationEnergy B.N B.ε B.g B.lam ⊤ 0 _ hε.le hε1 hg hb hr0 ENNReal.ofReal_lt_top
    rw [map_obs hε hε1 hg hr hch, LowerBlock.obsLaw, h.2.2.2.2.1]
    exact Regularises.isOpenPosMeasure_gibbs h.2.2.2.1.continuous
  · filter_upwards [hVe] with ω hω t ht
    rw [evalAt_apply, ContinuousMap.add_apply, hω, matPath_apply, seg_lev hr ht, coarseNoise, sub_zero, sub_zero, add_sub_cancel]
    rfl
  · rw [evalAt_apply, matPath_apply, seg_lev hr ht, ← window_single B.N B.ε (B.len B.last), Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, window_single]

namespace PathData

variable {L : B.Fld →L[ℝ] C(unitInterval, TorusSite B.N → ℝ)} {V : Ω → C(unitInterval, TorusSite B.N → ℝ)} (h : PathData B P H L V)
include h

theorem prob_noise : IsProbabilityMeasure (P.map V) :=
  have _hP := h.prob
  (Measure.isProbabilityMeasure_map_iff h.noise_meas.aemeasurable).2 inferInstance

theorem mom_noise (n : ℕ) : Integrable (fun v => ‖v‖ ^ n) (P.map V) :=
  (integrable_map_measure (continuous_norm.pow n).aestronglyMeasurable h.noise_meas.aemeasurable).2 (h.noise_mom n)

theorem measurable_sum : Measurable fun ω => L (H (B.len B.last) ω) + V ω := (L.continuous.measurable.comp (h.obs_meas _)).add h.noise_meas

/-- Functionals of the path of polynomial growth are integrable. -/
theorem integrable {Ψ : C(unitInterval, TorusSite B.N → ℝ) → ℝ} (hΨ : Measurable Ψ) {C : ℝ} {m : ℕ} (hb : ∀ q, |Ψ q| ≤ C * (1 + ‖q‖) ^ m) :
    Integrable (fun ω => Ψ (L (H (B.len B.last) ω) + V ω)) P := by
  have hP := h.prob
  have hQ := h.measurable_sum
  have h1 (n : ℕ) : Integrable (fun ω => ‖L (H (B.len B.last) ω) + V ω‖ ^ n) P := by
    refine ((((h.obs_mom n).const_mul (‖L‖ ^ n)).add (h.noise_mom n)).const_mul (2 ^ (n - 1))).mono' (hQ.norm.pow_const n).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add_left (L.le_opNorm _) _)) n).trans ((add_pow_le (by positivity) (norm_nonneg _) n).trans_eq ?_)
    rw [mul_pow]
    rfl
  exact ((integrable_add_pow (fun ω => norm_nonneg _) hQ.norm.aestronglyMeasurable h1 zero_le_one m).const_mul C).mono' (hΨ.comp hQ).aestronglyMeasurable (.of_forall fun ω => hb _)

/-- Two continuous functions of `h_{K-1}` that agree almost surely are equal. -/
theorem eq_of_ae {G G' : B.Fld → ℝ} (hG : Continuous G) (hG' : Continuous G') (he : (fun ω => G (H (B.len B.last) ω)) =ᵐ[P] fun ω => G' (H (B.len B.last) ω)) : G = G' := by
  have h1 := h.open_pos
  refine (Continuous.ae_eq_iff_eq (P.map (H (B.len B.last))) hG hG').1 ?_
  exact (ae_map_iff (h.obs_meas _).aemeasurable (measurableSet_eq_fun hG.measurable hG'.measurable)).2 he

/-- The mean of a functional of the path given `h_{K-1}`. -/
theorem condExp_eq {Ψ : C(unitInterval, TorusSite B.N → ℝ) → ℝ} (hΨ : Measurable Ψ) (hi : Integrable (fun ω => Ψ (L (H (B.len B.last) ω) + V ω)) P) :
    P[fun ω => Ψ (L (H (B.len B.last) ω) + V ω) | MeasurableSpace.comap (H (B.len B.last)) inferInstance] =ᵐ[P] fun ω => ∫ v, Ψ (L (H (B.len B.last) ω) + v) ∂P.map V := by
  have hP := h.prob
  have hs : Continuous fun p : B.Fld × C(unitInterval, TorusSite B.N → ℝ) => L p.1 + p.2 := by fun_prop
  exact condExp_indep (h.obs_meas _) h.noise_meas h.indep (F := fun p => Ψ (L p.1 + p.2)) (hΨ.comp hs.measurable) hi

/-- A continuous version of the mean given `h_{K-1}` is the Gaussian mean, for every value of `h_{K-1}`. -/
theorem eq_mean {Ψ : C(unitInterval, TorusSite B.N → ℝ) → ℝ} {C : ℝ} {m : ℕ} (hΨ : PolyLip C m Ψ) {G : B.Fld → ℝ} (hG : Continuous G)
    (he : P[fun ω => Ψ (L (H (B.len B.last) ω) + V ω) | MeasurableSpace.comap (H (B.len B.last)) inferInstance] =ᵐ[P] fun ω => G (H (B.len B.last) ω)) (k : B.Fld) :
    G k = ∫ v, Ψ (L k + v) ∂P.map V := by
  have hP := h.prob_noise
  have hc := hΨ.locallyLipschitz.continuous
  obtain ⟨_, _, -, hG', -⟩ := exists_growth (polyLipschitz_mean L hΨ h.mom_noise)
  exact congrFun (h.eq_of_ae hG hG' (he.symm.trans (h.condExp_eq hc.measurable (h.integrable hc.measurable hΨ.growth)))) k

end PathData

end Phi44Eps.Proofs.LowerIdentity
