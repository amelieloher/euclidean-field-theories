module

public import Phi44Eps.Statements.S16.Noise
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Variance.Gradient
import Phi44Eps.Proofs.S16.Variance.Interval
import Phi44Eps.Proofs.S16.Variance.Limit
import Phi44Eps.Proofs.S16.Variance.Mixture
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The variance along the observations (Lemma 16.7)

Paper `paper/phi44eps.tex`, `l.obs.variance` (line 6464) and line 6480. The targets are `varianceAlongObservations` and `covarianceAlongObservations`. The variance of `F` is the mean of `var_{r,h_r}(F)` and the variance of
`E_{r,h_r}[F]`. The latter is the integral over the lengths from `r` to `r'` and the variance of `E_{r',h_{r'}}[F]`. This is zero for `r' = R < ∞`, since `h_R = h`, and tends to zero for `r' → ∞` if `R = ∞`. The formula for
the covariance follows by polarisation.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs

namespace ObsVariance

variable {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld}

/-- For `R = ∞` the variance of the conditional mean tends to zero. -/
private theorem tendsto_meanVar_top (hM : M.IsAdmissible) (hb : IsChainBase ⊤ h) {F : M.Fld × M.Fld → ℝ} (hF : MemLp F 2 (M.fieldEtaLaw ⊤ h)) :
    Tendsto (meanVar M ⊤ h F) atTop (𝓝 0) := by
  obtain rfl := hb.source_eq_zero rfl
  obtain ⟨u, hu⟩ := exists_approx hM hF
  have h0 : Tendsto (fun n : ℕ => 2 * ((n + 1 : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using (h1.pow 2).const_mul 2
  refine Metric.tendsto_atTop.2 fun e he => ?_
  obtain ⟨n, hn⟩ := (h0.eventually (gt_mem_nhds (half_pos he))).exists
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((tendsto_meanVar hM (u n)).eventually (gt_mem_nhds (show (0 : ℝ) < e / 4 by positivity)))
  refine ⟨max T M.s₀, fun t ht => ?_⟩
  have hts : M.s₀ ≤ t := (le_max_right _ _).trans ht
  have h1 := (abs_le.1 (abs_meanVar_sub_le hM hb hts le_top hF (hu n).1 one_pos)).2
  have h2 := (meanVar_le hM hb hts le_top (hF.sub (hu n).1)).trans (hu n).2
  have h3 := hT t ((le_max_left _ _).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (meanVar_nonneg F)]
  rw [inv_one] at h1
  linarith

/-- For `r' = R` the variance of the conditional mean is zero. -/
private theorem meanVar_self (hM : M.IsAdmissible) {r : ℝ} (hr : 0 < r) (F : M.Fld × M.Fld → ℝ) : meanVar M (.ofReal r) h F r = 0 := by
  have e : M.obsLaw r (.ofReal r) h = Measure.dirac h := ObsLaws.obsLaw_self hM.param.1 hr h
  rw [meanVar, e, variance_dirac]

/-- The variance of the conditional mean as an integral over the lengths. -/
private theorem meanVar_eq (hM : M.IsAdmissible) (hb : M.IsBase R h) {r : ℝ} (hr : M.s₀ < r) (hR : .ofReal r ≤ R) {F : M.Fld × M.Fld → ℝ} (hF : MemLp F 2 (M.fieldEtaLaw R h)) :
    IntegrableOn (scaleRate M R h F) (coarseLengths r R) ∧ ∫ t in coarseLengths r R, scaleRate M R h F t = meanVar M R h F r := by
  have hr0 := hM.s₀_pos.trans hr
  rcases eq_or_ne R ⊤ with rfl | hT
  · have e : coarseLengths r ⊤ = Ici r := by
      ext t
      simp [coarseLengths]
    have i (r' : ℝ) (h1 : r ≤ r') := interval_identity hM hb hr h1 le_top hF
    have hi : IntegrableOn (scaleRate M ⊤ h F) (Ioi r) := by
      refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (meanVar M ⊤ h F r) r (l := atTop) (b := fun n : ℕ => max r n) (fun n => (i _ (le_max_left _ _)).1)
        (tendsto_atTop_mono (fun n => le_max_right _ _) tendsto_natCast_atTop_atTop) (.of_forall fun n => ?_)
      rw [intervalIntegral.integral_of_le (le_max_left _ _), setIntegral_congr_fun measurableSet_Ioc fun t ht => Real.norm_of_nonneg (scaleRate_nonneg hM (hr.trans ht.1) F),
        (i _ (le_max_left _ _)).2]
      exact sub_le_self _ (meanVar_nonneg F)
    rw [e, integral_Ici_eq_integral_Ioi]
    refine ⟨(integrableOn_Ici_iff_integrableOn_Ioi).2 hi, tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi r hi tendsto_id) ?_⟩
    have h1 := (tendsto_const_nhds (x := meanVar M ⊤ h F r)).sub (tendsto_meanVar_top hM hb.chain hF)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop r] with t ht
    exact ((intervalIntegral.integral_of_le ht).trans (i t ht).2).symm
  · obtain ⟨S, hS, rfl⟩ : ∃ S : ℝ, 0 ≤ S ∧ R = .ofReal S := ⟨R.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hT).symm⟩
    have hrS : r ≤ S := (ENNReal.ofReal_le_ofReal_iff hS).1 hR
    have e : coarseLengths r (.ofReal S) = Icc r S := by
      ext t
      simp [coarseLengths, ENNReal.ofReal_le_ofReal_iff hS]
    obtain ⟨h1, h2⟩ := interval_identity hM hb hr hrS le_rfl hF
    rw [e, integral_Icc_eq_integral_Ioc]
    refine ⟨(integrableOn_Icc_iff_integrableOn_Ioc).2 h1, ?_⟩
    rw [h2, meanVar_self hM (hr0.trans_le hrS), sub_zero]

end ObsVariance

open ObsVariance

/-- **Variance along the observations** (`Phi44Eps.VarianceAlongObservations.Stmt`, line 6464). -/
theorem varianceAlongObservations : Phi44Eps.VarianceAlongObservations.Stmt := by
  intro M hM R h hb r hr hR F hF G
  obtain ⟨h1, h2⟩ := variance_eq hM hb.chain hr.le hR hF
  obtain ⟨h3, h4⟩ := meanVar_eq hM hb hr hR hF
  refine ⟨h1, fun t ht => integrable_gradVec hM hb (hr.trans_le ht.1) ht.2 hF, h3, h2.trans ?_⟩
  rw [← h4]
  rfl

private theorem dot_polar {N : ℕ} [NeZero N] (a b : TorusField N) : a ⬝ᵥ b = 1 / 4 * (sqNorm (a + b) - sqNorm (a - b)) := by
  simp only [sqNorm, dotProduct, ← Finset.sum_sub_distrib, Finset.mul_sum, Pi.add_apply, Pi.sub_apply]
  exact Finset.sum_congr rfl fun x _ => by ring

private theorem cov_polar {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f f' : Ω → ℝ} (hf : MemLp f 2 μ) (hf' : MemLp f' 2 μ) :
    cov[f, f'; μ] = 1 / 4 * (Var[f + f'; μ] - Var[f - f'; μ]) := by
  rw [variance_add hf hf', variance_sub hf hf']
  ring

/-- **Covariance along the observations** (`Phi44Eps.CovarianceAlongObservations.Stmt`, line 6480). -/
theorem covarianceAlongObservations : Phi44Eps.CovarianceAlongObservations.Stmt := by
  intro M hM R h hb r hr hR F F' hF hF' G
  have hP := isProbabilityMeasure_fieldEtaLaw hM R h
  obtain ⟨a1, a2, a3, a4⟩ := varianceAlongObservations M hM R h hb r hr hR (F + F') (hF.add hF')
  obtain ⟨b1, b2, b3, b4⟩ := varianceAlongObservations M hM R h hb r hr hR (F - F') (hF.sub hF')
  have e (t : ℝ) (ht : t ∈ coarseLengths r R) : G t =ᵐ[M.obsLaw t R h] fun k =>
      1 / 4 * (sqNorm (M.smooth t *ᵥ M.meanGradPair (.ofReal t) (F + F') k) - sqNorm (M.smooth t *ᵥ M.meanGradPair (.ofReal t) (F - F') k)) := by
    have ht' := hr.trans_le ht.1
    filter_upwards [ae_memLp_fieldEtaLaw hM hb.chain ht'.le ht.2 hF, ae_memLp_fieldEtaLaw hM hb.chain ht'.le ht.2 hF'] with k hk hk'
    have h1 := gradVec_add hM ht' hk hk'
    have h2 := gradVec_sub hM ht' hk hk'
    simp only [gradVec] at h1 h2
    rw [h1, h2]
    exact dot_polar _ _
  have e' : (fun k => cov[F, F'; M.fieldEtaLaw (.ofReal r) k]) =ᵐ[M.obsLaw r R h] fun k =>
      1 / 4 * (Var[F + F'; M.fieldEtaLaw (.ofReal r) k] - Var[F - F'; M.fieldEtaLaw (.ofReal r) k]) := by
    filter_upwards [ae_memLp_fieldEtaLaw hM hb.chain hr.le hR hF, ae_memLp_fieldEtaLaw hM hb.chain hr.le hR hF'] with k hk hk'
    have := isProbabilityMeasure_fieldEtaLaw hM (.ofReal r) k
    exact cov_polar hk hk'
  have mS : MeasurableSet (coarseLengths r R) :=
    (measurableSet_Ici (a := r)).inter (ENNReal.measurable_ofReal measurableSet_Iic)
  have e'' (t : ℝ) (ht : t ∈ coarseLengths r R) : M.α * M.d t * (∫ k, G t k ∂M.obsLaw t R h) / t =
      1 / 4 * (M.α * M.d t * (∫ k, sqNorm (M.smooth t *ᵥ M.meanGradPair (.ofReal t) (F + F') k) ∂M.obsLaw t R h) / t -
        M.α * M.d t * (∫ k, sqNorm (M.smooth t *ᵥ M.meanGradPair (.ofReal t) (F - F') k) ∂M.obsLaw t R h) / t) := by
    rw [integral_congr_ae (e t ht), integral_const_mul, integral_sub (a2 t ht) (b2 t ht)]
    ring
  refine ⟨((a1.sub b1).const_mul (1 / 4)).congr e'.symm, fun t ht => (((a2 t ht).sub (b2 t ht)).const_mul (1 / 4)).congr (e t ht).symm,
    (integrableOn_congr_fun e'' mS).2 ((a3.sub b3).const_mul (1 / 4)), ?_⟩
  rw [setIntegral_congr_fun mS e'', integral_const_mul, integral_sub a3 b3, integral_congr_ae e', integral_const_mul, integral_sub a1 b1, cov_polar hF hF', a4, b4]
  ring

end Phi44Eps.Proofs
