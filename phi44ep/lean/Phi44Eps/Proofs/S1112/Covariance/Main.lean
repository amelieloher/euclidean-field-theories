module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S1112.ScalingFacts
public import Phi44Eps.Proofs.S1112.Covariance.Density
import Phi44Eps.Proofs.S1112.Covariance.Amplitude
import Phi44Eps.Proofs.S1112.Covariance.Critical
import Phi44Eps.Proofs.S1112.Covariance.FixedCov
import Phi44Eps.Proofs.S1112.Covariance.Isotropy
import Phi44Eps.Proofs.S1112.Covariance.Riesz
import Phi44Eps.Proofs.S1112.Moments.Kernel

/-!
# The covariance of the scaling limit

Paper `paper/phi44eps.tex`, Lemma 11.3 (`l.scal.cov`, line 3871; proof, lines 3878–3908).

`limitCovariance_of` is Lemma 11.3. `exists_limitMeasure` proves every part of it that does not need the invariance of the limit under orthogonal maps:

* The integrals of `𝓜_R` against correlations are second moments of the averages, so the measures `𝓜_R` converge to a measure `ρ` against `C_c(ℝ³)`, and `ρ` does not depend on `g`. The covariance of the scaling limit is the integral
  of the correlation against `ρ`.
* The measures `𝒫_ℓ` have the same limit, by the second formula of (e.scal.laplace).
* `ρ(sB) = s^α ρ(B)`. So `ρ` has the density `𝒜 𝒢` for the integrals of radial functions. This gives the limit of the quotients that define `amplitude ε`, for each `g`, and `1 - Cε ≤ 𝒜 ≤ 1`.

The profile `P_*` is invariant under orthogonal maps by (e.fix.decay) (`fixedProfile_rotate_of`), so `ρ` is, and `exists_density` gives the full density `𝒜 𝒢`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

open LimitCov

/-- The parts of Lemma 11.3 that do not need the invariance of the limit under orthogonal maps. -/
theorem exists_limitMeasure (h1 : ScalingLimitExists.Stmt) (h3 : FixedPointUniqueness.partShapes.Stmt) (h4 : FixedPointCumulants.Stmt) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (∀ g : ℝ≥0∞, 0 < g → Tendsto (fun R : ℝ => (∑ x ∈ siteBall R, twoPoint (criticalLaw ε g) x) / ∑ x ∈ siteBall R, greenKernel ε x) atTop (𝓝 (amplitude ε))) ∧
      1 - C * ε ≤ amplitude ε ∧ amplitude ε ≤ 1 ∧
      ∃ ρ : Measure Space, IsFiniteMeasureOnCompacts ρ ∧
        (∀ g : ℝ≥0∞, 0 < g → ConvergesCc (fun R => latticeCov ε R (twoPoint (criticalLaw ε g))) ρ) ∧
        (∀ f q : Space → ℝ, IsCc f → IsCc q → ∫ y, y 0 * y 1 ∂scalingLaw ε ![f, q] = ∫ z, corr f q z ∂ρ) ∧
        (∀ ψ : Space → ℝ, IsCc ψ → Tendsto (fun ℓ : ℝ => fixedScaledChi ε * ℓ ^ alphaExp ε * ∫ z, ψ (ℓ • z) ∂fixedProfile ε) atTop (𝓝 (∫ z, ψ z ∂ρ))) ∧
        ∀ φ : ℝ → ℝ, Continuous φ → ∫ z, φ ‖z‖ ∂ρ = amplitude ε * ∫ z : Space, φ ‖z‖ * rieszKernel ε z := by
  obtain ⟨ε₁, hε₁, H1⟩ := h1
  obtain ⟨ε₂, hε₂, H2⟩ := exists_integral_corr_fixedCutCov h3 h4
  obtain ⟨C, ε₄, hε₄, H4⟩ := exists_amplitude_ge
  obtain ⟨b, hb, hκ⟩ := exists_rieszConst_ge
  refine ⟨C, min (min ε₁ ε₂) (min ε₄ (1 / 5)), by positivity, fun ε h0 hlt => ?_⟩
  obtain ⟨⟨e1, e2⟩, e4, e5⟩ : (ε < ε₁ ∧ ε < ε₂) ∧ ε < ε₄ ∧ ε < 1 / 5 := by simpa only [lt_min_iff] using hlt
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h0.le, e5.le⟩
  have hε1 : ε < 1 := by linarith
  have hκ0 : 0 < rieszConst ε := hb.trans_le (hκ ε hε)
  have hα : 0 < alphaExp ε := by unfold alphaExp; linarith
  obtain ⟨-, hconv, -, hsecond⟩ := H1 ε h0 e1
  obtain ⟨hP, hχ, hcut⟩ := H2 ε h0 e2
  have hG (g : ℝ≥0∞) (hg : 0 < g) := critical_twoPoint_nonneg hε hg
  -- the second moments of the averages converge
  have hpair (g : ℝ≥0∞) (hg : 0 < g) (f q : Space → ℝ) (hf : IsCc f) (hq : IsCc q) :
      Tendsto (fun R => ∫ z, latticeCorr R f q z ∂latticeCov ε R (twoPoint (criticalLaw ε g))) atTop (𝓝 (limitForm ε f q)) :=
    tendsto_latticeCorr hε hg hf hq (hconv g hg 2 ![f, q] fun i => by
      fin_cases i
      · exact hf
      · exact hq)
  have hfin (g : ℝ≥0∞) : ∀ᶠ R in atTop, IsFiniteMeasureOnCompacts (latticeCov ε R (twoPoint (criticalLaw ε g))) :=
    (eventually_gt_atTop 0).mono fun R hR => latticeCov_finite ε hR _
  have hcorr (g : ℝ≥0∞) (hg : 0 < g) (f q : Space → ℝ) (hf : IsC2c f) (hq : IsC2c q) :=
    tendsto_corr (hfin g) (hpair g hg) hf.isCc hq.isCc
  -- the limit `ρ` of the measures `𝒫_ℓ`
  have hcutfin : ∀ᶠ ℓ in atTop, IsFiniteMeasureOnCompacts (fixedCutCov ε ℓ) := Eventually.of_forall fun ℓ => by
    have h5 : IsFiniteMeasure ((fixedProfile ε).map fun x => ℓ • x) := Measure.isFiniteMeasure_map _ _
    have h6 : IsFiniteMeasure (fixedCutCov ε ℓ) := Measure.smul_finite _ ENNReal.ofReal_ne_top
    infer_instance
  have hcutlim (f q : Space → ℝ) (hf : IsC2c f) (hq : IsC2c q) : Tendsto (fun ℓ => ∫ z, corr f q z ∂fixedCutCov ε ℓ) atTop (𝓝 (limitForm ε f q)) := by
    refine (hsecond f q hf.isCc hq.isCc).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
    exact (hcut f q hf.isCc hq.isCc ℓ hℓ).symm
  obtain ⟨ρ, hρ, hρlim⟩ := exists_limit hcutfin hcutlim
  have hρform (f q : Space → ℝ) (hf : IsC2c f) (hq : IsC2c q) : ∫ z, corr f q z ∂ρ = limitForm ε f q :=
    tendsto_nhds_unique (hρlim _ (isCc_corr hf.isCc hq.isCc)) (hcutlim f q hf hq)
  -- the measures of the critical field have the same limit
  have hcrit (g : ℝ≥0∞) (hg : 0 < g) : ConvergesCc (fun R => latticeCov ε R (twoPoint (criticalLaw ε g))) ρ := by
    obtain ⟨ρ', hρ', hlim⟩ := exists_limit (hfin g) (hcorr g hg)
    have e : ρ' = ρ := ext_of_corr fun f q hf hq =>
      (tendsto_nhds_unique (hlim _ (isCc_corr hf.isCc hq.isCc)) (hcorr g hg f q hf hq)).trans (hρform f q hf hq).symm
    rw [← e]
    exact hlim
  obtain ⟨c, hc, hdens⟩ := exists_radial_density h0.le hε1 (hG 1 one_pos) (hcrit 1 one_pos)
  -- the amplitude
  have hballs (g : ℝ≥0∞) (hg : 0 < g) := tendsto_ball h0.le (hG g hg) (hcrit g hg) hc hdens
  have hquot (g : ℝ≥0∞) (hg : 0 < g) := tendsto_quotient h0.le hε1 hκ0 (hballs g hg)
  have hamp : amplitude ε = c / rieszConst ε := (hquot 1 one_pos).limUnder_eq
  have hcκ : amplitude ε * rieszConst ε = c := by rw [hamp, div_mul_cancel₀ _ hκ0.ne']
  -- the covariance
  have hform (f q : Space → ℝ) (hf : IsCc f) (hq : IsCc q) : limitForm ε f q = ∫ z, corr f q z ∂ρ :=
    tendsto_nhds_unique (tendsto_corr (hfin 1) (hpair 1 one_pos) hf hq) (hcrit 1 one_pos _ (isCc_corr hf hq))
  refine ⟨fun g hg => hamp ▸ hquot g hg, hamp ▸ H4 ε h0 e4 1 one_pos c (hballs 1 one_pos), ?_, ρ, hρ, hcrit, hform, fun ψ hψ => ?_, fun φ hφ => ?_⟩
  · rw [hamp, div_le_one hκ0]
    refine le_rieszConst hε one_pos (ScalingMoments.greenKernel_nonneg hε) fun φ hφ => ?_
    obtain ⟨χ, hχc, eχ⟩ := exists_corr_radial hφ
    have e7 := hform _ _ hφ hφ
    simp only [eχ] at e7 ⊢
    rw [← hdens χ hχc, ← e7]
    exact hpair 1 one_pos _ _ hφ hφ
  · refine (hρlim ψ hψ).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
    exact integral_fixedCutCov hχ.le hℓ hψ.1
  · rw [hdens φ hφ, ← hcκ, mul_assoc, ← integral_const_mul (rieszConst ε)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [rieszKernel_eq]
    ring

/-- **Lemma 11.3, The covariance of the limit** (`l.scal.cov`, line 3871). The hypothesis `_h2` is not used. -/
theorem limitCovariance_of (h1 : ScalingLimitExists.Stmt) (_h2 : RescaledSecondMoment.Stmt) (h3 : FixedPointUniqueness.partShapes.Stmt) (h4 : FixedPointCumulants.Stmt) (h5 : CriticalLawDecay.Stmt) :
    LimitCovariance.Stmt := by
  obtain ⟨C, ε₁, hε₁, H1⟩ := exists_limitMeasure h1 h3 h4
  obtain ⟨ε₂, hε₂, H2⟩ := fixedProfile_rotate_of h5 h3
  obtain ⟨b, hb, hκ⟩ := exists_rieszConst_ge
  refine ⟨C, min (min ε₁ ε₂) (1 / 5), by positivity, fun ε h0 hlt => ?_⟩
  obtain ⟨⟨e1, e2⟩, e5⟩ : (ε < ε₁ ∧ ε < ε₂) ∧ ε < 1 / 5 := by simpa only [lt_min_iff] using hlt
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h0.le, e5.le⟩
  have hε1 : ε < 1 := by linarith
  have hκ0 : 0 < rieszConst ε := hb.trans_le (hκ ε hε)
  have hα : 0 < alphaExp ε := by unfold alphaExp; linarith
  obtain ⟨hquot, hge, hle, ρ, hρ, hcrit, hform, hcut, hrad⟩ := H1 ε h0 e1
  -- the invariance under orthogonal maps
  have hrot (O : Space ≃ₗᵢ[ℝ] Space) : ρ.map O = ρ := by
    have h6 := map_isometry_finite (ρ := ρ) O
    refine ext_of_isCc fun ψ hψ => ?_
    have hψO : IsCc (ψ ∘ O) := ⟨hψ.1.comp O.continuous, hψ.2.comp_homeomorph O.toHomeomorph⟩
    rw [integral_map O.continuous.measurable.aemeasurable hψ.1.aestronglyMeasurable]
    refine tendsto_nhds_unique (hcut _ hψO) ((hcut ψ hψ).congr fun ℓ => ?_)
    congr 1
    conv_lhs => rw [← H2 ε h0 e2 O]
    rw [integral_map (f := fun z => ψ (ℓ • z)) O.continuous.measurable.aemeasurable (hψ.1.comp (continuous_const_smul ℓ)).aestronglyMeasurable]
    simp only [map_smul]
  obtain ⟨c, -, hdens⟩ := exists_density h0.le (critical_twoPoint_nonneg hε one_pos) (hcrit 1 one_pos) hrot
  -- the constant is that of the radial functions
  have hcκ : amplitude ε * rieszConst ε = c := by
    let p : Space → ℝ := fun x => max (2 - ‖x‖) 0
    have hc : Continuous fun r : ℝ => max (2 - r) 0 := by fun_prop
    have hp : IsCc p := ⟨by fun_prop, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) 2) fun x hx => by
      by_contra hn
      rw [mem_closedBall_zero_iff, not_le] at hn
      exact hx (max_eq_right (by linarith))⟩
    obtain ⟨M, A, hF⟩ := isWeightFn_of_isCc hp
    have hJ : 0 < ∫ z : Space, ‖z‖ ^ (alphaExp ε - 3) * p z := by
      refine (ballMass_pos hα (by unfold alphaExp; linarith)).trans_le ?_
      refine integral_mono ((isWeightFn_ball zero_le_one).integrable hα) (hF.integrable hα) fun z => mul_le_mul_of_nonneg_left ?_ (by positivity)
      by_cases hz : z ∈ Metric.closedBall (0 : Space) 1
      · rw [Set.indicator_of_mem hz]
        rw [mem_closedBall_zero_iff] at hz
        exact le_max_of_le_left (by linarith)
      · rw [Set.indicator_of_notMem hz]
        exact le_max_right _ _
    have e7 := hrad _ hc
    rw [hdens] at e7
    have e8 : ∫ z : Space, max (2 - ‖z‖) 0 * rieszKernel ε z = rieszConst ε * ∫ z : Space, ‖z‖ ^ (alphaExp ε - 3) * p z := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [rieszKernel_eq, p]
      ring
    rw [e8, ← mul_assoc] at e7
    exact (mul_right_cancel₀ hJ.ne' e7).symm
  refine ⟨hquot, hge, hle, fun f q hf hq => ?_, fun ψ hψ => ⟨?_, ?_⟩⟩
  · obtain ⟨i1, i2⟩ := rieszForm_eq h0.le hε1 hf hq
    refine ⟨i1, ?_⟩
    rw [i2, ← mul_assoc, hcκ, hform f q hf hq, hdens]
  · obtain ⟨M, A, hF⟩ := isWeightFn_of_isCc hψ
    refine ((hF.integrable hα).const_mul (rieszConst ε)).congr (ae_of_all _ fun x => ?_)
    simp only [rieszKernel_eq]
    ring
  · have e6 : amplitude ε * ∫ x, ψ x * rieszKernel ε x = ∫ z, ψ z ∂ρ := by
      rw [hdens, ← hcκ, mul_assoc, ← integral_const_mul (rieszConst ε)]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [rieszKernel_eq]
      ring
    rw [e6]
    exact hcut ψ hψ

end Phi44Eps.Proofs
