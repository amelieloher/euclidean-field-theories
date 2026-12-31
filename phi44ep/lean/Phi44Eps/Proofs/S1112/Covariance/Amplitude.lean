module

public import Phi44Eps.Proofs.S1112.Covariance.Critical
public import Phi44Eps.Proofs.S1112.Covariance.Riesz
import Phi44Eps.Proofs.Main.TheoremA.Main
import Phi44Eps.Proofs.Main.TheoremB.Main

/-!
# The amplitude

Paper `paper/phi44eps.tex`, lines 3894–3899. Let the measures `𝓜_R` converge to `c|x|^{α-3}dx`, and let `𝒢(x) = κ|x|^{α-3}`. Then `c/κ` is the limit of the quotients in the definition of `𝒜(ε)` (`tendsto_quotient`), it is at least
`1 - Cε` by Theorems A and B (`exists_amplitude_ge`), and at most one by the infrared bound (`le_rieszConst`).
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LimitCov

variable {ε c : ℝ} {g : ℝ≥0∞} {ρ : Measure Space}

private theorem alpha_bounds (h0 : 0 ≤ ε) (h1 : ε < 1) : 0 < alphaExp ε ∧ alphaExp ε < 3 := by
  unfold alphaExp
  constructor <;> linarith

/-- The quotient of the sums over balls. -/
theorem tendsto_quotient (h0 : 0 ≤ ε) (h1 : ε < 1) (hκ : 0 < rieszConst ε)
    (h : Tendsto (fun R : ℝ => R ^ (-alphaExp ε) * ∑ x ∈ siteBall R, twoPoint (criticalLaw ε g) x) atTop (𝓝 (c * ballMass (alphaExp ε)))) :
    Tendsto (fun R : ℝ => (∑ x ∈ siteBall R, twoPoint (criticalLaw ε g) x) / ∑ x ∈ siteBall R, greenKernel ε x) atTop (𝓝 (c / rieszConst ε)) := by
  obtain ⟨a0, a3⟩ := alpha_bounds h0 h1
  have hV := ballMass_pos a0 a3
  have l := h.div (tendsto_green_ball h0 h1) (mul_pos hκ hV).ne'
  rw [mul_div_mul_right _ _ hV.ne'] at l
  refine l.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos hR _).ne'

/-- `R^{3-α} |G_∞(x) - A⁻¹(x)| ≤ Cε` at large distances (line 3896), from (e.thm.B) and (e.thm.Alate). -/
theorem exists_twoPoint_close : ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ g : ℝ≥0∞, 0 < g → ∃ L : ℝ, ∀ x : Site, L ≤ siteNorm x →
    |twoPoint (criticalLaw ε g) x - greenKernel ε x| ≤ C * ε * siteNorm x ^ (alphaExp ε - 3) := by
  obtain ⟨R₀, hR₀, hA⟩ := criticalPoint
  obtain ⟨R₁, hR₁, hB⟩ := criticalTwoPoint
  set r := max R₀ R₁
  have hr : 0 < r := lt_max_of_lt_left hR₀
  obtain ⟨c, C, ε₁, -, hC, hε₁, H1⟩ := hA r (le_max_left _ _)
  obtain ⟨c', C', ε₂, hc', hC', hε₂, H2⟩ := hB r (le_max_right _ _)
  refine ⟨C' * (C * 2 + 1), min ε₁ ε₂, by positivity, lt_min hε₁ hε₂, fun ε h0 hlt g hg => ?_⟩
  obtain ⟨-, -, -, hbd, -⟩ := H1 ε h0 (hlt.trans_le (min_le_left _ _)) g hg
  obtain ⟨-, htp, -⟩ := H2 ε h0 (hlt.trans_le (min_le_right _ _)) g hg
  have hdiv : Tendsto (fun t : ℝ => t / r) atTop atTop := tendsto_id.atTop_div_const hr
  have l1 : Tendsto (fun t : ℝ => (1 + Real.log (t / r))⁻¹) atTop (𝓝 0) := (tendsto_atTop_add_const_left _ 1 (Real.tendsto_log_atTop.comp hdiv)).inv_tendsto_atTop
  have l2 : Tendsto (fun t : ℝ => (t / r) ^ (-c')) atTop (𝓝 0) := (tendsto_rpow_neg_atTop hc').comp hdiv
  obtain ⟨L, hL⟩ := eventually_atTop.1 ((l1.eventually_le_const h0).and ((l2.eventually_le_const h0).and (eventually_ge_atTop r)))
  refine ⟨L, fun x hx => ?_⟩
  obtain ⟨b1, b2, b3⟩ := hL _ hx
  have hn : 0 < siteNorm x := hr.trans_le b3
  obtain ⟨-, -, -, -, -, -, b4⟩ := hbd _ b3
  have b5 := htp x b3
  have b6 : siteNorm x ^ (3 - alphaExp ε) * |twoPoint (criticalLaw ε g) x - greenKernel ε x| ≤ C' * (C * 2 + 1) * ε := by
    refine b5.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC'.le
    have b7 : C * (ε + (1 + Real.log (siteNorm x / r))⁻¹) ≤ C * (ε + ε) := by gcongr
    linarith
  have e : siteNorm x ^ (alphaExp ε - 3) = (siteNorm x ^ (3 - alphaExp ε))⁻¹ := by rw [← Real.rpow_neg hn.le, neg_sub]
  rw [e, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hn _), mul_comm]
  exact b6

/-- `|𝒜(ε) - 1| ≤ Cε` (line 3898): the lower bound. -/
theorem exists_amplitude_ge : ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ g : ℝ≥0∞, 0 < g → ∀ c : ℝ,
    Tendsto (fun R : ℝ => R ^ (-alphaExp ε) * ∑ x ∈ siteBall R, twoPoint (criticalLaw ε g) x) atTop (𝓝 (c * ballMass (alphaExp ε))) → 1 - C * ε ≤ c / rieszConst ε := by
  obtain ⟨C, ε₁, hC, hε₁, H⟩ := exists_twoPoint_close
  obtain ⟨b, hb, hκ⟩ := exists_rieszConst_ge
  refine ⟨C / b, min ε₁ (1 / 5), by positivity, fun ε h0 hlt g hg c hc => ?_⟩
  have h5 : ε < 1 / 5 := hlt.trans_le (min_le_right _ _)
  have hbκ := hκ ε ⟨h0.le, h5.le⟩
  have hκ0 : 0 < rieszConst ε := hb.trans_le hbκ
  obtain ⟨a0, a3⟩ := alpha_bounds h0.le (by linarith : ε < 1)
  have hV := ballMass_pos a0 a3
  obtain ⟨L, hL⟩ := H ε h0 (hlt.trans_le (min_le_left _ _)) g hg
  have hJ : ∫ v : Space, ‖v‖ ^ (alphaExp ε - 3) * |(Metric.closedBall (0 : Space) 1).indicator (fun _ => (1 : ℝ)) v| = ballMass (alphaExp ε) := by
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only
    rw [abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) v)]
  have l := (hc.sub (tendsto_green_ball h0.le (by linarith : ε < 1))).abs
  have key : |c * ballMass (alphaExp ε) - rieszConst ε * ballMass (alphaExp ε)| ≤ C * ε * ballMass (alphaExp ε) := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    refine le_of_tendsto l ?_
    filter_upwards [eventually_small a0 a3 (isWeightFn_ball zero_le_one) hL hη, eventually_gt_atTop 0] with R hR hR0
    rw [hJ] at hR
    rw [← mul_sub, ← Finset.sum_sub_distrib, sum_siteBall hR0 fun x => twoPoint (criticalLaw ε g) x - greenKernel ε x]
    exact hR
  rw [← sub_mul, abs_mul, abs_of_pos hV] at key
  have k1 := (abs_le.1 (le_of_mul_le_mul_right key hV)).1
  rw [le_div_iff₀ hκ0]
  have k2 : C * ε ≤ C / b * ε * rieszConst ε := by
    calc C * ε = C / b * ε * b := by field_simp
      _ ≤ _ := by gcongr
  linarith

/-- The infrared bound in the limit (line 3899): `c ≤ κ`. -/
theorem le_rieszConst (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hA : ∀ x, 0 ≤ greenKernel ε x) (h : ∀ φ : ℝ → ℝ, IsCc (fun z : Space => φ ‖z‖) →
      Tendsto (fun R => ∫ z, latticeCorr R (fun z => φ ‖z‖) (fun z => φ ‖z‖) z ∂latticeCov ε R (twoPoint (criticalLaw ε g))) atTop
        (𝓝 (c * ∫ z : Space, ‖z‖ ^ (alphaExp ε - 3) * corr (fun z => φ ‖z‖) (fun z => φ ‖z‖) z))) :
    c ≤ rieszConst ε := by
  have h1 : ε < 1 := by linarith [hε.2]
  obtain ⟨a0, a3⟩ := alpha_bounds hε.1 h1
  -- a test function with a positive form
  obtain ⟨φ, hφ, k0, -, k1, k2⟩ := exists_profile (show (2 : ℝ) < 3 by norm_num)
  set p : Space → ℝ := fun z => φ ‖z‖ with hpdef
  have hpc : IsCc p := isCc_radial hφ k2
  have hp0 (x : Space) : 0 ≤ p x := k0 _
  have hp1 (x : Space) (hx : ‖x‖ ≤ 1 + 1) : p x = 1 := k1 _ (by linarith)
  have hcc := isCc_corr hpc hpc
  set v₀ := volume.real (Metric.closedBall (0 : Space) 1)
  have hv₀ : 0 < v₀ := by
    change 0 < volume.real (Metric.closedBall (0 : Space) 1)
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ one_pos).ne' (isCompact_closedBall (0 : Space) 1).measure_lt_top.ne
  have hge (z : Space) : v₀ * (Metric.closedBall (0 : Space) 1).indicator (fun _ => 1) z ≤ corr p p z := by
    by_cases hz : z ∈ Metric.closedBall (0 : Space) 1
    · rw [Set.indicator_of_mem hz, mul_one]
      have hz' : ‖z‖ ≤ 1 := by simpa using hz
      calc v₀ = ∫ a in Metric.closedBall (0 : Space) 1, (1 : ℝ) := by simp [v₀]
        _ = ∫ a in Metric.closedBall (0 : Space) 1, p a * p (a + z) := by
          refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun a ha => ?_
          have ha' : ‖a‖ ≤ 1 := by simpa using ha
          rw [hp1 a (by linarith), hp1 (a + z) ((norm_add_le _ _).trans (by linarith)), mul_one]
        _ ≤ corr p p z := setIntegral_le_integral (corr_integrable hpc hpc z) (ae_of_all _ fun a => mul_nonneg (hp0 _) (hp0 _))
    · rw [Set.indicator_of_notMem hz, mul_zero]
      exact corr_nonneg hp0 hp0 z
  obtain ⟨M, A, hF⟩ := isWeightFn_of_isCc hcc
  have hJ : 0 < ∫ z : Space, ‖z‖ ^ (alphaExp ε - 3) * corr p p z := by
    refine (mul_pos hv₀ (ballMass_pos a0 a3)).trans_le ?_
    rw [ballMass, ← integral_const_mul]
    refine integral_mono (((isWeightFn_ball zero_le_one).integrable a0).const_mul _) (hF.integrable a0) fun z => ?_
    simp only
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hge z) (by positivity)
  -- the measures of the Green function
  have hfin : ∀ᶠ R in atTop, IsFiniteMeasureOnCompacts (latticeCov ε R (greenKernel ε)) := (eventually_gt_atTop 0).mono fun R hR => latticeCov_finite ε hR _
  have l1 : Tendsto (fun R => ∫ z, latticeCorr R p p z ∂latticeCov ε R (greenKernel ε)) atTop (𝓝 (rieszConst ε * ∫ z : Space, ‖z‖ ^ (alphaExp ε - 3) * corr p p z)) :=
    tendsto_latticeCorr_of hfin (B := fun f q => rieszConst ε * ∫ z : Space, ‖z‖ ^ (alphaExp ε - 3) * corr f q z)
      (fun f q hf hq => convergesCc_green hε.1 h1 hA (isCc_corr hf.isCc hq.isCc)) hpc hpc (convergesCc_green hε.1 h1 hA hcc)
  refine le_of_mul_le_mul_right (le_of_tendsto_of_tendsto (h φ hpc) l1 ?_) hJ
  filter_upwards [eventually_ge_atTop 1] with R hR
  exact integral_rescaled_sq_le hε hg hA hR hpc

end Phi44Eps.Proofs.LimitCov
