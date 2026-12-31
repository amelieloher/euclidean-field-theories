module

public import SigmaModel.Proofs.Drift.MeanDirection.ChangeOfVariables

/-! # The transverse volume limit in the mean-direction formula (L2507–L2511) -/

public section

open MeasureTheory Set Metric Filter
open scoped BigOperators ENNReal Topology

namespace SigmaModel.DriftMeanCoordinates

noncomputable section

variable {I : Type*} [Fintype I] [Zero I] [DecidableEq I] {d : ℕ}

private def integrand (F : BoundedContinuousFunction (I → Amb (d + 1)) ℝ) (a : Sph (d + 1)) (ε : ℝ)
    (p : Free I d × Amb d) : ℝ :=
  let u := gaugeEquiv I d (p.1, ε • p.2)
  let h := chartMeanHeight u
  F (rotatedChart a u) * chartHeightProd u * h ^ 2 * capBump h p.2

private theorem continuous_integrand (F : BoundedContinuousFunction (I → Amb (d + 1)) ℝ)
    (a : Sph (d + 1)) :
    Continuous (fun p : ℝ × (Free I d × Amb d) => integrand F a p.1 p.2) := by
  let u := fun p : ℝ × (Free I d × Amb d) => gaugeEquiv I d (p.2.1, p.1 • p.2.2)
  have hu : Continuous u := (gaugeEquiv I d).toContinuousLinearEquiv.continuous.comp
    ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.smul (continuous_snd.comp continuous_snd)))
  have hh := continuous_chartMeanHeight.comp hu
  exact (((F.continuous.comp ((continuous_rotatedChart a).comp hu)).mul
    (continuous_chartHeightProd.comp hu)).mul (hh.pow _)).mul
    (continuous_capBump.comp (hh.prodMk (continuous_snd.comp continuous_snd)))

private def bound (I : Type*) [Fintype I] [Zero I] [DecidableEq I] (d : ℕ) (B : ℝ) :
    Free I d × Amb d → ℝ :=
  (closedBall 0 2 ×ˢ closedBall 0 1).indicator (fun _ => B)

private theorem integrable_bound (I : Type*) [Fintype I] [Zero I] [DecidableEq I]
    (d : ℕ) (B : ℝ) : Integrable (bound I d B) := by
  have hc : IsCompact (closedBall (0 : Free I d) 2 ×ˢ closedBall (0 : Amb d) 1) :=
    (isCompact_closedBall (0 : Free I d) 2).prod (isCompact_closedBall (0 : Amb d) 1)
  exact IntegrableOn.integrable_indicator (integrableOn_const (hs := hc.measure_lt_top.ne))
    hc.isClosed.measurableSet

private theorem norm_integrand_le (F : BoundedContinuousFunction (I → Amb (d + 1)) ℝ)
    (a : Sph (d + 1)) (ε : ℝ) (p : Free I d × Amb d) : ‖integrand F a ε p‖ ≤ bound I d ‖F‖ p := by
  let u := gaugeEquiv I d (p.1, ε • p.2)
  have hcap := capBump_nonneg (chartMeanHeight u) p.2
  by_cases hp : p ∈ closedBall (0 : Free I d) 2 ×ˢ closedBall (0 : Amb d) 1
  · rw [bound, indicator_of_mem hp]
    unfold integrand
    change ‖F (rotatedChart a u) * chartHeightProd u * chartMeanHeight u ^ 2 *
      capBump (chartMeanHeight u) p.2‖ ≤ ‖F‖
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg hcap,
      Real.norm_of_nonneg (chartHeightProd_nonneg u), Real.norm_of_nonneg (sq_nonneg _)]
    have hb : capBump (chartMeanHeight u) p.2 ≤ 1 :=
      (capBump_le (chartMeanHeight_nonneg u) _).trans (chartMeanHeight_le_one u)
    calc
      _ ≤ ‖F‖ * 1 * 1 * 1 := by
        exact mul_le_mul (mul_le_mul
          (mul_le_mul (F.norm_coe_le_norm _) (chartHeightProd_le_one u)
            (chartHeightProd_nonneg u) (norm_nonneg F))
          (pow_le_one₀ (chartMeanHeight_nonneg u) (chartMeanHeight_le_one u)) (sq_nonneg _)
          (by positivity)) hb hcap (by positivity)
      _ = ‖F‖ := by ring
  · rw [bound, indicator_of_notMem hp]
    have hnot : ¬(‖p.1‖ ≤ 2 ∧ ‖p.2‖ ≤ 1) := by
      simpa only [mem_prod, mem_closedBall, dist_zero_right] using hp
    obtain hz | hb := not_and_or.mp hnot |>.imp lt_of_not_ge lt_of_not_ge
    · have hex : ∃ x, 1 ≤ ‖u x‖ := by
        by_contra! h
        exact (not_le_of_gt hz) (free_norm_le p.1 (ε • p.2) (fun x => (h x).le))
      simp [integrand, u, chartHeightProd_zero u hex]
    · have hh := (chartMeanHeight_le_one u).trans hb.le
      simp [integrand, u, capBump_zero (chartMeanHeight u) p.2 hh]

private theorem integral_rescale_free (ε : ℝ) (hε : 0 < ε)
    (G : Free I d × Amb d → ℝ) (hG : Measurable G) :
    (∫ p : Free I d × Amb d, G (p.1, ε⁻¹ • p.2)) = ε ^ d * ∫ p, G p := by
  have hsmul : Measurable (fun u : Amb d => ε⁻¹ • u) :=
    (continuous_id.const_smul (ε⁻¹ : ℝ)).measurable
  have hmap :
      (volume : Measure (Free I d × Amb d)).map (Prod.map id (fun u => ε⁻¹ • u)) =
        ENNReal.ofReal (ε ^ d) • volume := by
    rw [Measure.volume_eq_prod, ← Measure.map_prod_map _ _ measurable_id hsmul,
      Measure.map_id, Measure.map_addHaar_smul _ (inv_ne_zero hε.ne'), finrank_euclideanSpace_fin,
      inv_pow, inv_inv, abs_of_pos (pow_pos hε _), Measure.prod_smul_right,
      ← Measure.volume_eq_prod]
  change (∫ p, G (Prod.map id (fun u => ε⁻¹ • u) p)) = _
  rw [← integral_map ((measurable_id (α := Free I d)).prodMap hsmul).aemeasurable
    hG.aestronglyMeasurable, hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg hε.le _), smul_eq_mul]

private def testAtPole (F : BoundedContinuousFunction (I → Amb (d + 1)) ℝ)
    (a : Sph (d + 1)) (ε : ℝ) (q : I → Amb (d + 1)) : ℝ :=
  F (fun x => rotation a (q x)) * cap ε (pole d : Amb (d + 1)) (mean q)

omit [Zero I] [DecidableEq I] in
private theorem measurable_testAtPole (F : BoundedContinuousFunction (I → Amb (d + 1)) ℝ)
    (a : Sph (d + 1)) (ε : ℝ) : Measurable (testAtPole F a ε) := by
  have hr : Continuous (fun q : I → Amb (d + 1) => fun x : I => rotation a (q x)) :=
    continuous_pi fun x => (rotation a).continuous.comp (continuous_apply x)
  let e : Amb (d + 1) := pole d
  have hm : Continuous (mean : (I → Amb (d + 1)) → Amb (d + 1)) := continuous_mean
  have hp : Continuous (fun q => inner ℝ e (mean q)) := continuous_const.inner hm
  have hn : Continuous (fun q => ‖mean q - inner ℝ e (mean q) • e‖) :=
    (hm.sub (hp.smul continuous_const)).norm
  have hcap : Continuous (fun q => cap ε e (mean q)) :=
    ((continuous_const.max hp).pow _).mul (continuous_const.max (hp.sub (hn.const_mul _)))
  exact ((F.continuous.comp hr).mul hcap).measurable

omit [Zero I] [DecidableEq I] in
private theorem graph_at_pole (F : BoundedContinuousFunction (I → Amb (d + 1)) ℝ)
    (a : Sph (d + 1)) (ε : ℝ) :
    (∫ q : Config I (d + 1),
      testAtPole F a ε (ambient q) * hemisphereWeight (pole d) (ambient q)
        ∂productUnif I (d + 1)) =
    (sphereFactor d).toReal ^ Fintype.card I *
      ∫ u : I → Amb d, testAtPole F a ε (chartField u) * chartHeightProd u := by
  simp only [ambient, hemisphereWeight, inner_pole, chartHeightProd]
  exact integral_weighted_product (testAtPole F a ε) (measurable_testAtPole F a ε)

private theorem rescaled_integrand (F : BoundedContinuousFunction (I → Amb (d + 1)) ℝ)
    (a : Sph (d + 1)) {ε : ℝ} (hε : 0 < ε) (p : Free I d × Amb d) :
    testAtPole F a ε (chartField (gaugeEquiv I d p)) * chartHeightProd (gaugeEquiv I d p) =
      integrand F a ε (p.1, ε⁻¹ • p.2) := by
  obtain ⟨z, b⟩ := p
  have hh : ε • (ε⁻¹ • b) = b := by rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
  dsimp only [testAtPole, integrand, Prod.fst, Prod.snd]
  rw [hh, cap_chartField, mean_gaugeEquiv, capBump, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
  change F (rotatedChart a (gaugeEquiv I d (z, b))) * _ * _ = _
  ring

private theorem integral_rescaled (F : BoundedContinuousFunction (I → Amb (d + 1)) ℝ)
    (a : Sph (d + 1)) {ε : ℝ} (hε : 0 < ε) (j : ℝ)
    (hj : ∀ f : (I → Amb d) → ℝ,
      (∫ u, f u) = j * ∫ p : Free I d × Amb d, f (gaugeEquiv I d p)) :
    (ε ^ d)⁻¹ * (∫ q : Config I (d + 1),
      F (fun x => rotation a (q x)) * cap ε (pole d : Amb (d + 1)) (mean (ambient q)) *
      hemisphereWeight (pole d) (ambient q) ∂productUnif I (d + 1)) =
      ((sphereFactor d).toReal ^ Fintype.card I * j) *
        ∫ p : Free I d × Amb d, integrand F a ε p := by
  change (ε ^ d)⁻¹ * (∫ q : Config I (d + 1), testAtPole F a ε (ambient q) *
    hemisphereWeight (pole d) (ambient q) ∂productUnif I (d + 1)) = _
  rw [graph_at_pole, hj]
  simp_rw [rescaled_integrand F a hε]
  have hmei : Measurable (integrand F a ε) :=
    ((continuous_integrand F a).comp (continuous_const.prodMk continuous_id)).measurable
  rw [integral_rescale_free ε hε _ hmei]
  have hcancel : (ε ^ d)⁻¹ * (ε ^ d) = 1 := inv_mul_cancel₀ (pow_ne_zero d hε.ne')
  calc
    _ = ((ε ^ d)⁻¹ * (ε ^ d)) *
        (((sphereFactor d).toReal ^ Fintype.card I * j) *
          ∫ p : Free I d × Amb d, integrand F a ε p) := by ring
    _ = _ := by rw [hcancel, one_mul]

private theorem integral_integrand_zero (F : BoundedContinuousFunction (I → Amb (d + 1)) ℝ)
    (a : Sph (d + 1)) :
    (∫ p : Free I d × Amb d, integrand F a 0 p) =
      peakConstant d * ∫ z, F (rotatedChart a (gauge z)) * sliceDensity z := by
  have h : Integrable (integrand F a 0) :=
    (integrable_bound I d ‖F‖).mono'
      ((continuous_integrand F a).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall (norm_integrand_le F a 0))
  rw [Measure.volume_eq_prod, integral_prod _ h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  let u := gauge z
  let r := chartMeanHeight u
  have he (y : Amb d) : integrand F a 0 (z, y) =
      F (rotatedChart a u) * chartHeightProd u * r ^ 2 * capBump r y := by
    have hz : gaugeEquiv I d (z, (0 : ℝ) • y) = u := by
      funext x
      simp [u, gaugeEquiv_apply]
    exact congrArg (fun U => F (rotatedChart a U) * chartHeightProd U *
      chartMeanHeight U ^ 2 * capBump (chartMeanHeight U) y) hz
  have hr0 : 0 ≤ r := chartMeanHeight_nonneg u
  simp_rw [he, integral_const_mul, integral_capBump hr0]
  change _ = peakConstant d * (F (rotatedChart a u) * (r ^ (d + 3) * chartHeightProd u))
  rw [show d + 3 = d + 1 + 2 by omega, pow_add]
  ring

theorem transverse_limit (F : BoundedContinuousFunction (I → Amb (d + 1)) ℝ)
    (a : Sph (d + 1)) {j : ℝ}
    (hj : ∀ f : (I → Amb d) → ℝ,
      (∫ u, f u) = j * ∫ p : Free I d × Amb d, f (gaugeEquiv I d p)) :
    Tendsto (fun ε : ℝ => (ε ^ d)⁻¹ * (∫ q : Config I (d + 1),
        F (fun x => rotation a (q x)) * cap ε (pole d : Amb (d + 1)) (mean (ambient q)) *
          hemisphereWeight (pole d) (ambient q) ∂productUnif I (d + 1))) (𝓝[>] 0)
      (𝓝 (((sphereFactor d).toReal ^ Fintype.card I * j) *
        (peakConstant d * ∫ z, F (rotatedChart a (gauge z)) * sliceDensity z))) := by
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have ht : Tendsto (fun ε : ℝ => ∫ p : Free I d × Amb d, integrand F a ε p) (𝓝[>] 0)
      (𝓝 (∫ p : Free I d × Amb d, integrand F a 0 p)) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound I d ‖F‖)
    · exact Eventually.of_forall fun ε =>
        ((continuous_integrand F a).comp
          (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact Eventually.of_forall fun ε => Eventually.of_forall (norm_integrand_le F a ε)
    · exact integrable_bound I d ‖F‖
    · exact Eventually.of_forall fun p =>
        ((continuous_integrand F a).comp
          (continuous_id.prodMk continuous_const)).continuousWithinAt
  rw [integral_integrand_zero] at ht
  exact (tendsto_const_nhds.mul ht).congr' (hp.mono fun _ hε =>
    (integral_rescaled F a hε j hj).symm)

theorem transverse_bound (F : BoundedContinuousFunction (I → Amb (d + 1)) ℝ) {j : ℝ}
    (hj : ∀ f : (I → Amb d) → ℝ,
      (∫ u, f u) = j * ∫ p : Free I d × Amb d, f (gaugeEquiv I d p)) :
    ∃ B : ℝ, ∀ (a : Sph (d + 1)) (ε : ℝ), 0 < ε →
      ‖(ε ^ d)⁻¹ * (∫ q : Config I (d + 1),
        F (fun x => rotation a (q x)) * cap ε (pole d : Amb (d + 1)) (mean (ambient q)) *
        hemisphereWeight (pole d) (ambient q) ∂productUnif I (d + 1))‖ ≤ B := by
  refine ⟨‖(sphereFactor d).toReal ^ Fintype.card I * j‖ * ∫ p, bound I d ‖F‖ p, ?_⟩
  intro a ε hε
  rw [integral_rescaled F a hε j hj, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (integrable_bound I d ‖F‖)
    (Eventually.of_forall (norm_integrand_le F a ε))) (norm_nonneg _)

end

end SigmaModel.DriftMeanCoordinates






