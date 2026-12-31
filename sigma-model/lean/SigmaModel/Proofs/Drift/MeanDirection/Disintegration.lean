module

public import SigmaModel.Proofs.Drift.MeanDirection.VolumeLimit

/-! # Measure identity for the mean-direction formula (L2503–L2511) -/

public section

open MeasureTheory Set Metric Filter
open scoped BigOperators ENNReal Topology

namespace SigmaModel.DriftMeanCoordinates

noncomputable section

variable {I : Type*} [Fintype I] [Zero I] [DecidableEq I] {d : ℕ}

omit [Fintype I] [Zero I] [DecidableEq I] in
theorem measurable_ambient :
    Measurable (ambient : Config I (d + 1) → I → Amb (d + 1)) :=
  Measurable.of_eval fun x => measurable_subtype_coe.comp (measurable_pi_apply x)

omit [Zero I] [DecidableEq I] in
private theorem rotate_pole_integral (ε : ℝ) (q : Config I (d + 1))
    (b : Sph (d + 1)) (hm : mean (ambient q) = ‖mean (ambient q)‖ • (b : Amb (d + 1))) :
    (∫ a : Sph (d + 1), hemisphereWeight a (ambient q) * cap ε a (mean (ambient q))
      ∂sphUnif (d + 1)) =
      ‖mean (ambient q)‖ ^ 3 * ∫ a : Sph (d + 1),
        hemisphereWeight (rotation b a) (ambient q) *
          cap ε (a : Amb (d + 1)) (pole d : Amb (d + 1)) ∂sphUnif (d + 1) := by
  let R := rotation b
  let f : Sph (d + 1) → ℝ := fun a =>
    hemisphereWeight a (ambient q) * cap ε a (mean (ambient q))
  have hf : Measurable f :=
    ((continuous_hemisphereWeight.comp (continuous_subtype_val.prodMk continuous_const)).mul
      ((continuous_cap ε).comp (continuous_subtype_val.prodMk continuous_const))).measurable
  have hR := Bg.SphereUniform.proof (d + 1) R
  have h (a : Sph (d + 1)) :
      f (rotSpin R a) = ‖mean (ambient q)‖ ^ 3 *
        (hemisphereWeight (R a) (ambient q) * cap ε (a : Amb (d + 1)) (pole d : Amb (d + 1))) := by
    have hcap : cap ε (R a) (mean (ambient q)) =
        ‖mean (ambient q)‖ ^ 3 * cap ε (a : Amb (d + 1)) (pole d : Amb (d + 1)) := by
      nth_rw 1 [hm]
      rw [cap_smul_mean _ _ _ (norm_nonneg _), ← rotation_pole b, cap_rotate]
    change hemisphereWeight (R a) (ambient q) * cap ε (R a) (mean (ambient q)) = _
    rw [hcap]
    ring
  calc
    _ = ∫ a, f (rotSpin R a) ∂sphUnif (d + 1) := by
      rw [← integral_map hR.measurable.aemeasurable hf.aestronglyMeasurable, hR.map_eq]
    _ = _ := by simp_rw [h, integral_const_mul]; rfl

private def poleTest (q : Config I (d + 1)) (b : Sph (d + 1)) (v : Amb (d + 1)) : ℝ :=
  hemisphereWeight (rotation b v) (ambient q)

omit [Zero I] [DecidableEq I] in
private theorem continuous_poleTest (q : Config I (d + 1)) (b : Sph (d + 1)) :
    Continuous (poleTest q b) := by
  unfold poleTest hemisphereWeight
  apply continuous_finsetProd
  intro x _
  have h : Continuous (fun v => inner ℝ (rotation b v) (ambient q x)) :=
    (rotation b).continuous.inner continuous_const
  exact (continuous_const.max h).pow 2

omit [Zero I] [DecidableEq I] in
private theorem poleTest_bound (q : Config I (d + 1)) (b : Sph (d + 1))
    (v : Amb (d + 1)) (hv : ‖v‖ = 1) : ‖poleTest q b v‖ ≤ 1 := by
  rw [poleTest, Real.norm_of_nonneg (hemisphereWeight_nonneg _ _)]
  exact hemisphereWeight_le_one _ ((rotation b).norm_map v |>.trans hv |>.le) q

omit [Zero I] [DecidableEq I] in
private theorem pole_limit_with_pole (q : Config I (d + 1)) (b : Sph (d + 1))
    (hb : mean (ambient q) = ‖mean (ambient q)‖ • (b : Amb (d + 1))) :
    Tendsto (fun ε : ℝ => (ε ^ d)⁻¹ *
      ∫ a : Sph (d + 1), hemisphereWeight a (ambient q) * cap ε a (mean (ambient q))
        ∂sphUnif (d + 1)) (𝓝[>] 0)
      (𝓝 ((sphereFactor d).toReal * peakConstant d *
        (‖mean (ambient q)‖ ^ 3 * hemisphereWeight b (ambient q)))) := by
  have h := tendsto_cap_pole (poleTest q b) (continuous_poleTest q b)
    zero_le_one (poleTest_bound q b)
  have h' := (tendsto_const_nhds (x := ‖mean (ambient q)‖ ^ 3)).mul h
  have hfun (ε : ℝ) : (ε ^ d)⁻¹ *
      (∫ a : Sph (d + 1), hemisphereWeight a (ambient q) * cap ε a (mean (ambient q))
        ∂sphUnif (d + 1)) =
      ‖mean (ambient q)‖ ^ 3 * ((ε ^ d)⁻¹ *
        ∫ a : Sph (d + 1), poleTest q b a *
          cap ε (a : Amb (d + 1)) (pole d : Amb (d + 1)) ∂sphUnif (d + 1)) := by
    rw [rotate_pole_integral ε q b hb, mul_left_comm]
    rfl
  have hvalue : ‖mean (ambient q)‖ ^ 3 *
      ((sphereFactor d).toReal * (poleTest q b (pole d) * peakConstant d)) =
        (sphereFactor d).toReal * peakConstant d *
          (‖mean (ambient q)‖ ^ 3 * hemisphereWeight b (ambient q)) := by
    rw [poleTest, rotation_pole]
    ring
  rw [hvalue] at h'
  exact h'.congr' (Eventually.of_forall fun ε => (hfun ε).symm)

omit [Zero I] [DecidableEq I] in
private theorem pole_limit (q : Config I (d + 1)) :
    Tendsto (fun ε : ℝ => (ε ^ d)⁻¹ *
      ∫ a : Sph (d + 1), hemisphereWeight a (ambient q) * cap ε a (mean (ambient q))
        ∂sphUnif (d + 1)) (𝓝[>] 0)
      (𝓝 ((sphereFactor d).toReal * peakConstant d * meanWeight (ambient q))) := by
  let m := mean (ambient q)
  by_cases hm : mean (ambient q) = 0
  · simp [hm, cap, meanWeight]
  have hpos : 0 < ‖m‖ := norm_pos_iff.mpr hm
  have hdir : ‖meanDir (ambient q)‖ = 1 := by
    unfold meanDir
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hpos.ne']
  let b : Sph (d + 1) := ⟨meanDir (ambient q), by rw [mem_sphere, dist_zero_right, hdir]⟩
  have hb : m = ‖m‖ • (b : Amb (d + 1)) := by
    change m = ‖m‖ • (‖m‖⁻¹ • m)
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  exact pole_limit_with_pole q b hb

private theorem pole_bound (I : Type*) [Fintype I] [Zero I] [DecidableEq I] (d : ℕ) :
    ∃ B : ℝ, ∀ (q : Config I (d + 1)) (ε : ℝ), 0 < ε →
      ‖(ε ^ d)⁻¹ * (∫ a : Sph (d + 1), hemisphereWeight a (ambient q) *
        cap ε a (mean (ambient q)) ∂sphUnif (d + 1))‖ ≤ B := by
  refine ⟨(sphereFactor d).toReal * ∫ u, capChartBound d 1 u, ?_⟩
  intro q ε hε
  let m := mean (ambient q)
  have hB0 : 0 ≤ (sphereFactor d).toReal * ∫ u, capChartBound d 1 u := by
    exact mul_nonneg ENNReal.toReal_nonneg
      (integral_nonneg (indicator_nonneg (fun _ _ => zero_le_one)))
  by_cases hm : mean (ambient q) = 0
  · simpa [hm, cap] using hB0
  have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm
  let b : Sph (d + 1) := ⟨‖m‖⁻¹ • m, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg m)), inv_mul_cancel₀ hm_pos.ne']⟩
  have hb : m = ‖m‖ • (b : Amb (d + 1)) := by
    change m = ‖m‖ • (‖m‖⁻¹ • m)
    rw [smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul]
  let F := poleTest q b
  have hF : Measurable F := (continuous_poleTest q b).measurable
  have hB := poleTest_bound q b
  rw [rotate_pole_integral ε q b hb, mul_left_comm, norm_mul,
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  refine (mul_le_mul_of_nonneg_left (bound_cap_pole F hF zero_le_one hB hε)
    (pow_nonneg (norm_nonneg _) _)).trans ?_
  exact mul_le_of_le_one_left hB0
    (pow_le_one₀ (norm_nonneg _) (norm_mean_le_one _ fun x => Bg.Shortest.norm_spin (q x) |>.le))

private def joint (F : BoundedContinuousFunction (I → Amb (d + 1)) ℝ) (ε : ℝ)
    (p : Config I (d + 1) × Sph (d + 1)) : ℝ :=
  F (ambient p.1) * hemisphereWeight p.2 (ambient p.1) * cap ε p.2 (mean (ambient p.1))

omit [Zero I] [DecidableEq I] in
private theorem measurable_joint (F : BoundedContinuousFunction (I → Amb (d + 1)) ℝ) (ε : ℝ) :
    Measurable (joint F ε) := by
  have hq : Measurable (fun p : Config I (d + 1) × Sph (d + 1) => ambient p.1) :=
    measurable_ambient.comp measurable_fst
  have ha : Measurable (fun p : Config I (d + 1) × Sph (d + 1) => (p.2 : Amb (d + 1))) :=
    measurable_subtype_coe.comp measurable_snd
  have hm : Measurable (mean : (I → Amb (d + 1)) → Amb (d + 1)) :=
    continuous_mean.measurable
  have hw := measurable_hemisphereWeight ha hq
  have hi : Measurable (fun p : Config I (d + 1) × Sph (d + 1) =>
      inner ℝ (p.2 : Amb (d + 1)) (mean (ambient p.1))) := ha.inner (hm.comp hq)
  have hn : Measurable (fun p : Config I (d + 1) × Sph (d + 1) =>
      ‖mean (ambient p.1) - inner ℝ (p.2 : Amb (d + 1)) (mean (ambient p.1)) •
        (p.2 : Amb (d + 1))‖) := ((hm.comp hq).sub (hi.smul ha)).norm
  have hc : Measurable (fun p : Config I (d + 1) × Sph (d + 1) =>
      cap ε (p.2 : Amb (d + 1)) (mean (ambient p.1))) :=
    ((measurable_const.max hi).pow_const _).mul
      (measurable_const.max (hi.sub (hn.const_mul _)))
  exact ((F.continuous.measurable.comp hq).mul hw).mul hc

omit [DecidableEq I] in
private theorem integrable_joint (F : BoundedContinuousFunction (I → Amb (d + 1)) ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (joint F ε) ((productUnif I (d + 1)).prod (sphUnif (d + 1))) := by
  have : IsProbabilityMeasure (sphUnif (d + 1)) := isProbabilityMeasure_sphUnif (by omega)
  have : IsFiniteMeasure (productUnif I (d + 1)) := by unfold productUnif; infer_instance
  refine (integrable_const ‖F‖).mono' (measurable_joint F ε).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  dsimp only [joint]
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (hemisphereWeight_nonneg _ _),
    Real.norm_of_nonneg (cap_nonneg _ _ _)]
  calc
    _ ≤ ‖F‖ * 1 * 1 :=
      mul_le_mul (mul_le_mul (F.norm_coe_le_norm _)
        (hemisphereWeight_le_one _ (Bg.Shortest.norm_spin p.2).le p.1)
        (hemisphereWeight_nonneg _ _) (norm_nonneg F))
        (cap_le_one hε.le p.2 _ (norm_mean_le_one _
          (fun x => (Bg.Shortest.norm_spin (p.1 x)).le))) (cap_nonneg _ _ _) (by positivity)
    _ = ‖F‖ := by ring

omit [Zero I] [DecidableEq I] in
private theorem joint_rotate (F : BoundedContinuousFunction (I → Amb (d + 1)) ℝ)
    (ε : ℝ) (a : Sph (d + 1)) :
    (∫ q, joint F ε (q, a) ∂productUnif I (d + 1)) =
      ∫ q : Config I (d + 1),
        F (fun x => rotation a (q x)) * cap ε (pole d : Amb (d + 1)) (mean (ambient q)) *
        hemisphereWeight (pole d) (ambient q) ∂productUnif I (d + 1) := by
  let R := rotation a
  let f := fun q : Config I (d + 1) => joint F ε (q, a)
  have hf : Measurable f := (measurable_joint F ε).comp (measurable_id.prodMk measurable_const)
  have hR := Bg.ProductRotation.proof (ι := I) (d + 1) (fun _ => R)
  calc
    _ = ∫ q, f (Bg.siteRot (fun _ : I => R) q) ∂productUnif I (d + 1) := by
      rw [← integral_map hR.measurable.aemeasurable hf.aestronglyMeasurable, hR.map_eq]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with q
      change F (fun x => R (q x)) *
        hemisphereWeight (a : Amb (d + 1)) (fun x => R (q x)) *
        cap ε a (mean (fun x => R (q x))) = _
      have he : (a : Amb (d + 1)) = R (pole d : Amb (d + 1)) := (rotation_pole a).symm
      rw [mean_rotate, he, cap_rotate]
      change _ = (F fun x => R (q x)) * cap ε (pole d : Amb (d + 1))
        (mean (fun x => (q x : Amb (d + 1)))) * _
      simp only [hemisphereWeight, LinearIsometryEquiv.inner_map_map, ambient, mul_right_comm]

theorem continuous_test_formula (I : Type*) [Fintype I] [Zero I] [DecidableEq I] (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ F : BoundedContinuousFunction (I → Amb (d + 1)) ℝ,
      (∫ q, F (ambient q) * meanWeight (ambient q) ∂productUnif I (d + 1)) =
      c * ∫ a : Sph (d + 1), (∫ z, F (rotatedChart a (gauge z)) * sliceDensity z)
        ∂sphUnif (d + 1) := by
  obtain ⟨j, hjpos, hj⟩ := exists_integral_gaugeEquiv I d
  let b := (sphereFactor d).toReal ^ Fintype.card I * j
  let k := (sphereFactor d).toReal * peakConstant d
  have hk : 0 < k := mul_pos (sphereFactor_pos d) (peakConstant_pos d)
  have hb : 0 < b := mul_pos (pow_pos (sphereFactor_pos d) _) hjpos
  refine ⟨b * peakConstant d / k, div_pos (mul_pos hb (peakConstant_pos d)) hk, ?_⟩
  intro F
  have : IsProbabilityMeasure (sphUnif (d + 1)) := isProbabilityMeasure_sphUnif (by omega)
  have : IsFiniteMeasure (productUnif I (d + 1)) := by unfold productUnif; infer_instance
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨B, hB⟩ := pole_bound I d
  obtain ⟨C, hC⟩ := transverse_bound F hj
  have hjoint (ε : ℝ) (q : Config I (d + 1)) :
      (ε ^ d)⁻¹ * (∫ a, joint F ε (q, a) ∂sphUnif (d + 1)) =
        F (ambient q) * ((ε ^ d)⁻¹ * ∫ a : Sph (d + 1), hemisphereWeight a (ambient q) *
          cap ε a (mean (ambient q)) ∂sphUnif (d + 1)) := by
    simp only [joint, mul_assoc, integral_const_mul, mul_left_comm ((ε ^ d)⁻¹)]
  have hl : Tendsto (fun ε : ℝ => ∫ q, (ε ^ d)⁻¹ *
      (∫ a, joint F ε (q, a) ∂sphUnif (d + 1)) ∂productUnif I (d + 1)) (𝓝[>] 0)
      (𝓝 (∫ q, k * (F (ambient q) * meanWeight (ambient q)) ∂productUnif I (d + 1))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖F‖ * B)
    · exact Eventually.of_forall fun ε =>
        ((measurable_joint F ε).stronglyMeasurable.integral_prod_right'.const_mul
          ((ε ^ d)⁻¹)).aestronglyMeasurable
    · refine hp.mono fun ε hε => Eventually.of_forall fun q => ?_
      rw [hjoint, norm_mul]
      exact mul_le_mul (F.norm_coe_le_norm _) (hB q ε hε) (norm_nonneg _)
        (norm_nonneg _)
    · exact integrable_const _
    · apply Eventually.of_forall
      intro q
      have h := (tendsto_const_nhds (x := F (ambient q))).mul (pole_limit q)
      simp_rw [hjoint]
      simpa only [k, mul_comm (F (ambient q)), mul_assoc] using h
  have hr : Tendsto (fun ε : ℝ => ∫ a, (ε ^ d)⁻¹ *
      (∫ q, joint F ε (q, a) ∂productUnif I (d + 1)) ∂sphUnif (d + 1)) (𝓝[>] 0)
      (𝓝 (∫ a, b * (peakConstant d * ∫ z, F (rotatedChart a (gauge z)) * sliceDensity z)
        ∂sphUnif (d + 1))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    · exact Eventually.of_forall fun ε =>
        ((measurable_joint F ε).stronglyMeasurable.integral_prod_left'.const_mul
          ((ε ^ d)⁻¹)).aestronglyMeasurable
    · exact hp.mono fun ε hε => Eventually.of_forall fun a => by
        rw [joint_rotate]
        exact hC a ε hε
    · exact integrable_const _
    · exact Eventually.of_forall fun a => by
        simp_rw [joint_rotate]
        exact transverse_limit F a hj
  have he := tendsto_nhds_unique (hl.congr' (hp.mono fun ε hε => by
    simp only [integral_const_mul]
    have hi : Integrable (Function.uncurry (fun q a => joint F ε (q, a)))
        ((productUnif I (d + 1)).prod (sphUnif (d + 1))) := integrable_joint F hε
    rw [integral_integral_swap hi])) hr
  simp only [integral_const_mul] at he
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hk.ne').mpr
  rw [mul_comm _ k, he]
  ring

end

end SigmaModel.DriftMeanCoordinates







