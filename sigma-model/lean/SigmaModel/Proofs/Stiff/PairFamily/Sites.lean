module

public import SigmaModel.Proofs.Stiff.PairFamily.Uniform
public import SigmaModel.Proofs.Stiff.Interpolation.Site
public import SigmaModel.Proofs.Stiff.Interpolation.Chart

/-!
# PairFamily: site terms with moving centres
The penalty and the wall of P2:L2483–2486 read a radial chord whose centre depends on the
parameters. Their site Hessians are bounded and continuous in the centre uniformly in the site
variables: far from the origin the profile is linear (P2:L2538–2546).
-/

public section

namespace SigmaModel.PairFamily

open Set Filter MeasureTheory intervalIntegral
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.ConditionalInterpolation
open scoped Topology RealInnerProductSpace

variable {d : ℕ} {η : ℝ → ℝ} {c S : ℝ} (χ : PassProfile (1/4) (1/2))

/-- A profile with compactly supported second derivative is linear far out. -/
theorem ramp_far (h : Hump η c S) {s : ℝ} (hs : |S| ≤ s) :
    ramp η s = ConditionalInterpolation.slope η S * s - ∫ r in (0 : ℝ)..|S|, r * η r := by
  have hη := h.smooth.continuous
  have hc : Continuous fun r => r * η r := continuous_id.mul hη
  have h1 : (∫ r in (0 : ℝ)..s, r * η r) - (∫ r in (0 : ℝ)..|S|, r * η r) =
      ∫ r in |S|..s, r * η r :=
    integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  have h2 : ∫ r in |S|..s, r * η r = 0 := by
    refine integral_zero_ae (Eventually.of_forall fun r hr => ?_)
    rw [uIoc_of_le hs] at hr
    rw [h.high r ((le_abs_self S).trans_lt hr.1), mul_zero]
  rw [ramp_eq hη, h.slope_const ((le_abs_self S).trans hs)]
  linarith

theorem siteFn_joint_smooth (h : Hump η c S) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Amb d × Amb d => siteFn η χ p.1 p.2)
      (Metric.ball 0 1 ×ˢ univ) := by
  have ha : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Amb d × Amb d => Real.sqrt (1 - ‖p.1‖^2)) (Metric.ball 0 1 ×ˢ univ) := by
    apply (contDiffOn_const.sub (contDiff_fst.norm_sq ℝ).contDiffOn).sqrt
    intro p hp
    have h : ‖p.1‖ < 1 := by simpa using hp.1
    nlinarith [norm_nonneg p.1]
  have hs := ((contDiffOn_const (c := (1 : ℝ))).sub ha |>.add (ha.mul
    ((radial_smooth (χ := χ) (d := d)).comp contDiff_snd).contDiffOn)).sub
      ((contDiff_fst.inner ℝ contDiff_snd).contDiffOn)
  exact (ramp_smooth h.smooth).comp_contDiffOn hs

private theorem radial_norm_le (u : Amb d) :
    ‖iteratedFDeriv ℝ 2 (radial χ : Amb d → ℝ) u‖ ≤ 2 := by
  have h2 : ContDiff ℝ 2 (radial χ : Amb d → ℝ) :=
    radial_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [Real.norm_eq_abs]
  exact ConditionalConvexity.form_bound _ (ConditionalConvexity.fderiv2_symm h2 u)
    (fun v => (radial_second (χ := χ) u v).1) (by norm_num)
    (fun v => (radial_second (χ := χ) u v).2) v w

/-- Far from the origin only the factor `slope η S` times the height of the centre remains. -/
private theorem site_far (h : Hump η c S) {v u : Amb d} (hv : ‖v‖ ≤ 1/8)
    (hu : 2 + 2 * |S| < ‖u‖) :
    iteratedFDeriv ℝ 2 (siteFn η χ v) u =
      (ConditionalInterpolation.slope η S * Real.sqrt (1 - ‖v‖^2)) •
        iteratedFDeriv ℝ 2 (radial χ : Amb d → ℝ) u := by
  set a := Real.sqrt (1 - ‖v‖^2) with ha
  set m := ConditionalInterpolation.slope η S with hm
  set C := m * (1 - a) - ∫ r in (0 : ℝ)..|S|, r * η r with hC
  have hfar : |S| < chordFn χ v u := by
    by_contra hc
    exact absurd (chord_bounded (χ := χ) hv (abs_nonneg S) (not_lt.mp hc)) (not_le.mpr hu)
  have hcont : Continuous (chordFn χ v : Amb d → ℝ) := chord_polyJets.1.continuous
  have he : siteFn η χ v =ᶠ[𝓝 u] fun w =>
      ((m * a) • radial χ w + (-(m • innerSL ℝ v)) w) + C := by
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hfar)] with w hw
    rw [siteFn, ramp_far h hw.le, chordFn, ← ha, ← hm, hC]
    simp only [neg_apply, smul_apply, coe_innerSL_apply, smul_eq_mul]
    ring
  have h2 : ContDiff ℝ 2 (radial χ : Amb d → ℝ) :=
    radial_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  set L : Amb d →L[ℝ] ℝ := -(m • innerSL ℝ v) with hL
  have hf1 : ContDiffAt ℝ 2 (fun w : Amb d => (m * a) • radial χ w) u :=
    (h2.const_smul _).contDiffAt
  have hf2 : ContDiffAt ℝ 2 (fun w : Amb d => L w) u := L.contDiff.contDiffAt
  rw [(he.iteratedFDeriv ℝ 2).eq_of_nhds]
  have h3 : iteratedFDeriv ℝ 2 (fun w => ((m * a) • radial χ w + L w) + C) u =
      iteratedFDeriv ℝ 2 (fun w => (m * a) • radial χ w + L w) u := by
    have h12 : ContDiffAt ℝ 2 (fun w : Amb d => (m * a) • radial χ w + L w) u := hf1.add hf2
    have h4 := fun_iteratedFDeriv_add_apply h12 (contDiffAt_const (c := C))
    rw [h4, iteratedFDeriv_const_of_ne two_ne_zero, Pi.zero_apply, add_zero]
  have h5 : iteratedFDeriv ℝ 2 (fun w : Amb d => L w) u = 0 := by
    have hd : fderiv ℝ (fun w : Amb d => L w) = fun _ => L := funext fun _ => L.fderiv
    have h6 : ‖iteratedFDeriv ℝ 2 (fun w : Amb d => L w) u‖ = 0 := by
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, hd]
      simp
    exact norm_eq_zero.mp h6
  rw [h3, fun_iteratedFDeriv_add_apply hf1 hf2, h5, add_zero,
    iteratedFDeriv_const_smul_apply' h2.contDiffAt]

/-- The slice of the joint second derivative. -/
private theorem site_slice (h : Hump η c S) {v : Amb d} (hv : ‖v‖ < 1) (u : Amb d) :
    iteratedFDeriv ℝ 2 (siteFn η χ v) u =
      ContinuousMultilinearMap.compContinuousLinearMap
        (iteratedFDeriv ℝ 2 (fun p : Amb d × Amb d => siteFn η χ p.1 p.2) (v, u))
        (fun _ => ContinuousLinearMap.inr ℝ (Amb d) (Amb d)) := by
  have he : (v, (0 : Amb d)) + ContinuousLinearMap.inr ℝ (Amb d) (Amb d) u = (v, u) := by simp
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : Amb d × Amb d => siteFn η χ p.1 p.2)
      ((v, (0 : Amb d)) + ContinuousLinearMap.inr ℝ (Amb d) (Amb d) u) := by
    rw [he]
    exact (siteFn_joint_smooth χ h).contDiffAt
      ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨by simpa using hv, trivial⟩)
  have h1 := iteratedFDeriv_comp_affine (ContinuousLinearMap.inr ℝ (Amb d) (Amb d))
    (v, (0 : Amb d)) hs 2
  rw [he] at h1
  have e : (fun y => (fun p : Amb d × Amb d => siteFn η χ p.1 p.2)
      ((v, (0 : Amb d)) + ContinuousLinearMap.inr ℝ (Amb d) (Amb d) y)) = siteFn η χ v := by
    funext y
    simp
  rwa [e] at h1

/-- The site Hessian is continuous in the centre, uniformly in the site variable. -/
theorem site_unif (h : Hump η c S) {v₀ : Amb d} (hv₀ : ‖v₀‖ < 1/8) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 v₀, ∀ u : Amb d,
      ‖iteratedFDeriv ℝ 2 (siteFn η χ v) u - iteratedFDeriv ℝ 2 (siteFn η χ v₀) u‖ ≤ ε := by
  set R := 2 + 2 * |S| with hR
  set G := fun p : Amb d × Amb d => siteFn η χ p.1 p.2 with hG
  have hsm : ∀ p : Amb d × Amb d, ‖p.1‖ ≤ 1/8 →
      ContinuousAt (iteratedFDeriv ℝ 2 G) p := by
    intro p hp
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) G p := (siteFn_joint_smooth χ h).contDiffAt
      ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds
        ⟨by simpa using hp.trans_lt (by norm_num : (1/8 : ℝ) < 1), trivial⟩)
    exact (h1.of_le (WithTop.coe_le_coe.mpr le_top)).continuousAt_iteratedFDeriv
      (le_refl (2 : WithTop ℕ∞))
  set K := Metric.closedBall (0 : Amb d) (1/8) ×ˢ Metric.closedBall (0 : Amb d) R with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have huc : UniformContinuousOn (iteratedFDeriv ℝ 2 G) K :=
    hKc.uniformContinuousOn_of_continuous fun p hp =>
      (hsm p (by simpa using hp.1)).continuousWithinAt
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff_le.mp huc ε hε
  have hfar : Continuous fun v : Amb d =>
      ConditionalInterpolation.slope η S * Real.sqrt (1 - ‖v‖^2) :=
    continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_norm.pow 2)))
  have h1 : ∀ᶠ v in 𝓝 v₀, ‖v‖ < 1/8 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds hv₀)
  have h2 : ∀ᶠ v in 𝓝 v₀, dist v v₀ ≤ δ :=
    eventually_of_mem (Metric.closedBall_mem_nhds v₀ hδ) fun v hv => hv
  have h3 : ∀ᶠ v in 𝓝 v₀, dist (ConditionalInterpolation.slope η S * Real.sqrt (1 - ‖v‖^2))
      (ConditionalInterpolation.slope η S * Real.sqrt (1 - ‖v₀‖^2)) < ε/2 :=
    Metric.tendsto_nhds.mp hfar.continuousAt _ (half_pos hε)
  filter_upwards [h1, h2, h3] with v hv hvd hva u
  by_cases hu : ‖u‖ ≤ R
  · rw [site_slice χ h (hv.trans (by norm_num)), site_slice χ h (hv₀.trans (by norm_num))]
    have e : ∀ A B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Amb d × Amb d) ℝ,
        A.compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ (Amb d) (Amb d)) -
          B.compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ (Amb d) (Amb d)) =
        (A - B).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ (Amb d) (Amb d)) := by
      intro A B
      ext m
      rfl
    rw [e]
    refine (norm_compLinear_le _ (ContinuousLinearMap.norm_inr_le_one ℝ (Amb d) (Amb d)) _).trans ?_
    rw [← dist_eq_norm]
    refine hclose (v, u) ⟨by simpa using hv.le, by simpa using hu⟩ (v₀, u)
      ⟨by simpa using hv₀.le, by simpa using hu⟩ ?_
    rw [Prod.dist_eq, dist_self]
    exact max_le hvd hδ.le
  · rw [site_far χ h hv.le (lt_of_not_ge hu), site_far χ h hv₀.le (lt_of_not_ge hu),
      ← sub_smul, norm_smul, ← dist_eq_norm]
    refine (mul_le_mul hva.le (radial_norm_le χ u) (norm_nonneg _) (half_pos hε).le).trans_eq ?_
    ring

private theorem site_norm_le (h : Hump η c S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : Amb d, ‖v‖ ≤ 1/8 → ∀ u : Amb d,
      ‖iteratedFDeriv ℝ 2 (siteFn η χ v) u‖ ≤ M := by
  obtain ⟨M, hM, hb⟩ := ConditionalInterpolation.site_second_bound (χ := χ) (d := d) h
  refine ⟨M, hM, fun v hv u => ?_⟩
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [Real.norm_eq_abs]
  exact hb v hv u x y

/-! ### The sum over the sites -/

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

local notation "P" => (κ → ℝ)
local notation "Z" => EuclidCoords ι d

/-- The sum of the site terms with the centres `v`. -/
@[expose] noncomputable def siteSum (η : ℝ → ℝ) (v : ι → Amb d) (z : Z) : ℝ :=
  ∑ x, siteFn η χ (v x) (euclidSite z x)

omit [DecidableEq ι] in
private theorem term_smooth (h : Hump η c S) (v : Amb d) (x : ι) :
    ContDiff ℝ 2 (fun w : Z => siteFn η χ v (siteL x w)) :=
  ((site_polyJets (χ := χ) (v := v) h).1.of_le (WithTop.coe_le_coe.mpr le_top)).comp
    (siteL x).contDiff

omit [DecidableEq ι] in
private theorem siteSum_two (h : Hump η c S) (v : ι → Amb d) (z : Z) :
    iteratedFDeriv ℝ 2 (siteSum χ η v) z =
      ∑ x, (iteratedFDeriv ℝ 2 (siteFn η χ (v x)) (euclidSite z x)).compContinuousLinearMap
        (fun _ => (siteL x : Z →L[ℝ] Amb d)) := by
  change iteratedFDeriv ℝ 2 (fun w : Z => ∑ x, siteFn η χ (v x) (siteL x w)) z = _
  rw [iteratedFDeriv_fun_sum_apply fun x _ => (term_smooth χ h (v x) x).contDiffAt]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hs : ContDiff ℝ 2 (siteFn η χ (v x)) :=
    (site_polyJets (χ := χ) (v := v x) h).1.of_le (WithTop.coe_le_coe.mpr le_top)
  exact (siteL x).iteratedFDeriv_comp_right hs z (by norm_num)

omit [DecidableEq ι] in
theorem siteSum_contDiff (h : Hump η c S) (v : ι → Amb d) :
    ContDiff ℝ 2 (siteSum χ η v : Z → ℝ) :=
  ContDiff.sum fun x _ => term_smooth χ h (v x) x

omit [Fintype κ] [DecidableEq ι] in
/-- The Hessian of the site sum with moving centres. -/
theorem siteSum_hessNice (h : Hump η c S) {v : P → ι → Amb d} {θ₀ : P}
    (hv : ContinuousAt v θ₀) (h0 : ∀ x, ‖v θ₀ x‖ < 1/8) :
    HessNice (fun θ (z : Z) => siteSum χ η (v θ) z) θ₀ := by
  obtain ⟨M, hM, hb⟩ := site_norm_le χ (d := d) h
  have hsmall : ∀ᶠ θ in 𝓝 θ₀, ∀ x, ‖v θ x‖ < 1/8 := by
    rw [eventually_all]
    intro x
    exact ((continuousAt_pi.mp hv x).norm).eventually (gt_mem_nhds (h0 x))
  refine ⟨Eventually.of_forall fun θ => siteSum_contDiff χ h _, ?_, fun ε hε => ?_⟩
  · refine ⟨∑ x : ι, M * ‖(siteL x : Z →L[ℝ] Amb d)‖ ^ 2, hsmall.mono fun θ hθ z => ?_⟩
    rw [siteSum_two χ h]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (hb _ (hθ x).le _) (by positivity)
  · set N : ℝ := ∑ x : ι, ‖(siteL x : Z →L[ℝ] Amb d)‖ ^ 2 with hN
    have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => by positivity
    set δ := ε / (N + 1) with hδ
    have hδ0 : 0 < δ := div_pos hε (by positivity)
    have huni : ∀ᶠ θ in 𝓝 θ₀, ∀ x, ∀ u : Amb d,
        ‖iteratedFDeriv ℝ 2 (siteFn η χ (v θ x)) u -
          iteratedFDeriv ℝ 2 (siteFn η χ (v θ₀ x)) u‖ ≤ δ := by
      rw [eventually_all]
      intro x
      exact (continuousAt_pi.mp hv x).eventually (site_unif χ h (h0 x) hδ0)
    filter_upwards [huni] with θ hθ z
    rw [siteSum_two χ h, siteSum_two χ h, ← Finset.sum_sub_distrib]
    have e : ∀ (x : ι) (A B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Amb d) ℝ),
        A.compContinuousLinearMap (fun _ => (siteL x : Z →L[ℝ] Amb d)) -
          B.compContinuousLinearMap (fun _ => (siteL x : Z →L[ℝ] Amb d)) =
        (A - B).compContinuousLinearMap (fun _ => (siteL x : Z →L[ℝ] Amb d)) := by
      intro x A B
      ext m
      rfl
    have hterm : ∀ x : ι,
        ‖(iteratedFDeriv ℝ 2 (siteFn η χ (v θ x)) (euclidSite z x)).compContinuousLinearMap
            (fun _ => (siteL x : Z →L[ℝ] Amb d)) -
          (iteratedFDeriv ℝ 2 (siteFn η χ (v θ₀ x)) (euclidSite z x)).compContinuousLinearMap
            (fun _ => (siteL x : Z →L[ℝ] Amb d))‖ ≤
          δ * ‖(siteL x : Z →L[ℝ] Amb d)‖ ^ 2 := by
      intro x
      rw [e]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (hθ x _) (by positivity)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => hterm x).trans ?_)
    rw [← Finset.mul_sum, ← hN, hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

omit [DecidableEq ι] in
theorem siteSum_smooth_joint (h : Hump η c S) {U : Set P} {v : P → ι → Amb d}
    (hv : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞) (fun θ => v θ x) U)
    (hb : ∀ θ ∈ U, ∀ x, ‖v θ x‖ < 1/8) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : P × Z => siteSum χ η (v p.1) p.2) (U ×ˢ univ) := by
  have hterm : ∀ x : ι, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : P × Z => siteFn η χ (v p.1 x) (siteL x p.2)) (U ×ˢ univ) := by
    intro x
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : P × Z => (v p.1 x, siteL x p.2))
        (U ×ˢ univ) :=
      ((hv x).comp contDiff_fst.contDiffOn fun _ h => h.1).prodMk
        (((siteL x).contDiff.comp contDiff_snd).contDiffOn)
    have h2 : MapsTo (fun p : P × Z => (v p.1 x, siteL x p.2)) (U ×ˢ univ)
        (Metric.ball (0 : Amb d) 1 ×ˢ univ) := fun p hp =>
      ⟨by simpa using (hb _ hp.1 x).trans (by norm_num : (1/8 : ℝ) < 1), trivial⟩
    have h3 := (siteFn_joint_smooth χ h).comp h1 h2
    exact h3
  have h4 := ContDiffOn.sum (s := Finset.univ) fun x _ => hterm x
  refine h4.congr fun p _ => ?_
  simp only [siteSum, siteL_apply]

private theorem temperate_of_polyJets {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : A → B} (h : PolyJets f) :
    f.HasTemperateGrowth :=
  ⟨h.1, fun n => let ⟨C, k, _, hb⟩ := h.2 n; ⟨k, C, hb⟩⟩

omit [DecidableEq ι] in
/-- Near a parameter the site sum has an extension of temperate growth. -/
theorem siteSum_extension (h : Hump η c S) {U : Set P} (hU : IsOpen U) {v : P → ι → Amb d}
    (hv : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞) (fun θ => v θ x) U)
    (hb : ∀ θ ∈ U, ∀ x, ‖v θ x‖ < 1/8) (t : P) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall t (2*r) ⊆ U) :
    ∃ G : P × Z → ℝ, G.HasTemperateGrowth ∧
      ∀ s ∈ Metric.closedBall t r, ∀ z, G (s, z) = siteSum χ η (v s) z := by
  classical
  have hheight : ∀ x, ContDiffOn ℝ (⊤ : ℕ∞) (fun θ => Real.sqrt (1 - ‖v θ x‖^2)) U := by
    intro x
    exact (contDiffOn_const.sub ((hv x).norm_sq ℝ)).sqrt fun θ hθ => by
      nlinarith [hb θ hθ x, norm_nonneg (v θ x)]
  choose w hwg hwe using fun x => RegularFamily.extend_coefficient hU (hv x) t hr hsub
  choose a hag hae using fun x => RegularFamily.extend_coefficient hU (hheight x) t hr hsub
  have hrad : (radial χ : Amb d → ℝ).HasTemperateGrowth :=
    temperate_of_polyJets radial_polyJets
  let F := fun (x : ι) (p : P × Z) => 1 - a x p.1 +
    a x p.1 * radial χ (siteL x p.2) - inner ℝ (w x p.1) (siteL x p.2)
  have hF (x : ι) : (F x).HasTemperateGrowth := by
    have h1 := (hag x).comp (ContinuousLinearMap.fst ℝ P Z).hasTemperateGrowth
    have h2 := ((siteL (d := d) x).comp (ContinuousLinearMap.snd ℝ P Z)).hasTemperateGrowth
    have h3 := (hwg x).comp (ContinuousLinearMap.fst ℝ P Z).hasTemperateGrowth
    exact ((Function.HasTemperateGrowth.const _).sub h1 |>.add
      (h1.mul (hrad.comp h2))).sub ((innerSL ℝ).bilinear_hasTemperateGrowth h3 h2)
  have hramp : (ramp η).HasTemperateGrowth := temperate_of_polyJets h.polyJets
  refine ⟨fun p => ∑ x, ramp η (F x p),
    Function.HasTemperateGrowth.sum fun x _ => hramp.comp (hF x), fun s hs z => ?_⟩
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [F, hae x hs, hwe x hs, siteL_apply, siteFn, chordFn]

end SigmaModel.PairFamily
