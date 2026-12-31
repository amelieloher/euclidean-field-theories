module

public import KPZ.Statements.Foundations.Bridge
import KPZ.Proofs.Foundations.Bridge.Law
import KPZ.Proofs.Foundations.Split.Gluing
import KPZ.Proofs.Foundations.Split.Density
import KPZ.Proofs.Common.Bridge

/-!
# Splitting a Brownian bridge

The product law of a Gaussian joining point and two standard bridges gives the full bridge
after gluing. The two clamped paths depend on the joining point and their respective subbridge.
-/

namespace KPZ.Foundations

open MeasureTheory ProbabilityTheory
open scoped unitInterval ENNReal NNReal

noncomputable section

private abbrev StdPath := C(I, Plane)

private def timeClip (s t u : ℝ) : I :=
  Set.projIcc 0 1 zero_le_one ((u - s) / (t - s))

private theorem timeClip_inside {s t u : ℝ} (hst : s < t) (hs : s ≤ u) (ht : u ≤ t) :
    (timeClip s t u : ℝ) = (u - s) / (t - s) := by
  change max 0 (min 1 ((u - s) / (t - s))) = _
  rw [min_eq_right ((div_le_one (sub_pos.mpr hst)).2 (sub_le_sub_right ht s)),
    max_eq_right (div_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hst.le))]

private theorem timeClip_clamp (s t u : ℝ) (hst : s < t) :
    timeClip s t (max s (min t u)) = timeClip s t u := by
  apply Subtype.ext
  have hh : (max s (min t u) - s) / (t - s) = (timeClip s t u : ℝ) := by
    let f : ℝ → ℝ := fun w => (w - s) / (t - s)
    have hm : Monotone f := fun _ _ h => div_le_div_of_nonneg_right
      (sub_le_sub_right h s) (sub_nonneg.mpr hst.le)
    change f (max s (min t u)) = max 0 (min 1 (f u))
    rw [hm.map_max, hm.map_min, show f s = 0 by simp [f],
      show f t = 1 by exact div_self (sub_ne_zero.mpr hst.ne')]
  rw [timeClip_inside hst (le_max_left _ _) (max_le hst.le (min_le_left _ _)), hh]

private def cutFraction (s r t : ℝ) : ℝ := (r - s) / (t - s)

private def joiningVariance (s r t : ℝ) : ℝ := (t - s) *
  (cutFraction s r t * (1 - cutFraction s r t))

private def joiningPoint (s r t : ℝ) (x y g : Plane) : Plane :=
  x + cutFraction s r t • (y - x) + Real.sqrt (joiningVariance s r t) • g

private theorem cut_pos {s r t : ℝ} (hsr : s < r) (hrt : r < t) : 0 < cutFraction s r t :=
  div_pos (sub_pos.mpr hsr) (sub_pos.mpr (hsr.trans hrt))

private theorem cut_lt_one {s r t : ℝ} (hsr : s < r) (hrt : r < t) : cutFraction s r t < 1 :=
  (div_lt_one (sub_pos.mpr (hsr.trans hrt))).2 (sub_lt_sub_right hrt s)

private theorem sqrt_left {s r t : ℝ} (hsr : s < r) (hrt : r < t) :
    Real.sqrt (t - s) * Real.sqrt (cutFraction s r t) = Real.sqrt (r - s) := by
  rw [← Real.sqrt_mul (sub_nonneg.mpr (hsr.trans hrt).le), cutFraction,
    mul_div_cancel₀ _ (sub_ne_zero.mpr (hsr.trans hrt).ne')]

private theorem sqrt_right {s r t : ℝ} (hsr : s < r) (hrt : r < t) :
    Real.sqrt (t - s) * Real.sqrt (1 - cutFraction s r t) = Real.sqrt (t - r) := by
  rw [← Real.sqrt_mul (sub_nonneg.mpr (hsr.trans hrt).le), mul_sub, mul_one, cutFraction,
    mul_div_cancel₀ _ (sub_ne_zero.mpr (hsr.trans hrt).ne')]
  congr 1
  ring

private theorem normalized_left {s r t u : ℝ} (hsr : s < r) (hrt : r < t)
    (hs : s ≤ u) (hr : u ≤ r) :
    splitLeft (cutFraction s r t) (timeClip s t u) = timeClip s r u ∧
    splitRight (cutFraction s r t) (timeClip s t u) = 0 ∧
    (timeClip s t u : ℝ) = cutFraction s r t * timeClip s r u := by
  have hst := hsr.trans hrt
  have hq := cut_pos hsr hrt
  have hq' := cut_lt_one hsr hrt
  have he : (timeClip s t u : ℝ) = cutFraction s r t * timeClip s r u := by
    rw [timeClip_inside hst hs (hr.trans hrt.le), timeClip_inside hsr hs hr, cutFraction]
    field_simp [sub_ne_zero.mpr hsr.ne', sub_ne_zero.mpr hst.ne']
  refine ⟨?_, ?_, he⟩
  · change Set.projIcc 0 1 zero_le_one ((timeClip s t u : ℝ) / cutFraction s r t) = _
    rw [he, mul_comm, mul_div_cancel_right₀ _ hq.ne', Set.projIcc_val]
  · apply Subtype.ext
    have hh : (timeClip s t u : ℝ) ≤ cutFraction s r t := by
      rw [he]
      exact mul_le_of_le_one_right hq.le (timeClip s r u).2.2
    change max 0 (min 1 (((timeClip s t u : ℝ) - cutFraction s r t) /
      (1 - cutFraction s r t))) = 0
    exact max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) (sub_nonneg.mpr hq'.le)))

private theorem normalized_right {s r t u : ℝ} (hsr : s < r) (hrt : r < t)
    (hr : r ≤ u) (ht : u ≤ t) :
    splitLeft (cutFraction s r t) (timeClip s t u) = 1 ∧
    splitRight (cutFraction s r t) (timeClip s t u) = timeClip r t u ∧
    (timeClip s t u : ℝ) = cutFraction s r t + (1 - cutFraction s r t) * timeClip r t u := by
  have hst := hsr.trans hrt
  have hq := cut_pos hsr hrt
  have hq' := cut_lt_one hsr hrt
  have he : (timeClip s t u : ℝ) = cutFraction s r t + (1 - cutFraction s r t) * timeClip r t u := by
    rw [timeClip_inside hst (hsr.le.trans hr) ht, timeClip_inside hrt hr ht, cutFraction]
    field_simp [sub_ne_zero.mpr hrt.ne', sub_ne_zero.mpr hst.ne']
    ring
  refine ⟨?_, ?_, he⟩
  · apply Subtype.ext
    have hh : cutFraction s r t ≤ (timeClip s t u : ℝ) := by
      rw [he]
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hq'.le) (timeClip r t u).2.1)
    change max 0 (min 1 ((timeClip s t u : ℝ) / cutFraction s r t)) = 1
    rw [min_eq_left ((one_le_div hq).2 hh), max_eq_right zero_le_one]
  · change Set.projIcc 0 1 zero_le_one (((timeClip s t u : ℝ) - cutFraction s r t) /
      (1 - cutFraction s r t)) = _
    rw [he, add_sub_cancel_left, mul_comm, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hq'.ne'),
      Set.projIcc_val]

private theorem clamp_glued_left {s r t : ℝ} (hsr : s < r) (hrt : r < t)
    (x y : Plane) (p : Plane × (StdPath × StdPath)) (hp : p.2.2 0 = 0) :
    Path.clamp s r (bridgePath s t x y (splitGlue (cutFraction s r t) p)) =
      bridgePath s r x (joiningPoint s r t x y p.1) p.2.1 := by
  apply ContinuousMap.ext
  intro u
  let w := max s (min r u)
  obtain ⟨hL, hR, hθ⟩ := normalized_left hsr hrt
    (show s ≤ w from le_max_left _ _) (show w ≤ r from max_le hsr.le (min_le_left _ _))
  let q := cutFraction s r t
  change x + (timeClip s t w : ℝ) • (y - x) + Real.sqrt (t - s) •
    ((Real.sqrt (q * (1 - q)) * ((splitLeft q (timeClip s t w) : ℝ) -
      splitRight q (timeClip s t w))) • p.1 +
      (Real.sqrt q • p.2.1 (splitLeft q (timeClip s t w)) +
        Real.sqrt (1 - q) • p.2.2 (splitRight q (timeClip s t w)))) =
    x + (timeClip s r u : ℝ) • (joiningPoint s r t x y p.1 - x) +
      Real.sqrt (r - s) • p.2.1 (timeClip s r u)
  rw [hL, hR, hθ, timeClip_clamp s r u hsr, hp]
  simp only [show ((0 : I) : ℝ) = 0 from rfl, sub_zero, smul_zero, add_zero, joiningPoint, joiningVariance,
    Real.sqrt_mul (sub_nonneg.mpr (hsr.trans hrt).le), smul_add, smul_smul]
  rw [sqrt_left hsr hrt]
  module

private theorem clamp_glued_right {s r t : ℝ} (hsr : s < r) (hrt : r < t)
    (x y : Plane) (p : Plane × (StdPath × StdPath)) (hp : p.2.1 1 = 0) :
    Path.clamp r t (bridgePath s t x y (splitGlue (cutFraction s r t) p)) =
      bridgePath r t (joiningPoint s r t x y p.1) y p.2.2 := by
  apply ContinuousMap.ext
  intro u
  let w := max r (min t u)
  obtain ⟨hL, hR, hθ⟩ := normalized_right hsr hrt
    (show r ≤ w from le_max_left _ _) (show w ≤ t from max_le hrt.le (min_le_left _ _))
  let q := cutFraction s r t
  change x + (timeClip s t w : ℝ) • (y - x) + Real.sqrt (t - s) •
    ((Real.sqrt (q * (1 - q)) * ((splitLeft q (timeClip s t w) : ℝ) -
      splitRight q (timeClip s t w))) • p.1 +
      (Real.sqrt q • p.2.1 (splitLeft q (timeClip s t w)) +
        Real.sqrt (1 - q) • p.2.2 (splitRight q (timeClip s t w)))) =
    joiningPoint s r t x y p.1 + (timeClip r t u : ℝ) • (y - joiningPoint s r t x y p.1) +
      Real.sqrt (t - r) • p.2.2 (timeClip r t u)
  rw [hL, hR, hθ, timeClip_clamp r t u hrt, hp]
  simp only [show ((1 : I) : ℝ) = 1 from rfl, smul_zero, zero_add, joiningPoint, joiningVariance,
    Real.sqrt_mul (sub_nonneg.mpr (hsr.trans hrt).le), smul_add, smul_smul]
  rw [sqrt_right hsr hrt]
  module

private theorem joiningVariance_eq {s r t : ℝ} (hsr : s < r) (hrt : r < t) :
    joiningVariance s r t = (r - s) * (t - r) / (t - s) := by
  unfold joiningVariance cutFraction
  field_simp [sub_ne_zero.mpr (hsr.trans hrt).ne']
  ring

private theorem measurable_bridge_constructor (s t : ℝ) :
    Measurable (fun p : (Plane × Plane) × StdPath => bridgePath s t p.1.1 p.1.2 p.2) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro u
  change Measurable (fun p : (Plane × Plane) × StdPath =>
    p.1.1 + (timeClip s t u : ℝ) • (p.1.2 - p.1.1) +
      Real.sqrt (t - s) • p.2 (timeClip s t u))
  exact (measurable_fst.fst.add
    ((measurable_const_smul _).comp (measurable_fst.snd.sub measurable_fst.fst))).add
      ((measurable_const_smul _).comp ((ContinuousMap.measurable_eval _).comp measurable_snd))

private theorem measurable_joiningPoint (s r t : ℝ) (x y : Plane) :
    Measurable (joiningPoint s r t x y) := by
  unfold joiningPoint
  fun_prop

private theorem joiningPoint_law {s r t : ℝ} (hsr : s < r) (hrt : r < t) (x y : Plane) :
    (stdGaussian Plane).map (joiningPoint s r t x y) =
      volume.withDensity (fun z => ENNReal.ofReal
        (heatKernel (r - s) (z - x) * heatKernel (t - r) (y - z) / heatKernel (t - s) (y - x))) := by
  have ha := sub_pos.mpr hsr
  have hb := sub_pos.mpr hrt
  have hv : 0 < joiningVariance s r t := by
    rw [joiningVariance_eq hsr hrt]
    exact div_pos (mul_pos ha hb) (sub_pos.mpr (hsr.trans hrt))
  let v : ℝ≥0 := ⟨joiningVariance s r t, hv.le⟩
  have hv' : v ≠ 0 := fun h => hv.ne' (congrArg NNReal.toReal h)
  let m := x + cutFraction s r t • (y - x)
  change (stdGaussian Plane).map (fun g => m + Real.sqrt v • g) = _
  rw [split_gaussian_density m v hv']
  congr 1
  funext z
  change ENNReal.ofReal (heatKernel (joiningVariance s r t) (z - m)) = _
  have hab : r - s + (t - r) = t - s := by ring
  have he := split_heat_ratio _ _ ha hb x y z
  rw [hab] at he
  rw [he, joiningVariance_eq hsr hrt]
  rfl

private theorem ae_split_endpoints :
    ∀ᵐ p : Plane × (StdPath × StdPath) ∂splitInputs, p.2.1 1 = 0 ∧ p.2.2 0 = 0 := by
  have h : IsStdBridge KPZ.stdBridge := stdBridge
  let := h.isProbabilityMeasure
  let μ := KPZ.stdBridge
  have h₁ := (measurePreserving_fst (μ := μ) (ν := μ)).comp
    (measurePreserving_snd (μ := stdGaussian Plane) (ν := μ.prod μ))
  have h₂ := (measurePreserving_snd (μ := μ) (ν := μ)).comp
    (measurePreserving_snd (μ := stdGaussian Plane) (ν := μ.prod μ))
  have ha₁ : ∀ᵐ p : Plane × (StdPath × StdPath) ∂splitInputs, p.2.1 1 = 0 := by
    exact ae_of_ae_map (μ := splitInputs) (p := fun b : StdPath => b 1 = 0)
      h₁.measurable.aemeasurable (by
        unfold splitInputs
        rw [h₁.map_eq]
        exact split_bridge_endpoints.mono (fun _ hb => hb.2))
  have ha₂ : ∀ᵐ p : Plane × (StdPath × StdPath) ∂splitInputs, p.2.2 0 = 0 := by
    exact ae_of_ae_map (μ := splitInputs) (p := fun b : StdPath => b 0 = 0)
      h₂.measurable.aemeasurable (by
        unfold splitInputs
        rw [h₂.map_eq]
        exact split_bridge_endpoints.mono (fun _ hb => hb.1))
  exact ha₁.and ha₂

private theorem integrate_splitInputs (F : Plane → StdPath × StdPath → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) (z : Plane → Plane) (hz : Measurable z) :
    (∫⁻ p, F (z p.1) p.2 ∂splitInputs) =
      ∫⁻ w, ∫⁻ p, F w p ∂(KPZ.stdBridge.prod KPZ.stdBridge) ∂((stdGaussian Plane).map z) := by
  let h : IsStdBridge KPZ.stdBridge := stdBridge
  let := h.isProbabilityMeasure
  let ν := KPZ.stdBridge.prod KPZ.stdBridge
  have hm : Measurable (fun p : Plane × (StdPath × StdPath) => F (z p.1) p.2) :=
    hF.comp (hz.prodMap measurable_id)
  have hi : Measurable (fun w => ∫⁻ p, F w p ∂ν) := hF.lintegral_prod_right'
  calc
    _ = ∫⁻ g, ∫⁻ p, F (z g) p ∂ν ∂stdGaussian Plane :=
      lintegral_prod (μ := stdGaussian Plane) (ν := ν) _ hm.aemeasurable
    _ = _ := (lintegral_map hi hz).symm

private theorem lintegral_bridge_product (s r t : ℝ) (x w y : Plane)
    (G₁ G₂ : Path → ℝ≥0∞) (hG₁ : Measurable G₁) (hG₂ : Measurable G₂) :
    (∫⁻ p, G₁ (bridgePath s r x w p.1) * G₂ (bridgePath r t w y p.2)
      ∂(KPZ.stdBridge.prod KPZ.stdBridge)) =
      (∫⁻ X, G₁ X ∂bridge s r x w) * ∫⁻ X, G₂ X ∂bridge r t w y := by
  let h : IsStdBridge KPZ.stdBridge := stdBridge
  let := h.isProbabilityMeasure
  have h₁ : Measurable (fun b => G₁ (bridgePath s r x w b)) :=
    hG₁.comp (KPZ.measurable_bridgePath_fixed s r x w)
  have h₂ : Measurable (fun b => G₂ (bridgePath r t w y b)) :=
    hG₂.comp (KPZ.measurable_bridgePath_fixed r t w y)
  rw [lintegral_prod_mul h₁.aemeasurable h₂.aemeasurable]
  rw [bridge, bridge, lintegral_map hG₁ (KPZ.measurable_bridgePath_fixed s r x w),
    lintegral_map hG₂ (KPZ.measurable_bridgePath_fixed r t w y)]

/-- At an intermediate time, the two clamped subbridges are independent given their joining
point, whose density is the ratio of heat kernels. -/
public theorem bridgeSplit : BridgeSplit.Stmt := by
  intro s r t hsr hrt x y G₁ G₂ hG₁ hG₂
  have hs : IsStdBridge KPZ.stdBridge := stdBridge
  let := hs.isProbabilityMeasure
  let q := cutFraction s r t
  let z := joiningPoint s r t x y
  let f (z : Plane) (p : StdPath × StdPath) :=
    G₁ (bridgePath s r x z p.1) * G₂ (bridgePath r t z y p.2)
  have hz : Measurable z := measurable_joiningPoint s r t x y
  have hf₁ : Measurable (fun p : Plane × (StdPath × StdPath) =>
      G₁ (bridgePath s r x p.1 p.2.1)) :=
    hG₁.comp ((measurable_bridge_constructor s r).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd.fst))
  have hf₂ : Measurable (fun p : Plane × (StdPath × StdPath) =>
      G₂ (bridgePath r t p.1 y p.2.2)) :=
    hG₂.comp ((measurable_bridge_constructor r t).comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd.snd))
  have hf : Measurable (Function.uncurry f) := hf₁.mul hf₂
  have hfi : Measurable (fun w => ∫⁻ p, f w p ∂(KPZ.stdBridge.prod KPZ.stdBridge)) :=
    hf.lintegral_prod_right'
  have hF : Measurable (fun X => G₁ (Path.clamp s r X) * G₂ (Path.clamp r t X)) :=
    (hG₁.comp (KPZ.measurable_clamp s r)).mul (hG₂.comp (KPZ.measurable_clamp r t))
  have hm := KPZ.measurable_bridgePath_fixed s t x y
  have hd : Measurable (fun w : Plane => ENNReal.ofReal
      (heatKernel (r - s) (w - x) * heatKernel (t - r) (y - w) / heatKernel (t - s) (y - x))) := by
    unfold heatKernel
    fun_prop
  have hFM : Measurable (fun b => G₁ (Path.clamp s r (bridgePath s t x y b)) *
      G₂ (Path.clamp r t (bridgePath s t x y b))) := hF.comp hm
  rw [show bridge s t x y = KPZ.stdBridge.map (bridgePath s t x y) from rfl,
    lintegral_map hF hm, ← splitGlue_law q (cut_pos hsr hrt) (cut_lt_one hsr hrt),
    lintegral_map hFM (measurable_splitGlue q)]
  calc
    _ = ∫⁻ p, f (z p.1) p.2 ∂splitInputs := by
      apply lintegral_congr_ae
      filter_upwards [ae_split_endpoints] with p hp
      dsimp only [f, z]
      rw [clamp_glued_left hsr hrt x y p hp.2, clamp_glued_right hsr hrt x y p hp.1]
    _ = ∫⁻ w, ∫⁻ p, f w p ∂(KPZ.stdBridge.prod KPZ.stdBridge) ∂((stdGaussian Plane).map z) :=
      integrate_splitInputs f hf z hz
    _ = _ := by
      rw [joiningPoint_law hsr hrt x y, lintegral_withDensity_eq_lintegral_mul _ hd hfi]
      apply lintegral_congr
      intro w
      dsimp only [Pi.mul_apply, f]
      rw [lintegral_bridge_product s r t x w y G₁ G₂ hG₁ hG₂]

end

end KPZ.Foundations
