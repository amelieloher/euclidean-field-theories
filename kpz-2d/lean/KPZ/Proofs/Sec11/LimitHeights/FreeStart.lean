module

public import KPZ.Defs.Growth
public import KPZ.Defs.Heights
public import KPZ.Statements.PathMass
public import KPZ.Defs.ValueAlong
import KPZ.Proofs.Foundations.Split
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-! Splitting off the first free interval of the deletion kernel
(Step 1 of the proof of Theorem 11.1). -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

/-- If all active times are after the cut, the left factor in the kernel split is free. -/
public theorem fixedTimes_transitionKernel_freeStart
    (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type*} [MeasurableSpace Ω] {ξ : NoiseSpace l → Ω → ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) {s r t : ℝ} (hsr : s < r) (hrt : r < t)
    {I : Set ℝ} (hI : MeasurableSet I) (hsub : I ⊆ Icc r t)
    (x y : Plane) (ω : Ω) :
    transitionKernel η d v ξ I s t x y ω =
      ∫⁻ z, ENNReal.ofReal (heatKernel (r - s) (z - x)) *
        transitionKernel η d v ξ I r t z y ω := by
  let W (X : Path) := ENNReal.ofReal (weight η d v ξ I X ω)
  have hW : Measurable W :=
    (Foundations.Measurability.measurable_weight_path η hd hv hl hξ hI
      ((Metric.isBounded_Icc r t).subset hsub) ω).ennreal_ofReal
  have hc (X : Path) : W (Path.clamp r t X) = W X :=
    congrArg ENNReal.ofReal (Foundations.Additivity.weight_clamp η
      (d := d) (v := v) (ξ := ξ) hsub X ω)
  have hs := Foundations.bridgeSplit s r t hsr hrt x y
    (fun _ : Path => (1 : ℝ≥0∞)) W measurable_const hW
  simp only [one_mul, lintegral_one, hc] at hs
  unfold transitionKernel
  rw [inter_eq_left.mpr hsub, inter_eq_left.mpr (hsub.trans (Icc_subset_Icc_left hsr.le))]
  change ENNReal.ofReal (heatKernel (t - s) (y - x)) * (∫⁻ X, W X ∂bridge s t x y) = _
  rw [hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  have hp := KPZ.Foundations.HeightHeat.kernel_pos (sub_pos.mpr (hsr.trans hrt)) (y - x)
  have hr := KPZ.Foundations.HeightHeat.kernel_pos (sub_pos.mpr hsr) (z - x)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hp.le, mul_comm (heatKernel (t - s) (y - x)),
    div_mul_cancel₀ _ hp.ne', ENNReal.ofReal_mul hr.le, mul_assoc]
  let := Foundations.Measurability.isProbabilityMeasure_bridge s r x z
  rw [measure_univ, one_mul]

/-- Integrating the initial free kernel against the starting density smooths the
starting height before the retained transition. -/
public theorem fixedTimes_transitionKernel_smoothStart
    (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type*} [MeasurableSpace Ω] {ξ : NoiseSpace l → Ω → ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) {s r t : ℝ} (hsr : s < r) (hrt : r < t)
    {I : Set ℝ} (hI : MeasurableSet I) (hsub : I ⊆ Icc r t)
    (h : Height) {C : ℝ} (hh : ∀ x, h x ≤ C) (y : Plane) (ω : Ω) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (h x)) * transitionKernel η d v ξ I s t x y ω) =
      ∫⁻ z, ENNReal.ofReal (Real.exp (smoothedHeight (r - s) h z)) *
        transitionKernel η d v ξ I r t z y ω := by
  let K (z : Plane) := transitionKernel η d v ξ I r t z y ω
  let p (x z : Plane) := ENNReal.ofReal (heatKernel (r - s) (z - x))
  let ρ (x : Plane) := ENNReal.ofReal (Real.exp (h x))
  have hK : Measurable K := by
    have hW := (Foundations.Measurability.measurable_weight_path η hd hv hl hξ hI
      ((Metric.isBounded_Icc r t).subset hsub) ω).ennreal_ofReal
    have hb := Foundations.Measurability.measurable_lintegral_bridge r t
      (Ω := Ω) (f := fun q => ENNReal.ofReal (weight η d v ξ I q.2 ω))
      (hW.comp measurable_snd)
    unfold K transitionKernel
    rw [inter_eq_left.mpr hsub]
    exact (ENNReal.measurable_ofReal.comp (by unfold heatKernel; fun_prop)).mul
      (hb.comp ((measurable_id.prodMk measurable_const).prodMk (measurable_const (a := ω))))
  have hp : Measurable (Function.uncurry p) :=
    ENNReal.measurable_ofReal.comp (by unfold heatKernel; fun_prop)
  have hρ : Measurable ρ := h.continuous.measurable.exp.ennreal_ofReal
  have hF : Measurable (fun q : Plane × Plane => ρ q.1 * p q.1 q.2 * K q.2) :=
    ((hρ.comp measurable_fst).mul hp).mul (hK.comp measurable_snd)
  calc
    _ = ∫⁻ x, ∫⁻ z, ρ x * p x z * K z := by
      apply lintegral_congr
      intro x
      rw [fixedTimes_transitionKernel_freeStart η hd hv hl hξ hsr hrt hI hsub,
        ← lintegral_const_mul' _ _ (show ρ x ≠ ⊤ from ENNReal.ofReal_ne_top)]
      exact lintegral_congr fun z => (mul_assoc (ρ x) (p x z) (K z)).symm
    _ = ∫⁻ z, ∫⁻ x, ρ x * p x z * K z := lintegral_lintegral_swap hF.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro z
      have hpz : Measurable (fun x : Plane => p x z) := by
        change Measurable (fun x : Plane => ENNReal.ofReal (heatKernel (r - s) (z - x)))
        unfold heatKernel
        fun_prop
      have hm : Measurable (fun x => ρ x * p x z) := hρ.mul hpz
      rw [lintegral_mul_const'' (K z) hm.aemeasurable]
      apply congrArg (· * K z)
      have ha := Foundations.HeightHeat.average_integrable (sub_pos.mpr hsr)
        h.continuous.measurable hh z
      have hb := Foundations.HeightHeat.average_pos (sub_pos.mpr hsr)
        h.continuous.measurable hh z
      rw [smoothedHeight, Real.exp_log hb, ofReal_integral_eq_lintegral_ofReal ha
        (ae_of_all _ fun x => mul_nonneg (Foundations.HeightHeat.kernel_pos (sub_pos.mpr hsr) _).le
          (Real.exp_pos (h x)).le)]
      exact lintegral_congr fun x => by
        change ENNReal.ofReal (Real.exp (h x)) * ENNReal.ofReal (heatKernel (r - s) (z - x)) = _
        rw [mul_comm, ← ENNReal.ofReal_mul
          (Foundations.HeightHeat.kernel_pos (sub_pos.mpr hsr) _).le]

/-- The deletion mass times its endpoint normalizing factor is the retained kernel
integrated against the smoothed starting density. -/
public theorem fixedTimes_pathMass_smoothStart
    (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type*} [MeasurableSpace Ω] {ξ : NoiseSpace l → Ω → ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) {s r t : ℝ} (hsr : s < r) (hrt : r < t)
    {I : Set ℝ} (hI : MeasurableSet I) (hsub : I ⊆ Icc r t)
    (h : Height) {C : ℝ} (hh : ∀ x, h x ≤ C) (y : Plane) (ω : Ω)
    (ν : Kernel Ω (Plane × Plane))
    (hν : ν ω = (maximiser (t - s) h y).prod (Measure.dirac y)) :
    ENNReal.ofReal (Real.exp (smoothedHeight (t - s) h y)) *
      pathMass η d v ξ I s t ν 1 ω =
      ∫⁻ z, ENNReal.ofReal (Real.exp (smoothedHeight (r - s) h z)) *
        transitionKernel η d v ξ I r t z y ω := by
  let W (X : Path) := ENNReal.ofReal (weight η d v ξ I X ω)
  let A (q : Plane × Plane) := ∫⁻ X, W X ∂bridge s t q.1 q.2
  have hW : Measurable W :=
    (Foundations.Measurability.measurable_weight_path η hd hv hl hξ hI
      ((Metric.isBounded_Icc r t).subset hsub) ω).ennreal_ofReal
  have hA : Measurable A :=
    (Foundations.Measurability.measurable_lintegral_bridge s t
      (Ω := Ω) (f := fun q => W q.2) (hW.comp measurable_snd)).comp
      (measurable_id.prodMk (measurable_const (a := ω)))
  let ρ (x : Plane) := ENNReal.ofReal
    (heatKernel (t - s) (y - x) * Real.exp (h x - smoothedHeight (t - s) h y))
  have hρ : Measurable ρ := by
    unfold ρ heatKernel
    fun_prop
  have hI' : I ∩ Icc s t = I := inter_eq_left.mpr
    (hsub.trans (Icc_subset_Icc_left hsr.le))
  have hm : pathMass η d v ξ I s t ν 1 ω = ∫⁻ x, ρ x * A (x, y) := by
    unfold pathMass
    simp only [Pi.one_apply, one_mul, hI', hν]
    change (∫⁻ q, A q ∂(maximiser (t - s) h y).prod (Measure.dirac y)) = _
    let := Foundations.HeightHeat.maximiser_probability (sub_pos.mpr (hsr.trans hrt))
      h.continuous.measurable hh y
    rw [lintegral_prod _ hA.aemeasurable]
    have hdirac (x : Plane) : (∫⁻ q, A (x, q) ∂Measure.dirac y) = A (x, y) :=
      lintegral_dirac' y (hA.comp (measurable_const.prodMk measurable_id))
    simp_rw [hdirac]
    have hy : Measurable (fun x : Plane => A (x, y)) :=
      hA.comp (measurable_id.prodMk (measurable_const (a := y)))
    exact lintegral_withDensity_eq_lintegral_mul volume hρ hy
  have hnormal (x : Plane) : ENNReal.ofReal (Real.exp (smoothedHeight (t - s) h y)) *
      ρ x = ENNReal.ofReal (Real.exp (h x)) * ENNReal.ofReal (heatKernel (t - s) (y - x)) := by
    have hp := KPZ.Foundations.HeightHeat.kernel_pos (sub_pos.mpr (hsr.trans hrt)) (y - x)
    unfold ρ
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      mul_left_comm, ← Real.exp_add, add_sub_cancel, mul_comm]
  calc
    _ = ∫⁻ x, ENNReal.ofReal (Real.exp (h x)) * transitionKernel η d v ξ I s t x y ω := by
      rw [hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro x
      rw [← mul_assoc, hnormal, mul_assoc]
      simp only [transitionKernel, hI', A, W]
    _ = _ := fixedTimes_transitionKernel_smoothStart η hd hv hl hξ hsr hrt hI hsub h hh y ω

end KPZ
