module

public import SigmaModel.Proofs.Drift.MeanDirection.Hemisphere
public import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! # Approximate spherical caps for the mean-direction formula (L2503–L2507) -/

@[expose] public section

open MeasureTheory Set Metric Filter
open scoped BigOperators ENNReal Topology

namespace SigmaModel.DriftMeanCoordinates

noncomputable section

open Bg.Shortest (norm_spin)

private theorem antipode_of_not_lt {d : ℕ} (a : Sph (d + 1))
    (ha : ¬ -1 < inner ℝ (pole d : Amb (d + 1)) (a : Amb (d + 1))) :
    (a : Amb (d + 1)) = -(pole d : Amb (d + 1)) := by
  have h := le_of_not_gt ha
  have hsq := norm_add_sq_real (pole d : Amb (d + 1)) (a : Amb (d + 1))
  rw [norm_spin, norm_spin] at hsq
  have hzero : (pole d : Amb (d + 1)) + (a : Amb (d + 1)) = 0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg ((pole d : Amb (d + 1)) + (a : Amb (d + 1)))]
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hzero)

def shortestIso {d : ℕ} (a : Sph (d + 1))
    (h : -1 < inner ℝ (pole d : Amb (d + 1)) (a : Amb (d + 1))) :
    Amb (d + 1) ≃ₗᵢ[ℝ] Amb (d + 1) := by
  let L : Amb (d + 1) →ₗᵢ[ℝ] Amb (d + 1) :=
    ⟨(Bg.shortestRotation (pole d : Amb (d + 1)) (a : Amb (d + 1))).toLinearMap,
      (Bg.ShortestRotation.proof _ _ _ h).1⟩
  exact LinearIsometryEquiv.ofSurjective L
    (LinearMap.injective_iff_surjective.mp L.injective)

def rotation {d : ℕ} (a : Sph (d + 1)) : Amb (d + 1) ≃ₗᵢ[ℝ] Amb (d + 1) :=
  if h : -1 < inner ℝ (pole d : Amb (d + 1)) (a : Amb (d + 1)) then shortestIso a h
  else LinearIsometryEquiv.neg ℝ

theorem rotation_pole {d : ℕ} (a : Sph (d + 1)) :
    rotation a (pole d : Amb (d + 1)) = (a : Amb (d + 1)) := by
  unfold rotation
  split
  · rename_i h
    exact (Bg.ShortestRotation.proof _ _ _ h).2.1
  · rename_i h
    exact (antipode_of_not_lt a h).symm

theorem measurable_rotation {d : ℕ} :
    Measurable (fun p : Sph (d + 1) × Amb (d + 1) => rotation p.1 p.2) := by
  let a : Sph (d + 1) × Amb (d + 1) → Amb (d + 1) := fun p => p.1
  let e : Amb (d + 1) := pole d
  have ha : Measurable a := measurable_subtype_coe.comp measurable_fst
  have hea : Measurable (fun p => inner ℝ e (a p)) := ha.const_inner
  have h : MeasurableSet {p : Sph (d + 1) × Amb (d + 1) | -1 < inner ℝ e (a p)} :=
    measurableSet_lt measurable_const hea
  have heq : (fun p : Sph (d + 1) × Amb (d + 1) => rotation p.1 p.2) =
      {p | -1 < inner ℝ e (a p)}.piecewise
        (fun p => Bg.shortestRotation e (a p) p.2) (fun p => -p.2) := by
    funext p
    by_cases hp : -1 < inner ℝ e (a p)
    · simp only [Set.piecewise, mem_ofPred_eq, ite_eq_left hp]
      exact congrArg (fun R : Amb (d + 1) ≃ₗᵢ[ℝ] Amb (d + 1) => R p.2) (dite_eq_left hp)
    · simp only [Set.piecewise, mem_ofPred_eq, ite_eq_right hp]
      exact congrArg (fun R : Amb (d + 1) ≃ₗᵢ[ℝ] Amb (d + 1) => R p.2) (dite_eq_right hp)
  rw [heq]
  refine Measurable.piecewise h ?_ measurable_snd.neg
  simp_rw [Bg.Shortest.rotation_apply]
  have h1 := hea.const_add (1 : ℝ)
  have hb : Measurable (fun p : Sph (d + 1) × Amb (d + 1) => inner ℝ e p.2) :=
    measurable_snd.const_inner
  have h2 : Measurable (fun p : Sph (d + 1) × Amb (d + 1) => inner ℝ (e + a p) p.2) :=
    (measurable_const.add ha).inner measurable_snd
  exact (measurable_snd.sub ((h1.inv.mul h2).smul (measurable_const.add ha))).add
    ((hb.const_mul 2).smul ha)

def cap {n : ℕ} (ε : ℝ) (a m : Amb n) : ℝ :=
  max 0 (inner ℝ a m) ^ 2 *
    max 0 (inner ℝ a m - ε⁻¹ * ‖m - inner ℝ a m • a‖)

theorem cap_nonneg {n : ℕ} (ε : ℝ) (a m : Amb n) : 0 ≤ cap ε a m :=
  mul_nonneg (sq_nonneg _) (le_max_left _ _)

theorem continuous_cap {n : ℕ} (ε : ℝ) :
    Continuous (fun p : Amb n × Amb n => cap ε p.1 p.2) := by unfold cap; fun_prop

theorem cap_le_one {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (a : Sph n) (m : Amb n) (hm : ‖m‖ ≤ 1) :
    cap ε a m ≤ 1 := by
  have h : inner ℝ (a : Amb n) m ≤ 1 := by
    have hb := real_inner_le_norm (a : Amb n) m
    simpa [norm_spin] using hb.trans (by simpa [norm_spin] using hm)
  have h1 : max 0 (inner ℝ (a : Amb n) m) ≤ 1 := max_le zero_le_one h
  have h2 : max 0 (inner ℝ (a : Amb n) m - ε⁻¹ * ‖m - inner ℝ (a : Amb n) m •
      (a : Amb n)‖) ≤ 1 :=
    max_le zero_le_one ((sub_le_self _ (mul_nonneg (inv_nonneg.mpr hε) (norm_nonneg _))).trans h)
  have hsq : max 0 (inner ℝ (a : Amb n) m) ^ 2 ≤ 1 :=
    pow_le_one₀ (le_max_left _ _) h1
  exact (mul_le_mul_of_nonneg_right hsq (le_max_left _ _)).trans (by simpa using h2)

theorem cap_rotate {n : ℕ} (R : Amb n ≃ₗᵢ[ℝ] Amb n) (ε : ℝ) (a m : Amb n) :
    cap ε (R a) (R m) = cap ε a m := by
  unfold cap
  rw [R.inner_map_map, ← map_smul, ← map_sub, R.norm_map]

theorem cap_smul_mean {n : ℕ} (ε : ℝ) (a m : Amb n) {r : ℝ} (hr : 0 ≤ r) :
    cap ε a (r • m) = r ^ 3 * cap ε a m := by
  unfold cap
  rw [real_inner_smul_right, mul_smul, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hr, mul_left_comm ε⁻¹, ← mul_sub,
    show max 0 (r * inner ℝ a m) = r * max 0 (inner ℝ a m) by
      rw [mul_max_of_nonneg _ _ hr, mul_zero],
    show max 0 (r * _) = r * max 0 (inner ℝ a m - ε⁻¹ * ‖m - inner ℝ a m • a‖) by
      rw [mul_max_of_nonneg _ _ hr, mul_zero]]
  ring

private theorem norm_projection_chart {d : ℕ} (u : Amb d) (hu : ‖u‖ < 1) :
    ‖(pole d : Amb (d + 1)) - (height u) • driftChart u‖ = ‖u‖ := by
  have h := norm_sub_sq_real (pole d : Amb (d + 1)) ((height u) • driftChart u)
  rw [norm_spin, norm_smul, Real.norm_of_nonneg (height_nonneg u), chart_norm u hu.le, mul_one,
    real_inner_smul_right, inner_pole, chart_first] at h
  have he : Real.sqrt (1 - ‖u‖ ^ 2) = height u := rfl
  rw [he] at h
  have hh : height u ^ 2 = 1 - ‖u‖ ^ 2 := by
    unfold height
    rw [Real.sq_sqrt (by nlinarith [norm_nonneg u])]
  nlinarith [norm_nonneg ((pole d : Amb (d + 1)) - height u • driftChart u), norm_nonneg u]

theorem norm_projection_pole {d : ℕ} (v : Amb (d + 1)) :
    ‖v - v 0 • (pole d : Amb (d + 1))‖ = ‖tail v‖ := by
  have hv : v - v 0 • (pole d : Amb (d + 1)) = cons 0 (tail v) := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [pole]
    · simp [pole, Fin.succ_ne_zero]
  rw [hv]
  have h := norm_cons_sq 0 (tail v)
  nlinarith [norm_nonneg (cons 0 (tail v)), norm_nonneg (tail v)]

private def capAtPole {d : ℕ} (ε : ℝ) (v : Amb (d + 1)) : ℝ :=
  max 0 (v 0 - ε⁻¹ * ‖(pole d : Amb (d + 1)) - v 0 • v‖)

private theorem continuous_capAtPole {d : ℕ} (ε : ℝ) : Continuous (capAtPole (d := d) ε) := by
  have h := continuous_coord (d := d + 1) 0
  exact continuous_const.max (h.sub
    ((continuous_const.sub (h.smul continuous_id)).norm.const_mul _))

private theorem cap_pole_factor {d : ℕ} (ε : ℝ) (v : Amb (d + 1)) :
    cap ε v (pole d : Amb (d + 1)) = capAtPole ε v * spinHeight v := by
  rw [cap, capAtPole, spinHeight_eq, real_inner_comm (pole d : Amb (d + 1)) v, inner_pole, mul_comm]

private theorem height_capAtPole_chart {d : ℕ} (ε : ℝ) (u : Amb d) :
    capAtPole ε (driftChart u) * height u =
      height u * max 0 (height u - ε⁻¹ * ‖u‖) := by
  by_cases hu : ‖u‖ < 1
  · have he : driftChart u 0 = height u := chart_first u
    rw [capAtPole, he, norm_projection_chart u hu, mul_comm]
  · rw [height_eq_zero u (le_of_not_gt hu), mul_zero, zero_mul]

private theorem cap_chart_unscaled {d : ℕ} (ε : ℝ) (F : Amb (d + 1) → ℝ) (hF : Measurable F) :
    (∫ a : Sph (d + 1), F a * cap ε (a : Amb (d + 1)) (pole d : Amb (d + 1))
      ∂sphUnif (d + 1)) =
    (sphereFactor d).toReal * ∫ u : Amb d,
      F (driftChart u) * height u * max 0 (height u - ε⁻¹ * ‖u‖) := by
  simp_rw [cap_pole_factor, ← mul_assoc]
  have hm : Measurable (fun v => F v * capAtPole ε v) :=
    hF.mul (continuous_capAtPole ε).measurable
  rw [integral_weighted_sphere _ hm]
  simp only [mul_assoc (F _), height_capAtPole_chart]

theorem cap_chart_integral {d : ℕ} {ε : ℝ} (hε : 0 < ε) (F : Amb (d + 1) → ℝ)
    (hF : Measurable F) :
    (ε ^ d)⁻¹ * (∫ a : Sph (d + 1),
      F a * cap ε (a : Amb (d + 1)) (pole d : Amb (d + 1)) ∂sphUnif (d + 1)) =
      (sphereFactor d).toReal *
        ∫ u : Amb d, F (driftChart (ε • u)) * height (ε • u) *
          max 0 (height (ε • u) - ‖u‖) := by
  rw [cap_chart_unscaled ε F hF]
  let G : Amb d → ℝ := fun u =>
    F (driftChart u) * height u * max 0 (height u - ε⁻¹ * ‖u‖)
  have hscale := (volume : Measure (Amb d)).integral_comp_smul_of_nonneg G ε (hR := hε.le)
  rw [finrank_euclideanSpace_fin] at hscale
  have hs : (fun u : Amb d => G (ε • u)) =
      fun u => F (driftChart (ε • u)) * height (ε • u) * max 0 (height (ε • u) - ‖u‖) := by
    funext u
    simp only [G, norm_smul, Real.norm_of_nonneg hε.le, ← mul_assoc,
      inv_mul_cancel₀ hε.ne', one_mul]
  change (ε ^ d)⁻¹ * ((sphereFactor d).toReal * ∫ u, G u) = _
  rw [← hs, hscale, smul_eq_mul, mul_left_comm]

def capBump {d : ℕ} (r : ℝ) (v : Amb d) : ℝ := max 0 (r - ‖v‖)

theorem continuous_capBump {d : ℕ} : Continuous (fun p : ℝ × Amb d => capBump p.1 p.2) := by
  unfold capBump
  fun_prop

theorem capBump_nonneg {d : ℕ} (r : ℝ) (v : Amb d) : 0 ≤ capBump r v := le_max_left _ _

theorem capBump_le {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (v : Amb d) : capBump r v ≤ r :=
  max_le hr (sub_le_self _ (norm_nonneg _))

theorem capBump_zero {d : ℕ} (r : ℝ) (v : Amb d) (h : r ≤ ‖v‖) : capBump r v = 0 :=
  max_eq_left (sub_nonpos.mpr h)

def peakConstant (d : ℕ) : ℝ := ∫ u : Amb d, capBump 1 u

theorem integrable_capBump (d : ℕ) (r : ℝ) : Integrable (capBump (d := d) r) := by
  have hc : Continuous (capBump r : Amb d → ℝ) :=
    continuous_capBump.comp (continuous_const.prodMk continuous_id)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Amb d) (max r 0))
  intro x hx
  apply capBump_zero
  have hx' : max r 0 < ‖x‖ :=
    lt_of_not_ge (by simpa only [mem_closedBall, dist_zero_right] using hx)
  exact (le_max_left _ _).trans hx'.le

theorem peakConstant_pos (d : ℕ) : 0 < peakConstant d := by
  apply integral_pos_of_integrable_nonneg_nonzero
    (continuous_capBump.comp (continuous_const.prodMk continuous_id))
    (integrable_capBump d 1) (capBump_nonneg 1)
  exact (show capBump (d := d) 1 0 ≠ 0 by simp [capBump])

theorem integral_capBump {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    (∫ u : Amb d, capBump r u) = r ^ (d + 1) * peakConstant d := by
  rcases hr.eq_or_lt with h | h
  · subst r
    simp [capBump]
  have hscale := (volume : Measure (Amb d)).integral_comp_smul_of_nonneg (capBump r) r (hR := h.le)
  rw [finrank_euclideanSpace_fin] at hscale
  have he (u : Amb d) : capBump r (r • u) = r * capBump 1 u := by
    unfold capBump
    rw [norm_smul, Real.norm_of_nonneg h.le, mul_max_of_nonneg _ _ h.le, mul_zero]
    congr 1
    ring
  simp_rw [he, integral_const_mul, smul_eq_mul] at hscale
  change r * peakConstant d = _ at hscale
  calc
    _ = r ^ d * ((r ^ d)⁻¹ * ∫ u : Amb d, capBump r u) := by
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h.ne'), one_mul]
    _ = _ := by rw [← hscale, pow_succ, mul_assoc]

def capChartBound (d : ℕ) (B : ℝ) : Amb d → ℝ :=
  (closedBall 0 1).indicator (fun _ => B)

private theorem integrable_capChartBound (d : ℕ) (B : ℝ) : Integrable (capChartBound d B) :=
  IntegrableOn.integrable_indicator (integrableOn_const (hs := measure_closedBall_lt_top.ne))
    measurableSet_closedBall

private theorem capChartBound_spec {d : ℕ} (F : Amb (d + 1) → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hF : ∀ v, ‖v‖ = 1 → ‖F v‖ ≤ B) (ε : ℝ) (u : Amb d) :
    ‖F (driftChart (ε • u)) * height (ε • u) * capBump (height (ε • u)) u‖ ≤
      capChartBound d B u := by
  by_cases hu : u ∈ closedBall (0 : Amb d) 1
  · rw [capChartBound, indicator_of_mem hu]
    by_cases hv : ‖ε • u‖ < 1
    · have hF' := hF _ (chart_norm _ hv.le)
      simp only [norm_mul, Real.norm_of_nonneg (height_nonneg _),
        Real.norm_of_nonneg (capBump_nonneg _ _)]
      calc
        _ ≤ B * 1 * 1 :=
          mul_le_mul (mul_le_mul hF' (height_le_one _) (height_nonneg _) hB)
            ((capBump_le (height_nonneg _) _).trans (height_le_one _)) (capBump_nonneg _ _)
            (by positivity)
        _ = B := by ring
    · simp [height_eq_zero _ (le_of_not_gt hv), hB]
  · rw [capChartBound, indicator_of_notMem hu, capBump_zero, mul_zero, norm_zero]
    exact (height_le_one _).trans (le_of_lt (by simpa [mem_closedBall, dist_zero_right] using hu))

private def capIntegrand {d : ℕ} (F : Amb (d + 1) → ℝ) (ε : ℝ) (u : Amb d) : ℝ :=
  F (driftChart (ε • u)) * height (ε • u) * capBump (height (ε • u)) u

private theorem continuous_capIntegrand {d : ℕ} (F : Amb (d + 1) → ℝ) (hF : Continuous F) :
    Continuous (fun p : ℝ × Amb d => capIntegrand F p.1 p.2) := by
  let u : ℝ × Amb d → Amb d := fun p => p.1 • p.2
  have hu : Continuous u := continuous_fst.smul continuous_snd
  have hh : Continuous (height ∘ u) := continuous_height.comp hu
  exact ((hF.comp (continuous_chart.comp hu)).mul hh).mul
    (continuous_capBump.comp (hh.prodMk continuous_snd))

theorem chart_zero (d : ℕ) : driftChart (0 : Amb d) = (pole d : Amb (d + 1)) := by
  ext i
  exact Fin.cases (by simp [pole]) (fun j => by simp [driftChart, pole, Fin.succ_ne_zero]) i

private theorem capIntegrand_zero {d : ℕ} (F : Amb (d + 1) → ℝ) (u : Amb d) :
    capIntegrand F 0 u = F (pole d : Amb (d + 1)) * capBump 1 u := by
  simp [capIntegrand, chart_zero, height]

private theorem capIntegrand_limit {d : ℕ} (F : Amb (d + 1) → ℝ) (hF : Continuous F)
    {B : ℝ} (hB : 0 ≤ B) (hFb : ∀ v, ‖v‖ = 1 → ‖F v‖ ≤ B) :
    Tendsto (fun ε : ℝ => ∫ u, capIntegrand F ε u) (𝓝[>] 0)
      (𝓝 (F (pole d : Amb (d + 1)) * peakConstant d)) := by
  have hc := continuous_capIntegrand F hF
  have h : Tendsto (fun ε : ℝ => ∫ u, capIntegrand F ε u) (𝓝[>] 0)
      (𝓝 (∫ u, capIntegrand F 0 u)) := by
    apply tendsto_integral_filter_of_dominated_convergence (capChartBound d B)
    · exact Eventually.of_forall fun ε =>
        (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact Eventually.of_forall fun ε => Eventually.of_forall (capChartBound_spec F hB hFb ε)
    · exact integrable_capChartBound d B
    · exact Eventually.of_forall fun u =>
        (hc.comp (continuous_id.prodMk continuous_const)).continuousWithinAt
  simp only [capIntegrand_zero, integral_const_mul] at h
  exact h

theorem tendsto_cap_pole {d : ℕ} (F : Amb (d + 1) → ℝ) (hF : Continuous F)
    {B : ℝ} (hB : 0 ≤ B) (hFb : ∀ v, ‖v‖ = 1 → ‖F v‖ ≤ B) :
    Tendsto (fun ε : ℝ => (ε ^ d)⁻¹ *
      ∫ a : Sph (d + 1),
        F a * cap ε (a : Amb (d + 1)) (pole d : Amb (d + 1)) ∂sphUnif (d + 1)) (𝓝[>] 0)
      (𝓝 ((sphereFactor d).toReal * (F (pole d) * peakConstant d))) := by
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have ht := (tendsto_const_nhds (x := (sphereFactor d).toReal)).mul
    (capIntegrand_limit F hF hB hFb)
  exact ht.congr' (hp.mono fun ε hε => (cap_chart_integral hε F hF.measurable).symm)

theorem bound_cap_pole {d : ℕ} (F : Amb (d + 1) → ℝ) (hF : Measurable F)
    {B : ℝ} (hB : 0 ≤ B) (hFb : ∀ v, ‖v‖ = 1 → ‖F v‖ ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ‖(ε ^ d)⁻¹ * (∫ a : Sph (d + 1),
      F a * cap ε (a : Amb (d + 1)) (pole d : Amb (d + 1)) ∂sphUnif (d + 1))‖ ≤
      (sphereFactor d).toReal * ∫ u, capChartBound d B u := by
  rw [cap_chart_integral hε F hF, norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left
    (norm_integral_le_of_norm_le (integrable_capChartBound d B)
      (Eventually.of_forall (capChartBound_spec F hB hFb ε))) ENNReal.toReal_nonneg

end

end SigmaModel.DriftMeanCoordinates





