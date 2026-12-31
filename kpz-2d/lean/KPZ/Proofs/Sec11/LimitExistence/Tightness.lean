module

import KPZ.Proofs.Sec11.LimitMaximum.Anchor
public import KPZ.Statements.Sec11.LimitSteps
public import KPZ.Statements.Sec11.Kernels
import KPZ.Proofs.Sec11.LimitExistence.Moments
import KPZ.Proofs.Foundations.LimitExtraction.TightOfModulus
import KPZ.Proofs.Sec11.LimitIndependence.KernelSlice
import KPZ.Proofs.Sec11.LimitIndependence.HeightMeasurability
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import KPZ.Proofs.Sec11.Units.Rescale

/-! Spatial tightness at each fixed time in Step 2 of the proof of Theorem 11.1. The height
at the origin is bounded by telescoping along a finite partition from time zero. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KPZ.LimitExistenceProof

variable {η : Mollifier} {Cw δ cs G : ℝ} {S : ℕ → StationaryScale η Cw}

public theorem eventually_kernel_guard (hS : IsJointScaling η (fun n => (S n).toKernelScale))
    (st : OrderedTimes) :
    ∀ᶠ n in atTop, 2 ≤ (S n).T * (st.1.2 - st.1.1) := by
  have hd : 0 < st.1.2 - st.1.1 := sub_pos.2 st.2
  filter_upwards [hS.1.eventually_ge_atTop (2 / (st.1.2 - st.1.1))] with n hn
  exact (div_le_iff₀ hd).1 hn

private theorem near_zero_power {C b R : ℝ} (hb : 0 < b) (hR : 0 < R) :
    ∀ᶠ r in 𝓝 (0 : ℝ), C * r ^ b < R := by
  have ht := ((Real.continuous_rpow_const hb.le).continuousAt (x := (0 : ℝ))).const_mul C
  have hlim : Tendsto (fun x : ℝ => C * x ^ b) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hb.ne', mul_zero] using ht.tendsto
  exact hlim.eventually (gt_mem_nhds hR)

private theorem small_scale {C b L u : ℝ} (hb : 0 < b) (hL : 0 < L)
    (hu : 0 < u) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ L ∧ ENNReal.ofReal (C * r ^ b) < ENNReal.ofReal u * ε := by
  let e := min ε 1
  have he : 0 < e := lt_min hε zero_lt_one
  have htop : e ≠ ∞ := ((min_le_right ε 1).trans_lt ENNReal.one_lt_top).ne
  have hR : 0 < u * e.toReal := mul_pos hu (ENNReal.toReal_pos he.ne' htop)
  have h := (near_zero_power (C := C) hb hR).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hL' := (Iio_mem_nhds hL : Iio L ∈ 𝓝 (0 : ℝ))
  have hL'' : ∀ᶠ r in 𝓝[Ioi (0 : ℝ)] 0, r < L := nhdsWithin_le_nhds hL'
  have hp : ∀ᶠ r in 𝓝[Ioi (0 : ℝ)] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hrL, hr₀⟩ := (h.and (hL''.and hp)).exists
  refine ⟨r, hr₀, hrL.le, ?_⟩
  refine ((ENNReal.ofReal_lt_ofReal_iff hR).2 hr).trans_le ?_
  rw [ENNReal.ofReal_mul hu.le, ENNReal.ofReal_toReal htop]
  exact mul_le_mul_right (min_le_left ε 1) _

private theorem large_threshold {B : ℝ} {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ENNReal.ofReal B < ENNReal.ofReal R * ε := by
  let e := min ε 1
  have he : 0 < e := lt_min hε zero_lt_one
  have htop : e ≠ ∞ := ((min_le_right ε 1).trans_lt ENNReal.one_lt_top).ne
  have hpos : 0 < e.toReal := ENNReal.toReal_pos he.ne' htop
  let R := (max B 0 + 1) / e.toReal
  have hR : 0 < R := div_pos (by positivity) hpos
  have h := (ENNReal.ofReal_lt_ofReal_iff (mul_pos hR hpos)).2
    (show B < R * e.toReal from by dsimp [R]; rw [div_mul_cancel₀ _ hpos.ne']; linarith [le_max_left B 0])
  rw [ENNReal.ofReal_mul hR.le, ENNReal.ofReal_toReal htop] at h
  exact ⟨R, hR, h.trans_le (mul_le_mul_right (min_le_left ε 1) _)⟩

private def badSpatial {E : Type} [NormedAddCommGroup E] (M : ℕ) (u r : ℝ) :
    Set C(E, ℝ) :=
  {f | ∃ x ∈ Metric.closedBall (0 : E) (M + 1 : ℝ),
      ∃ y ∈ Metric.closedBall (0 : E) (M + 1 : ℝ), dist x y ≤ r ∧ u < |f x - f y|}

private theorem badSpatial_measurable {E : Type} [NormedAddCommGroup E] (M : ℕ) (u r : ℝ) :
    MeasurableSet (badSpatial (E := E) M u r) := by
  apply IsOpen.measurableSet
  rw [isOpen_iff_mem_nhds]
  rintro f ⟨x, hx, y, hy, hxy, hf⟩
  have hc : Continuous (fun g : C(E, ℝ) => |g x - g y|) :=
    ((continuous_eval_const x).sub (continuous_eval_const y)).abs
  have ho : IsOpen {g : C(E, ℝ) | u < |g x - g y|} :=
    isOpen_lt (continuous_const (y := u)) hc
  exact Filter.mem_of_superset (ho.mem_nhds hf) (fun g hg => ⟨x, hx, y, hy, hxy, hg⟩)

private theorem ball_norm_lt {E : Type} [NormedAddCommGroup E] {M : ℕ} {x : E}
    (hx : x ∈ Metric.closedBall (0 : E) (M + 1 : ℝ)) : ‖x‖ < (M : ℝ) + 2 := by
  have h : ‖x‖ ≤ (M : ℝ) + 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  linarith

private theorem height_origin_lintegral (h2 : Foundations.scaled_height_estimates.Stmt)
    (hCw : 1 ≤ Cw) (hG : HasUniformGrowthBounds η Cw δ cs G)
    (hS : IsJointScaling η (fun n => (S n).toKernelScale)) (s : ℝ) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ᶠ n in atTop,
      (∫⁻ ω, ENNReal.ofReal |(S n).heightSlice s ω 0| ∂(S n).P) ≤ B := by
  obtain ⟨C, hC, h⟩ := h2 η Cw δ cs G hCw hG 1 le_rfl
  have htime := (h S hS).2.2.2.1
  have hstep (s t : ℝ) (hst : |s - t| ≤ 1) :
      ∀ᶠ n in atTop, (∫⁻ ω, ENNReal.ofReal |(S n).heightSlice s ω 0 -
        (S n).heightSlice t ω 0| ∂(S n).P) ≤ ENNReal.ofReal (C + 1) := by
    have hordered (a b : ℝ) (hab : a < b) (hba : b ≤ a + 1) :
        ∀ᶠ n in atTop, (∫⁻ ω, ENNReal.ofReal |(S n).heightSlice b ω 0 -
          (S n).heightSlice a ω 0| ∂(S n).P) ≤ ENNReal.ofReal (C + 1) := by
      obtain ⟨_, hl⟩ := htime 1 a b le_rfl hab hba
      have hh := eventually_lintegral_le (P := fun n => (S n).P) (by simpa only
        [ENNReal.ofReal_one] using hl) (by positivity : 0 ≤ C * 1 * (b-a) ^ (δ/2))
        (show C * 1 * (b-a) ^ (δ/2) < C+1 from by
          have hr := Real.rpow_le_one (sub_nonneg.2 hab.le) (by linarith : b-a ≤ 1)
            (div_nonneg hG.1.le (by norm_num) : 0 ≤ δ/2)
          calc
            _ ≤ C := by simpa only [mul_one] using mul_le_of_le_one_right hC.le hr
            _ < _ := by linarith)
      filter_upwards [hh] with n hn
      refine (lintegral_mono fun ω => ?_).trans hn
      exact le_iSup_of_le (0 : Plane) (le_iSup_of_le (by simp : ‖(0 : Plane)‖ < 1) le_rfl)
    rcases lt_trichotomy t s with hlt | heq | hgt
    · exact hordered t s hlt (by linarith [(abs_le.1 hst).2])
    · subst t
      simp
    · simpa only [abs_sub_comm] using hordered s t hgt (by linarith [(abs_le.1 hst).1])
  have hind (k : ℕ) (t : ℝ) (ht : |t| ≤ k) :
      ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ᶠ n in atTop,
        (∫⁻ ω, ENNReal.ofReal |(S n).heightSlice t ω 0| ∂(S n).P) ≤ B := by
    induction k generalizing t with
    | zero =>
      have : t = 0 := abs_eq_zero.1 (le_antisymm (by simpa only [Nat.cast_zero] using ht) (abs_nonneg _))
      subst t
      refine ⟨0, ENNReal.zero_lt_top, Eventually.of_forall fun n => ?_⟩
      have ha := KPZ.heightSlice_at_origin (S n)
      rw [← lintegral_zero (μ := (S n).P)]
      apply le_of_eq (lintegral_congr_ae ?_)
      filter_upwards [ha] with ω hω
      simp [hω]
    | succ k ih =>
      let a := max (-(k : ℝ)) (min t k)
      have ha : |a| ≤ k := abs_le.2 ⟨le_max_left _ _,
        max_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (min_le_right _ _)⟩
      have hta : |t - a| ≤ 1 := by
        have h := abs_le.1 ht
        push_cast at h
        apply abs_le.2
        constructor
        · have : a ≤ t + 1 := max_le (by linarith [h.1]) ((min_le_left _ _).trans (by linarith))
          linarith
        · have : t - 1 ≤ a := (le_min (by linarith) (by linarith [h.2])).trans (le_max_right _ _)
          linarith
      obtain ⟨B, hB, hbound⟩ := ih a ha
      refine ⟨ENNReal.ofReal (C+1) + B, ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hB⟩, ?_⟩
      filter_upwards [hstep t a hta, hbound] with n hn hb
      let f := fun ω => (S n).heightSlice t ω 0
      let g := fun ω => (S n).heightSlice a ω 0
      have hm : Measurable g := (ContinuousMap.measurable_eval _).comp
        (fixedTimes_measurable_heightSlice (S n) a)
      calc
        _ ≤ ∫⁻ ω, ENNReal.ofReal |f ω - g ω| + ENNReal.ofReal |g ω| ∂(S n).P := by
          apply lintegral_mono
          intro ω
          change ENNReal.ofReal |f ω| ≤ ENNReal.ofReal |f ω - g ω| + ENNReal.ofReal |g ω|
          rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (by simpa only [sub_zero] using
            (abs_sub_le (f ω) (g ω) 0))
        _ ≤ _ := by
          have hg : Measurable (fun ω => ENNReal.ofReal |g ω|) :=
            ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hm)
          rw [lintegral_add_right _ hg]
          exact add_le_add hn hb
  obtain ⟨k, hk⟩ := exists_nat_ge |s|
  exact hind k s hk

public theorem kernel_tight (h1 : scaled_kernel_estimates.Stmt) (hCw : 1 ≤ Cw)
    (hG : HasUniformGrowthBounds η Cw δ cs G)
    (hS : IsJointScaling η (fun n => (S n).toKernelScale)) (st : OrderedTimes) :
    IsTightMeasureSet (range fun n => (S n).P.map ((S n).continuousSlice η st)) := by
  let t := st.1.2 - st.1.1
  have ht : 0 < t := sub_pos.2 st.2
  let e := min 1 (min t (1 / t))
  have he : 0 < e := lt_min zero_lt_one (lt_min ht (one_div_pos.2 ht))
  have he1 : e ≤ 1 := min_le_left _ _
  have het : e ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  have hte : t ≤ 1 / e := by
    have h : e ≤ 1 / t := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ he, mul_comm]
    exact (le_div_iff₀ ht).1 h
  obtain ⟨C, hC, h⟩ := h1 η Cw δ cs G hCw hG 1 e le_rfl he he1
  obtain ⟨hgain, _, hmod⟩ := h (fun n => (S n).toKernelScale) hS
  have hm n := fixedTimes_measurable_continuousSlice (η := η) (S n).toKernelScale st
  let μ : ℕ → ProbabilityMeasure KernelSlice := fun n =>
    ⟨(S n).P.map ((S n).continuousSlice η st), ⟨by rw [Measure.map_apply (hm n) MeasurableSet.univ]; simp⟩⟩
  change IsTightMeasureSet (range fun n => (μ n : Measure KernelSlice))
  apply Foundations.tightOfModulus (Plane × Plane) μ
  · intro ε hε
    obtain ⟨R, hR, hRε⟩ := large_threshold (B := C * t ^ (3*δ/4)) hε
    obtain ⟨hp, hl⟩ := hgain st.1.1 t ht hte
    refine ⟨R, ?_⟩
    have ho : MeasurableSet {f : KernelSlice | R < |f 0|} :=
      (isOpen_lt continuous_const (continuous_eval_const 0).abs).measurableSet
    simp only [μ, ProbabilityMeasure.coe_mk, Measure.map_apply (hm _) ho]
    refine eventually_tail_le hR hRε (by simpa only [ENNReal.ofReal_one] using hp)
      (by simpa only [ENNReal.ofReal_one] using hl) ?_
    filter_upwards [eventually_kernel_guard hS st] with n hn ω hω
    have hx := fixedTimes_continuousSlice_apply (η := η) (S n).toKernelScale st hn ω 0 0
    change R < |(S n).continuousSlice η st ω (0, 0)| at hω
    rw [hx] at hω
    refine (ENNReal.ofReal_le_ofReal hω.le).trans (le_iSup_of_le (0 : Plane)
      (le_iSup_of_le (0 : Plane) ?_))
    have ht' : st.1.1 + t = st.1.2 := by dsimp [t]; ring
    simp [ht', KernelScale.gain]
  · intro M u ε hu hε
    have hM : 1 ≤ (M : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) M]
    obtain ⟨r, hr, hrl, hru⟩ := small_scale (C := C * ((M : ℝ)+2)^2)
      (div_pos hG.1 (by norm_num) : 0 < δ/4) (half_pos he) hu hε
    have h0 : |st.1.1 - st.1.1| + |st.1.2 - st.1.2| ≤ r := by simpa using hr.le
    obtain ⟨hp, hl⟩ := hmod (M+2) _ _ _ _ r hM het hte h0 hrl
    refine ⟨r/2, half_pos hr, ?_⟩
    change ∀ᶠ n in atTop, (S n).P.map ((S n).continuousSlice η st)
      (badSpatial M u (r/2)) ≤ ε
    simp only [Measure.map_apply (hm _) (badSpatial_measurable M u (r/2))]
    refine eventually_tail_le hu hru (by simpa only [ENNReal.ofReal_one] using hp)
      (by simpa only [ENNReal.ofReal_one] using hl) ?_
    filter_upwards [eventually_kernel_guard hS st] with n hn ω hω
    obtain ⟨x, hx, y, hy, hxy, hab⟩ := hω
    rw [fixedTimes_continuousSlice_apply _ st hn ω x.1 x.2,
      fixedTimes_continuousSlice_apply _ st hn ω y.1 y.2] at hab
    refine (ENNReal.ofReal_le_ofReal hab.le).trans
      (le_iSup_of_le x.1 (le_iSup_of_le x.2 (le_iSup_of_le y.1 (le_iSup_of_le y.2
        (le_iSup_of_le ?_ le_rfl)))))
    have hx' := ball_norm_lt hx
    have hy' := ball_norm_lt hy
    rw [Prod.norm_def] at hx' hy'
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hxy
    exact ⟨(le_max_left ..).trans_lt hx', (le_max_right ..).trans_lt hx',
      (le_max_left ..).trans_lt hy', (le_max_right ..).trans_lt hy',
      by linarith [le_max_left ‖x.1 - y.1‖ ‖x.2 - y.2‖, le_max_right ‖x.1 - y.1‖ ‖x.2 - y.2‖]⟩

public theorem height_tight (h2 : Foundations.scaled_height_estimates.Stmt) (hCw : 1 ≤ Cw)
    (hG : HasUniformGrowthBounds η Cw δ cs G)
    (hS : IsJointScaling η (fun n => (S n).toKernelScale)) (s : ℝ) :
    IsTightMeasureSet (range fun n => (S n).P.map ((S n).heightSlice s)) := by
  have hm n := fixedTimes_measurable_heightSlice (S n) s
  let μ : ℕ → ProbabilityMeasure Height := fun n =>
    ⟨(S n).P.map ((S n).heightSlice s), ⟨by rw [Measure.map_apply (hm n) MeasurableSet.univ]; simp⟩⟩
  change IsTightMeasureSet (range fun n => (μ n : Measure Height))
  apply Foundations.tightOfModulus Plane μ
  · intro ε hε
    obtain ⟨B, hB, hbound⟩ := height_origin_lintegral h2 hCw hG hS s
    obtain ⟨R, hR, hRε⟩ := large_threshold (B := B.toReal) hε
    rw [ENNReal.ofReal_toReal hB.ne] at hRε
    refine ⟨R, ?_⟩
    have ho : MeasurableSet {f : Height | R < |f 0|} :=
      (isOpen_lt continuous_const (continuous_eval_const 0).abs).measurableSet
    simp only [μ, ProbabilityMeasure.coe_mk, Measure.map_apply (hm _) ho]
    filter_upwards [hbound] with n hn
    apply measure_le_of_lintegral_le _ hR _ (hn.trans hRε.le)
    · exact (ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp ((ContinuousMap.measurable_eval 0).comp (hm n)))).aemeasurable
    · exact fun ω hω => ENNReal.ofReal_le_ofReal (show R < _ from hω).le
  · intro M u ε hu hε
    obtain ⟨C, hC, h⟩ := h2 η Cw δ cs G hCw hG 1 le_rfl
    have hspace := (h S hS).2.2.1
    obtain ⟨r, hr, hrl, hru⟩ := small_scale (C := C * ((M : ℝ)+2))
      (div_pos hG.1 (by norm_num) : 0 < δ/2) zero_lt_one hu hε
    have hM : 1 ≤ (M : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) M]
    obtain ⟨hp, hl⟩ := hspace (M+2) s r hM hr hrl
    refine ⟨r, hr, ?_⟩
    change ∀ᶠ n in atTop, (S n).P.map ((S n).heightSlice s) (badSpatial M u r) ≤ ε
    simp only [Measure.map_apply (hm _) (badSpatial_measurable M u r)]
    refine eventually_tail_le hu hru (by simpa only [ENNReal.ofReal_one] using hp)
      (by simpa only [ENNReal.ofReal_one] using hl) (Eventually.of_forall fun n ω hω => ?_)
    obtain ⟨x, hx, y, hy, hxy, hab⟩ := hω
    exact (ENNReal.ofReal_le_ofReal hab.le).trans
      (le_iSup_of_le x (le_iSup_of_le y
        (le_iSup_of_le ⟨ball_norm_lt hx, ball_norm_lt hy, by rwa [dist_eq_norm] at hxy⟩ le_rfl)))

end KPZ.LimitExistenceProof
