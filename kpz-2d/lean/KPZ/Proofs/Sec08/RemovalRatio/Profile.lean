module

public import KPZ.Defs.Sec08
import KPZ.Proofs.Sanity
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The logarithmic test on the fundamental cell

Geometric facts for Step 2 of the proof of Lemma 8.5 and the initial scale of Step 3.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal

namespace KPZ.Removal

/-- On the centered cell the nearest period is the origin. -/
private theorem ratio_torusNorm_of_mem_cell {l : ℝ≥0∞} (hl : 0 < l) {x : Plane}
    (hx : x ∈ cell l) : torusNorm l x = ‖x‖ := by
  by_cases ht : l = ⊤
  · subst l
    exact torusNorm_top x
  have ha : 0 < l.toReal := ENNReal.toReal_pos hl.ne' ht
  apply le_antisymm
  · simpa only [torusNorm, dist_zero_right] using
      (Metric.infDist_le_dist_of_mem (x := x) (zero_mem_lattice l))
  · apply (Metric.le_infDist ⟨0, zero_mem_lattice l⟩).2
    rintro y ⟨n, rfl⟩
    rw [dist_eq_norm]
    have hi (i : Fin 2) : (x i) ^ 2 ≤ (x i - l.toReal * (n i : ℝ)) ^ 2 := by
      have hh := hx i
      rw [← ENNReal.ofReal_toReal ht, ENNReal.ofReal_lt_ofReal_iff ha] at hh
      have hm : |x i| ≤ |x i - l.toReal * (n i : ℝ)| := by
        by_cases hn : n i = 0
        · simp [hn]
        have hn' : 1 ≤ |(n i : ℝ)| := by
          have hnz : (1 : ℤ) ≤ |n i| := by
            rcases lt_or_gt_of_ne hn with hn | hn
            · rw [abs_of_neg hn]
              omega
            · rw [abs_of_pos hn]
              omega
          exact_mod_cast hnz
        have hmul := mul_le_mul_of_nonneg_left hn' ha.le
        have htri := abs_sub (x i - l.toReal * (n i : ℝ)) (x i)
        rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos ha] at htri
        rw [mul_one] at hmul
        linarith
      nlinarith only [hm, abs_nonneg (x i),
        sq_abs (x i), sq_abs (x i - l.toReal * (n i : ℝ))]
    have hs : ‖x‖ ^ 2 ≤ ‖x - l.toReal • WithLp.toLp 2 (fun i => (n i : ℝ))‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_le_sum fun i _ => hi i
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

/-- The torus norm, and hence the logarithmic test, is invariant under every period. -/
public theorem ratio_torusNorm_add_period (l : ℝ≥0∞) (x : Plane) (β : lattice l) :
    torusNorm l (x + β) = torusNorm l x := by
  obtain ⟨β, n, rfl⟩ := β
  let e (m : Fin 2 → ℤ) : Plane := l.toReal • WithLp.toLp 2 (fun i => (m i : ℝ))
  have he (m n : Fin 2 → ℤ) : e (m + n) = e m + e n := by
    ext i
    change l.toReal * ((m i + n i : ℤ) : ℝ) = l.toReal * (m i : ℝ) + l.toReal * (n i : ℝ)
    rw [Int.cast_add, mul_add]
  have him : (fun y : Plane => y + e n) '' lattice l = lattice l := by
    ext y
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨m + n, he m n⟩
    · rintro ⟨m, rfl⟩
      refine ⟨e (m - n), ⟨m - n, rfl⟩, ?_⟩
      change e (m - n) + e n = e m
      rw [← he, sub_add_cancel]
  change Metric.infDist (x + e n) (lattice l) = Metric.infDist x (lattice l)
  calc
    _ = Metric.infDist (x + e n) ((fun y : Plane => y + e n) '' lattice l) := by rw [him]
    _ = _ := Metric.infDist_image (isometry_add_right (e n))

/-- The logarithmic profile equals one on the starting scale. -/
public theorem ratio_logProfile_eq_one {d r : ℝ} (hd : 0 < d) (hr : r ≤ d ^ 2)
    (l : ℝ≥0∞) (x : Plane) : logProfile d l r x = 1 := by
  unfold logProfile
  have hs : Real.sqrt r ≤ d := (Real.sqrt_le_iff.2 ⟨hd.le, hr⟩)
  have hnorm : 0 ≤ torusNorm l x := Metric.infDist_nonneg
  have hden : 0 < d + torusNorm l x := by positivity
  have hle : Real.sqrt r / (d + torusNorm l x) ≤ 1 :=
    (div_le_one hden).2 (hs.trans (le_add_of_nonneg_right hnorm))
  have hlog : Real.log (Real.sqrt r / (d + torusNorm l x)) ≤ 0 :=
    Real.log_nonpos (by positivity) hle
  rw [max_eq_left hlog, add_zero]

private theorem lintegral_radial_inv {R : ℝ} (hR : 0 < R) :
    (∫⁻ x : Plane in ball 0 R, ENNReal.ofReal (R / ‖x‖)) =
      ENNReal.ofReal (2 * Real.pi * R ^ 2) := by
  let f (z : ℝ) : ℝ := R / z
  have hdim : Module.finrank ℝ Plane = 2 := by simp
  have hrad : Set.EqOn (fun z : ℝ => z ^ (Module.finrank ℝ Plane - 1) • f z)
      (fun _ => R) (Ioo 0 R) := by
    intro z hz
    simp only [hdim, Nat.reduceSub, pow_one, smul_eq_mul, f]
    exact mul_div_cancel₀ _ hz.1.ne'
  have hint : IntegrableOn (fun x : Plane => f ‖x‖) (ball 0 R) := by
    rw [integrableOn_fun_norm_addHaar volume,
      integrableOn_congr_fun hrad measurableSet_Ioo]
    exact integrableOn_const (measure_Ioo_lt_top.ne)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x => div_nonneg hR.le (norm_nonneg x))]
  congr 1
  let g : ℝ → ℝ := (Iio R).indicator f
  have hg (x : Plane) : (ball (0 : Plane) R).indicator (fun x => f ‖x‖) x = g ‖x‖ := by
    simp [g, Set.indicator, Metric.mem_ball, dist_zero_right]
  rw [← integral_indicator measurableSet_ball]
  change (∫ x : Plane, (ball (0 : Plane) R).indicator (fun x => f ‖x‖) x) = _
  simp_rw [hg]
  rw [integral_fun_norm_addHaar volume g, hdim]
  have hcut : (∫ z in Ioi (0 : ℝ), z ^ (2 - 1 : ℕ) • g z) =
      ∫ z in Ioo (0 : ℝ) R, R := by
    have hfun : Set.EqOn (fun z : ℝ => z ^ (2 - 1 : ℕ) • g z)
        ((Iio R).indicator fun _ => R) (Ioi 0) := by
      intro z hz
      by_cases h : z < R
      · simp only [g, Set.indicator_of_mem (show z ∈ Iio R from h), Nat.reduceSub, pow_one, smul_eq_mul, f]
        exact mul_div_cancel₀ _ hz.ne'
      · have hn : z ∉ Iio R := h
        simp [g, Set.indicator_of_notMem hn]
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
  rw [hcut, setIntegral_const]
  simp [measureReal_def, ENNReal.toReal_ofReal Real.pi_pos.le, hR.le, smul_eq_mul]
  ring

private theorem log_power_sq_le {d R x m : ℝ} (hd : 0 < d) (hx : 0 < x)
    (hxR : x < R) (hm : 1 ≤ m) {n : ℕ} (hn : 4 * m ≤ n) :
    ((1 + max 0 (Real.log (R / (d + x)))) ^ (2 * m) - 1) ^ 2 ≤
      (n.factorial : ℝ) * Real.exp 1 * (R / x) := by
  let L : ℝ := 1 + max 0 (Real.log (R / (d + x)))
  have hL : 1 ≤ L := le_add_of_nonneg_right (le_max_left _ _)
  have hL' : 0 ≤ L := zero_le_one.trans hL
  have hLpow : 1 ≤ L ^ (2 * m) := Real.one_le_rpow hL (by linarith)
  have hR : 0 < R := hx.trans hxR
  have hlog : Real.log (R / (d + x)) ≤ Real.log (R / x) := by
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) hx (by linarith)
  have hmajor : L ≤ 1 + Real.log (R / x) :=
    add_le_add_right (max_le (Real.log_nonneg ((one_le_div hx).2 hxR.le)) hlog) _
  change (L ^ (2 * m) - 1) ^ 2 ≤ _
  calc
    _ ≤ (L ^ (2 * m)) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.2 hLpow) (sub_le_self _ zero_le_one) _
    _ = L ^ (4 * m) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL']; push_cast; ring_nf
    _ ≤ L ^ n := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL hn
    _ ≤ (n.factorial : ℝ) * Real.exp L := by
      have h := (div_le_iff₀ (by exact_mod_cast n.factorial_pos : (0 : ℝ) < n.factorial)).1
        (Real.pow_div_factorial_le_exp L hL' n)
      simpa only [mul_comm] using h
    _ ≤ _ := by
      have he := Real.exp_le_exp.mpr hmajor
      rw [show Real.exp (1 + Real.log (R / x)) = Real.exp 1 * (R / x) by
        rw [Real.exp_add, Real.exp_log (by positivity)]] at he
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left he (by positivity)

/-- The squared (L^2) norm of the excess of the logarithmic test is bounded
by a constant times (r), uniformly in the cutoff and the side length. -/
public theorem ratio_logProfile_excess_l2 (m : ℝ) (hm : 1 ≤ m) :
    ∃ K : ℝ, 0 < K ∧ ∀ {d r : ℝ}, 0 < d → 0 < r →
      ∀ {l : ℝ≥0∞}, 0 < l →
      (∫⁻ x in cell l, ENNReal.ofReal ((logProfile d l (2 * r) x ^ (2 * m) - 1) ^ 2)) ≤
        ENNReal.ofReal (K * r) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (4 * m)
  let A : ℝ := (n.factorial : ℝ) * Real.exp 1
  have hA : 0 < A := mul_pos (by exact_mod_cast n.factorial_pos) (Real.exp_pos _)
  refine ⟨A * (4 * Real.pi), by positivity, ?_⟩
  intro d r hd hr l hl
  let R := Real.sqrt (2 * r)
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hRsq : R ^ 2 = 2 * r := Real.sq_sqrt (by positivity)
  let g (x : Plane) : ℝ≥0∞ := (ball (0 : Plane) R).indicator
    (fun x => ENNReal.ofReal A * ENNReal.ofReal (R / ‖x‖)) x
  have hcellm : MeasurableSet (cell l) := by
    rw [show cell l = ⋂ i : Fin 2, {x : Plane | ENNReal.ofReal (2 * |x i|) < l} by
      ext x
      simp only [cell, Set.mem_ofPred_eq, Set.mem_iInter]]
    exact MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) measurable_const
  have hbound : ∀ᵐ x ∂(volume : Measure Plane).restrict (cell l),
      ENNReal.ofReal ((logProfile d l (2 * r) x ^ (2 * m) - 1) ^ 2) ≤ g x := by
    have hzero : ∀ᵐ x : Plane ∂(volume : Measure Plane), x ≠ 0 := by
      rw [ae_iff]
      rw [show {x : Plane | ¬ x ≠ 0} = {0} by ext x; simp]
      exact measure_singleton _
    filter_upwards [ae_restrict_of_ae hzero, ae_restrict_mem₀ hcellm.nullMeasurableSet]
      with x hx hcell
    rw [logProfile, ratio_torusNorm_of_mem_cell hl hcell]
    by_cases hsmall : ‖x‖ < R
    · simp only [g]
      rw [Set.indicator_of_mem (by simpa only [Metric.mem_ball, dist_zero_right] using hsmall),
        ← ENNReal.ofReal_mul hA.le]
      exact ENNReal.ofReal_le_ofReal (log_power_sq_le hd (norm_pos_iff.2 hx) hsmall hm hn)
    · have hlog : Real.log (R / (d + ‖x‖)) ≤ 0 := by
        apply Real.log_nonpos (by positivity)
        exact (div_le_one (by positivity)).2 ((le_of_not_gt hsmall).trans (by linarith))
      change ENNReal.ofReal (((1 + max 0 (Real.log (R / (d + ‖x‖)))) ^ (2 * m) - 1) ^ 2) ≤ _
      simp [max_eq_left hlog]
  refine (lintegral_mono_ae hbound).trans ((lintegral_mono' Measure.restrict_le_self
    (show g ≤ g from le_rfl)).trans ?_)
  simp only [g]
  have hmeas : Measurable (fun x : Plane => ENNReal.ofReal (R / ‖x‖)) := by fun_prop
  rw [lintegral_indicator measurableSet_ball,
    lintegral_const_mul _ hmeas,
    lintegral_radial_inv hR, ← ENNReal.ofReal_mul hA.le, hRsq]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  exact le_rfl

end KPZ.Removal
