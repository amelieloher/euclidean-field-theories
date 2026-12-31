module

public import KPZ.Statements.Foundations.SmoothedHeight
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Contraction
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Spatial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Group.Integral
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Mixing of the smoothed height and its tilted measures

The periodic heat averaging estimates give relative oscillation bounds for the partition
function and for its version weighted by a bounded periodic test. They imply the height
and measure bounds in Step 1 of the proof of Lemma 7.1. A final half unit of heat averaging converts
oscillation into a spatial derivative bound.
-/

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace ContDiff

namespace KPZ.Foundations

open HeightHeat

private noncomputable def gradientMoment : ℝ :=
  ∫ z : Plane, heatKernel (1 / 2) z * ‖z‖

private theorem gradientMoment_nonneg : 0 ≤ gradientMoment :=
  integral_nonneg (fun z => mul_nonneg (kernel_pos (by norm_num : (0 : ℝ) < 1 / 2) z).le
    (norm_nonneg _))

private theorem first_moment_integrable (x : Plane) :
    Integrable (fun y => heatKernel (1 / 2) (x - y) * ‖y - x‖) := by
  have hs : (0 : ℝ) < 1 / 2 := by norm_num
  have hi := heatAverage_normsq_integrable hs (measurable_const (a := (1 : ℝ)))
    (B := 1) (fun _ => by norm_num) x
  simp only [mul_one] at hi
  refine ((kernel_integrable hs x).add hi).mono' (Measurable.aestronglyMeasurable ?_)
    (ae_of_all _ fun y => ?_)
  · unfold heatKernel
    fun_prop
  · have hn : ‖y - x‖ ≤ 1 + ‖y - x‖ ^ 2 := by nlinarith only [sq_nonneg (‖y - x‖ - 1)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (kernel_pos hs _).le (norm_nonneg _))]
    simpa only [mul_add, mul_one, Pi.add_apply] using mul_le_mul_of_nonneg_left hn (kernel_pos hs (x - y)).le

private theorem first_moment (x : Plane) :
    (∫ y, heatKernel (1 / 2) (x - y) * ‖y - x‖) = gradientMoment := by
  rw [← integral_add_right_eq_self (fun y => heatKernel (1 / 2) (x - y) * ‖y - x‖) x]
  simp only [add_sub_cancel_right, sub_add_eq_sub_sub_swap, sub_self, zero_sub, heatKernel, norm_neg,
    gradientMoment]

private theorem gradient_bound {g : Plane → ℝ} (hm : Measurable g) {K D : ℝ}
    (hK : ∀ y, |g y| ≤ K) (x : Plane) (hD : ∀ y, |g y - g x| ≤ D) :
    ‖fderiv ℝ (heatAverage (1 / 2) g) x‖ ≤ 2 * gradientMoment * D := by
  have hs : (0 : ℝ) < 1 / 2 := by norm_num
  have hD0 := (abs_nonneg _).trans (hD x)
  let v (y : Plane) := g y - g x
  have hv : Measurable v := hm.sub_const _
  have he (z : Plane) : heatAverage (1 / 2) v z = heatAverage (1 / 2) g z - g x := by
    unfold heatAverage v
    simp_rw [mul_sub]
    rw [integral_sub (heatAverage_integrable hm hK hs z) ((kernel_integrable hs z).mul_const _),
      integral_mul_const, kernel_mass hs z, one_mul]
  have hdiff := (heatAverage_contDiff hs hm hK).differentiable (by simp) x
  have hd : fderiv ℝ (heatAverage (1 / 2) v) x = fderiv ℝ (heatAverage (1 / 2) g) x := by
    rw [funext he]
    exact (hdiff.hasFDerivAt.sub_const _).fderiv
  rw [← hd]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [gradientMoment_nonneg]) fun e => ?_
  rw [heatAverage_fderiv hs hv hD, Real.norm_eq_abs, abs_mul,
    show |((1 / 2 : ℝ)⁻¹)| = 2 by norm_num, heatAverage]
  have hi : Integrable (fun y => (heatKernel (1 / 2) (x - y) * ‖y - x‖) * (D * ‖e‖)) :=
    (first_moment_integrable x).mul_const _
  have hdom (y : Plane) : |heatKernel (1 / 2) (x - y) * (⟪y - x, e⟫ * v y)| ≤
      (heatKernel (1 / 2) (x - y) * ‖y - x‖) * (D * ‖e‖) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (kernel_pos hs _).le]
    calc
      _ ≤ heatKernel (1 / 2) (x - y) * ((‖y - x‖ * ‖e‖) * D) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (abs_real_inner_le_norm _ _) (hD y)
          (abs_nonneg _) (by positivity)) (kernel_pos hs _).le
      _ = _ := by ring
  have hf : Integrable (fun y => heatKernel (1 / 2) (x - y) * (⟪y - x, e⟫ * v y)) := by
    have hm' : Measurable (fun y => heatKernel (1 / 2) (x - y) * (⟪y - x, e⟫ * v y)) := by
      unfold heatKernel
      fun_prop
    exact hi.mono' hm'.aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]
      exact hdom y)
  calc
    _ ≤ 2 * ∫ y, |heatKernel (1 / 2) (x - y) * (⟪y - x, e⟫ * v y)| := by
      gcongr
      exact abs_integral_le_integral_abs
    _ ≤ 2 * ∫ y, (heatKernel (1 / 2) (x - y) * ‖y - x‖) * (D * ‖e‖) := by
      exact mul_le_mul_of_nonneg_left (integral_mono hf.abs hi hdom) (by norm_num)
    _ = _ := by rw [integral_mul_const, first_moment]; ring

private theorem heatAverage_abs_le {s : ℝ} (hs : 0 < s) {g v : Plane → ℝ}
    (hm : Measurable g) (hv : Measurable v) {B : ℝ} (hb : ∀ y, |g y| ≤ B)
    (hvg : ∀ y, |v y| ≤ g y) (x : Plane) :
    |heatAverage s v x| ≤ heatAverage s g x := by
  have hB (y : Plane) := (hvg y).trans ((le_abs_self _).trans (hb y))
  have hi := heatAverage_integrable hv hB hs x
  have hg := heatAverage_integrable hm hb hs x
  refine abs_integral_le_integral_abs.trans (integral_mono hi.abs hg fun y => ?_)
  dsimp only
  rw [abs_mul, abs_of_nonneg (kernel_pos hs _).le]
  exact mul_le_mul_of_nonneg_left (hvg y) (kernel_pos hs _).le

private theorem log_diff_bound {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / m := by
  have ha' := hm.trans_le ha
  have hb' := hm.trans_le hb
  have hquot (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (hmv : m ≤ v)
      (hd : u - v ≤ |a - b|) : Real.log u - Real.log v ≤ |a - b| / m := by
    rw [← Real.log_div hu.ne' hv.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hu hv)
    rw [show u / v - 1 = (u - v) / v by field_simp] at hlog
    exact hlog.trans ((div_le_div_of_nonneg_right hd hv.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hm hmv))
  rw [abs_le]
  have hba : b - a ≤ |a - b| := by rw [abs_sub_comm]; exact le_abs_self _
  exact ⟨by linarith only [hquot b a hb' ha' ha hba],
    hquot a b ha' hb' hb (le_abs_self _)⟩

private theorem ratio_diff_bound {a b u v m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b)
    (hv : |v| ≤ b) : |u / a - v / b| ≤ (|u - v| + |a - b|) / m := by
  have ha' := hm.trans_le ha
  have hb' := hm.trans_le hb
  have he : u / a - v / b = (u - v) / a + (v / b) * ((b - a) / a) := by
    field_simp
    ring
  have h₁ : |v / b| ≤ 1 := by rw [abs_div, abs_of_pos hb']; exact (div_le_one₀ hb').mpr hv
  rw [he]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, show |(u - v) / a| = |u - v| / a by rw [abs_div, abs_of_pos ha'],
    show |(b - a) / a| = |a - b| / a by rw [abs_div, abs_of_pos ha', abs_sub_comm b a],
    add_div]
  refine add_le_add ?_ ?_
  · exact div_le_div_of_nonneg_left (abs_nonneg _) hm ha
  · exact (mul_le_of_le_one_left (by positivity) h₁).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hm ha)

/-- Uniform exponential decay in the smoothing time on every positive finite torus. -/
public theorem smoothedHeightMixing : SmoothedHeightMixing.Stmt := by
  intro l hl hlt
  have hL : 0 < l.toReal := ENNReal.toReal_pos hl.ne' hlt.ne
  obtain ⟨c, A, hc, hA, hdecay⟩ := heatAverage_decay hL
  let M := heatRowConstant l
  let L := A * Real.exp (c * (3 / 4))
  have hM : 0 < M := lt_trans zero_lt_one (heatRowConstant_gt_one l)
  have hL' : 0 < L := by dsimp only [L]; positivity
  let C := (2 + 2 * gradientMoment) * L * M
  refine ⟨C, c, hc, ?_⟩
  intro s hs h hper x y
  have hs' : 0 < s := by linarith
  obtain ⟨B, hB⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hper
  let g (z : Plane) := Real.exp (h z)
  have hg : Measurable g := Real.measurable_exp.comp h.continuous.measurable
  have hgp : IsPeriodic l g := fun a ha z => congrArg Real.exp (hper a ha z)
  have hgn (z : Plane) : 0 ≤ g z := (Real.exp_pos _).le
  have hgb (z : Plane) : |g z| ≤ Real.exp B := by
    dsimp only [g]
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hB z))
  let U := sSup (range (heatAverage (1 / 4) g))
  have hUhi : BddAbove (range (heatAverage (1 / 4) g)) := by
    refine ⟨Real.exp B, ?_⟩
    rintro _ ⟨z, rfl⟩
    apply (heatAverage_bounds (by norm_num : (0 : ℝ) < 1 / 4) hg hgn
      (fun z => (le_abs_self _).trans (hgb z)) z).2
  have hUp (z : Plane) : heatAverage (1 / 4) g z ≤ U := le_csSup hUhi (mem_range_self z)
  have hU : 0 < U := (average_pos (by norm_num : (0 : ℝ) < 1 / 4) h.continuous.measurable
    (fun z => (le_abs_self _).trans (hB z)) 0).trans_le (hUp 0)
  let m := U / M
  have hmp : 0 < m := div_pos hU hM
  have hbase (z : Plane) : m ≤ heatAverage (1 / 2) g z := by
    apply (div_le_iff₀ hM).mpr
    rw [mul_comm]
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨w, rfl⟩
    have he := heatAverage_compare_times hL hg hgp hgb hgn (le_refl (1 / 4 : ℝ)) w z
    rwa [show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num] at he
  have hlow (r : ℝ) (hr : 1 / 2 ≤ r) (z : Plane) : m ≤ heatAverage r g z := by
    rcases hr.eq_or_lt with he | he
    · rw [← he]
      exact hbase z
    · have hpos : 0 < r - 1 / 2 := by linarith
      have hh := (heatAverage_bounds hpos (measurable_heatAverage _ hg) hbase
        (fun z => (heatAverage_bounds (by norm_num : (0 : ℝ) < 1 / 2) hg hgn
          (fun w => (le_abs_self _).trans (hgb w)) z).2) z).1
      rwa [heatAverage_comp hg hgb hpos (by norm_num : (0 : ℝ) < 1 / 2),
        sub_add_cancel] at hh
  have habs (z : Plane) : |heatAverage (1 / 4) g z| ≤ U := by
    have hz : 0 ≤ heatAverage (1 / 4) g z :=
      integral_nonneg (fun w => mul_nonneg (kernel_pos
        (by norm_num : (0 : ℝ) < 1 / 4) (z - w)).le (hgn w))
    rw [abs_of_nonneg hz]
    exact hUp z
  have hshift {v : Plane → ℝ} (hvm : Measurable v) {K : ℝ} (hvb : ∀ w, |v w| ≤ K)
      (r : ℝ) (hr : 1 / 2 ≤ r) (z : Plane) :
      heatAverage (r - 1 / 4) (heatAverage (1 / 4) v) z = heatAverage r v z := by
    rw [heatAverage_comp hvm hvb (by linarith : 0 < r - 1 / 4)
      (by norm_num : (0 : ℝ) < 1 / 4), sub_add_cancel]
  let D := L * U * Real.exp (-c * s)
  have hosc {v : Plane → ℝ} (hvm : Measurable v) (hvp : IsPeriodic l v)
      {K : ℝ} (hvb : ∀ w, |v w| ≤ K) (hvU : ∀ w, |heatAverage (1 / 4) v w| ≤ U)
      (r : ℝ) (hr : s - 1 / 2 ≤ r) (x y : Plane) :
      |heatAverage r v x - heatAverage r v y| ≤ D := by
    have hr' : 1 / 2 ≤ r := by linarith
    have hd := hdecay (measurable_heatAverage _ hvm) (heatAverage_periodic _ hvp)
      hvU (show 1 / 4 ≤ r - 1 / 4 by linarith) x y
    rw [hshift hvm hvb r hr' x, hshift hvm hvb r hr' y] at hd
    refine hd.trans ?_
    have he : -c * (r - 1 / 4) ≤ c * (3 / 4) + -c * s := by
      nlinarith only [mul_nonneg hc.le (show 0 ≤ r - (s - 1 / 2) by linarith)]
    unfold D L
    calc
      _ ≤ (A * U) * Real.exp (c * (3 / 4) + -c * s) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
      _ = _ := by rw [Real.exp_add]; ring
  have hDx := hosc hg hgp hgb habs s (by linarith) x y
  have hmx := hlow s (by linarith) x
  have hmy := hlow s (by linarith) y
  have hD0 : 0 ≤ D := by dsimp only [D]; positivity
  have hquot : D / m = L * M * Real.exp (-c * s) := by
    dsimp only [D, m]
    field_simp
  have hlog : |smoothedHeight s h x - smoothedHeight s h y| ≤ D / m :=
    (log_diff_bound hmp hmx hmy).trans (div_le_div_of_nonneg_right hDx hmp.le)
  refine ⟨hlog.trans ?_, ?_, ?_⟩
  · rw [hquot]
    dsimp only [C]
    have h := gradientMoment_nonneg
    nlinarith only [mul_nonneg (show 0 ≤ L * M * Real.exp (-c * s) by positivity)
      (show 0 ≤ 1 + 2 * gradientMoment by positivity)]
  · let r := s - 1 / 2
    have hr : 1 / 2 ≤ r := by dsimp only [r]; linarith
    have hrp : 0 < r := by linarith
    have hme : Measurable (heatAverage r g) := measurable_heatAverage r hg
    have hbe (z : Plane) : |heatAverage r g z| ≤ Real.exp B := abs_le.mpr
      ⟨(neg_nonpos.mpr (Real.exp_pos B).le).trans (heatAverage_bounds hrp hg hgn
        (fun w => (le_abs_self _).trans (hgb w)) z).1, (heatAverage_bounds hrp hg hgn
        (fun w => (le_abs_self _).trans (hgb w)) z).2⟩
    have hd (z : Plane) := hosc hg hgp hgb habs r le_rfl z x
    have hgr := gradient_bound hme hbe x hd
    have he (z : Plane) : heatAverage (1 / 2) (heatAverage r g) z = heatAverage s g z := by
      rw [heatAverage_comp hg hgb (by norm_num : (0 : ℝ) < 1 / 2) hrp,
        show 1 / 2 + r = s by dsimp only [r]; ring]
    rw [funext he] at hgr
    have hp := hmp.trans_le hmx
    have hf := (heatAverage_contDiff hs' hg hgb).differentiable (by simp) x
    change ‖fderiv ℝ (fun z => Real.log (heatAverage s g z)) x‖ ≤ _
    rw [(hf.hasFDerivAt.log hp.ne').fderiv, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp), ← div_eq_inv_mul]
    calc
      _ ≤ (2 * gradientMoment * D) / m :=
        (div_le_div_of_nonneg_right hgr hp.le).trans
          (div_le_div_of_nonneg_left (by positivity [gradientMoment_nonneg]) hmp hmx)
      _ = 2 * gradientMoment * (D / m) := by ring
      _ ≤ _ := by
        rw [hquot]
        dsimp only [C]
        nlinarith only [show 0 ≤ 2 * (L * M * Real.exp (-c * s)) by positivity]
  · intro f hfm hfp hf
    let v (z : Plane) := f z * g z
    have hv : Measurable v := hfm.mul hg
    have hvp : IsPeriodic l v := fun a ha z => by dsimp only [v]; rw [hfp a ha z, hgp a ha z]
    have hvle (z : Plane) : |v z| ≤ g z := by
      dsimp only [v]
      rw [abs_mul, abs_of_nonneg (hgn z)]
      exact mul_le_of_le_one_left (hgn z) (hf z)
    have hvb (z : Plane) : |v z| ≤ Real.exp B := (hvle z).trans ((le_abs_self _).trans (hgb z))
    have hvU (z : Plane) : |heatAverage (1 / 4) v z| ≤ U :=
      (heatAverage_abs_le (by norm_num : (0 : ℝ) < 1 / 4) hg hv hgb hvle z).trans (hUp z)
    have hvosc := hosc hv hvp hvb hvU s (by linarith) x y
    have hvy := heatAverage_abs_le hs' hg hv hgb hvle y
    rw [maximiser_integral_eq hs' h.continuous.measurable x (hmp.trans_le hmx),
      maximiser_integral_eq hs' h.continuous.measurable y (hmp.trans_le hmy)]
    change |heatAverage s v x / heatAverage s g x - heatAverage s v y / heatAverage s g y| ≤ _
    refine (ratio_diff_bound hmp hmx hmy hvy).trans
      ((div_le_div_of_nonneg_right (add_le_add hvosc hDx) hmp.le).trans ?_)
    rw [add_div, hquot]
    dsimp only [C]
    nlinarith only [mul_nonneg (show 0 ≤ L * M * Real.exp (-c * s) by positivity)
      (show 0 ≤ 2 * gradientMoment by positivity [gradientMoment_nonneg])]

end KPZ.Foundations
