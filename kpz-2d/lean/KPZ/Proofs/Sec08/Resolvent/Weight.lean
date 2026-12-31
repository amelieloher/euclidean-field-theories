module

public import KPZ.Defs.Plane
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import KPZ.Proofs.Sanity
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Group.LIntegral
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Common.Lattice

/-!
# The reciprocal-distance Schur weight

The cutoff in the denominator makes the weights finite at every point.
The heat average is bounded uniformly in that cutoff, as in
Step 2 of the proof of Lemma 8.4.
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace KPZ

/-- Reciprocal distance to the lattice, with the denominator bounded below by the cutoff. -/
@[expose] public noncomputable def resolventWeight (d : ℝ) (l : ℝ≥0∞) (x : Plane) : ℝ :=
  1 + (max d (torusNorm l x))⁻¹

public theorem resolventWeight_one_le (d : ℝ) (l : ℝ≥0∞) (x : Plane) :
    1 ≤ resolventWeight d l x := by
  exact le_add_of_nonneg_right (inv_nonneg.mpr (Metric.infDist_nonneg.trans (le_max_right _ _)))

public theorem resolventWeight_measurable (d : ℝ) (l : ℝ≥0∞) :
    Measurable (resolventWeight d l) := by
  have hc : LipschitzWith 1 (torusNorm l) := Metric.lipschitz_infDist_pt (lattice l)
  unfold resolventWeight
  exact measurable_const.add ((measurable_const.max hc.continuous.measurable).inv)

public theorem resolvent_torusNorm_neg (l : ℝ≥0∞) (x : Plane) :
    torusNorm l (-x) = torusNorm l x := by
  have hh (y : Plane) : torusNorm l y ≤ torusNorm l (-y) := by
    refine (Metric.le_infDist ⟨0, zero_mem_lattice l⟩).2 fun z hz => ?_
    have h := Metric.infDist_le_dist_of_mem (x := y) (WeightAux.neg_mem_lattice hz)
    rw [dist_eq_norm, sub_neg_eq_add] at h
    rw [dist_eq_norm, show -y - z = -(y + z) by abel, norm_neg]
    exact h
  exact le_antisymm (by simpa only [neg_neg] using hh (-x)) (hh x)

public theorem resolventWeight_neg (d : ℝ) (l : ℝ≥0∞) (x : Plane) :
    resolventWeight d l (-x) = resolventWeight d l x := by
  rw [resolventWeight, resolventWeight, resolvent_torusNorm_neg]

private theorem resolvent_lattice_dist {l : ℝ≥0∞} (hl : 4 ≤ l)
    {β γ : lattice l} (hne : β ≠ γ) : 4 ≤ ‖(β : Plane) - γ‖ := by
  have hlt : l ≠ ⊤ := by
    intro he
    subst l
    exact hne (Subtype.ext (by
      have hβ := β.property
      have hγ := γ.property
      simp only [lattice_top, Set.mem_singleton_iff] at hβ hγ
      exact hβ.trans hγ.symm))
  have ha : 4 ≤ l.toReal := by exact_mod_cast ENNReal.toReal_mono hlt hl
  obtain ⟨b, m, rfl⟩ := β
  obtain ⟨c, n, rfl⟩ := γ
  have hmn : m ≠ n := by rintro rfl; exact hne rfl
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hmn
  have hnorm := PiLp.norm_apply_le (p := 2)
    ((l.toReal • WithLp.toLp 2 (fun i => (m i : ℝ)) : Plane) -
      l.toReal • WithLp.toLp 2 (fun i => (n i : ℝ))) i
  change ‖l.toReal * (m i : ℝ) - l.toReal * (n i : ℝ)‖ ≤ _ at hnorm
  refine le_trans ?_ hnorm
  have hm : (1 : ℝ) ≤ |(m i : ℝ) - (n i : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  nlinarith only [ha, mul_le_mul_of_nonneg_left hm (show 0 ≤ l.toReal from ENNReal.toReal_nonneg)]

private theorem resolvent_near_lattice {l : ℝ≥0∞} (hl : 4 ≤ l) {x : Plane}
    {r : ℝ} (hr : r ≤ 1) (hx : torusNorm l x < r) :
    ∃ β : lattice l, ‖x - β‖ < r ∧ torusNorm l x = ‖x - β‖ := by
  have hne : (lattice l).Nonempty := ⟨0, zero_mem_lattice l⟩
  obtain ⟨β, hβ, hb⟩ := (Metric.infDist_lt_iff hne).mp hx
  rw [dist_eq_norm] at hb
  refine ⟨⟨β, hβ⟩, hb, le_antisymm ?_ ?_⟩
  · exact (Metric.infDist_le_dist_of_mem hβ).trans_eq (dist_eq_norm _ _)
  · apply (Metric.le_infDist hne).2
    intro γ hγ
    by_cases h : γ = β
    · rw [h, dist_eq_norm]
    have hsep := resolvent_lattice_dist hl (β := (⟨β, hβ⟩ : lattice l))
      (γ := ⟨γ, hγ⟩) (fun he => h (congrArg Subtype.val he).symm)
    have htri := norm_sub_le (x - γ) (x - β)
    rw [show (x - γ) - (x - β) = β - γ by abel] at htri
    rw [dist_eq_norm]
    change 4 ≤ ‖β - γ‖ at hsep
    linarith

private theorem resolvent_ball_inverse (r : ℝ) (hr : 0 < r) :
    (∫⁻ y in ball (0 : Plane) r, ENNReal.ofReal (‖y‖⁻¹)) =
      ENNReal.ofReal ((2 * (volume : Measure Plane).real (ball 0 1)) * r) := by
  have hi : IntegrableOn (fun y : Plane => ‖y‖⁻¹) (ball 0 r) := by
    rw [integrableOn_fun_norm_addHaar (μ := (volume : Measure Plane))]
    have hvol : volume (Ioo (0 : ℝ) r) < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
    refine (integrableOn_const (C := (1 : ℝ)) hvol.ne).congr_fun ?_ measurableSet_Ioo
    intro y hy
    simp [hy.1.ne']
  have hn : 0 ≤ᵐ[volume.restrict (ball (0 : Plane) r)] (fun y : Plane => ‖y‖⁻¹) :=
    ae_of_all _ fun _ => inv_nonneg.mpr (norm_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  congr 1
  rw [← integral_indicator measurableSet_ball]
  let g : ℝ → ℝ := (Iio r).indicator (fun u => u⁻¹)
  have he (y : Plane) : (ball 0 r).indicator (fun y : Plane => ‖y‖⁻¹) y = g ‖y‖ := by
    by_cases hy : y ∈ ball (0 : Plane) r
    · have h : ‖y‖ ∈ Iio r := by simpa only [Metric.mem_ball, dist_zero_right, mem_Iio] using hy
      rw [indicator_of_mem hy]
      exact (indicator_of_mem h _).symm
    · have h : ‖y‖ ∉ Iio r := by simpa only [Metric.mem_ball, dist_zero_right, mem_Iio] using hy
      rw [indicator_of_notMem hy]
      exact (indicator_of_notMem h _).symm
  simp_rw [he]
  rw [integral_fun_norm_addHaar volume g, finrank_euclideanSpace_fin]
  simp only [show (2 : ℕ) - 1 = 1 by decide, pow_one, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  have hg (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      u * g u = (Ioo 0 r).indicator (fun _ => (1 : ℝ)) u := by
    by_cases h : u < r
    · have hu₀ : 0 < u := hu
      rw [indicator_of_mem (show u ∈ Ioo 0 r from ⟨hu₀, h⟩)]
      change u * (Iio r).indicator (fun v => v⁻¹) u = 1
      rw [indicator_of_mem (show u ∈ Iio r from h), mul_inv_cancel₀ hu₀.ne']
    · rw [indicator_of_notMem (fun hh : u ∈ Ioo 0 r => h hh.2)]
      change u * (Iio r).indicator (fun v => v⁻¹) u = 0
      rw [indicator_of_notMem (show u ∉ Iio r from h), mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hg, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Ioi_self, setIntegral_const, smul_eq_mul, mul_one]
  simp only [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hr.le, mul_assoc]

private theorem resolvent_weight_ball (d r : ℝ) (hr : 0 < r) :
    (∫⁻ u, (ball (0 : Plane) r).indicator
      (fun u => ENNReal.ofReal ((max d ‖u‖)⁻¹)) u) ≤
      ENNReal.ofReal ((2 * (volume : Measure Plane).real (ball 0 1)) * r) := by
  rw [lintegral_indicator measurableSet_ball, ← resolvent_ball_inverse r hr]
  apply lintegral_mono_ae
  have hn₀ : ∀ᵐ u : Plane ∂volume, u ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton (0 : Plane)
  have hn : ∀ᵐ u : Plane ∂volume.restrict (ball 0 r), u ≠ 0 :=
    hn₀.filter_mono (ae_mono (Measure.restrict_le_self))
  filter_upwards [hn] with u hu
  exact ENNReal.ofReal_le_ofReal (inv_anti₀ (norm_pos_iff.mpr hu) (le_max_right _ _))

public theorem resolvent_average_weight :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℝ}, 0 < d → ∀ {l : ℝ≥0∞}, 4 ≤ l →
      ∀ {s : ℝ}, 0 < s → ∀ x : Plane,
      (∫⁻ u, ENNReal.ofReal (heatKernel (2 * s) u) *
        ENNReal.ofReal (resolventWeight d l (x + u))) ≤
        ENNReal.ofReal (C * (1 + s ^ (-(1 / 2) : ℝ))) := by
  let V := 2 * (volume : Measure Plane).real (ball 0 1)
  have hV : 0 ≤ V := by positivity
  refine ⟨2 + 3 * V, by positivity, ?_⟩
  intro d hd l hl s hs x
  let : Countable (lattice l) := KPZ.countable_lattice l
  let r := min (Real.sqrt s) 1
  have hr : 0 < r := lt_min (by positivity) zero_lt_one
  have hr₁ : r ≤ 1 := min_le_right _ _
  let f : Plane → ℝ≥0∞ := (ball (0 : Plane) r).indicator
    (fun u => ENNReal.ofReal ((max d ‖u‖)⁻¹))
  let p : Plane → ℝ≥0∞ := fun x => ENNReal.ofReal (heatKernel (2 * s) x)
  have hf : Measurable f := ((measurable_const.max continuous_norm.measurable).inv.ennreal_ofReal)
    |>.indicator measurableSet_ball
  have hp : Measurable p := ENNReal.measurable_ofReal.comp
    (resolvent_measurable_heatKernel.comp (measurable_const.prodMk measurable_id))
  have hpt (u : Plane) : ENNReal.ofReal (resolventWeight d l (x + u)) ≤
      ENNReal.ofReal (1 + r⁻¹) + ∑' β : lattice l, f (x + u - β) := by
    by_cases h : torusNorm l (x + u) < r
    · obtain ⟨β, hβ, hb⟩ := resolvent_near_lattice hl hr₁ h
      rw [resolventWeight, hb, ENNReal.ofReal_add zero_le_one
        (inv_nonneg.mpr (hd.le.trans (le_max_left _ _)))]
      have hval : f (x + u - β) = ENNReal.ofReal ((max d ‖x + u - (β : Plane)‖)⁻¹) :=
        indicator_of_mem (by simpa only [mem_ball, dist_zero_right] using hβ) _
      rw [← hval]
      gcongr
      · exact le_add_of_nonneg_right (inv_nonneg.mpr hr.le)
      · exact ENNReal.le_tsum (f := fun γ : lattice l => f (x + u - γ)) β
    · have hh := inv_anti₀ hr ((not_lt.mp h).trans (le_max_right d (torusNorm l (x + u))))
      exact (ENNReal.ofReal_le_ofReal (add_le_add le_rfl hh)).trans (le_self_add)
  let A := 1 / (4 * Real.pi * s) + 1 / Real.sqrt (Real.pi * s) + 1
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hsum : (∫⁻ u, p u * (∑' β : lattice l, f (x + u - β))) ≤ ENNReal.ofReal (V * r * A) := by
    have hm (β : lattice l) : Measurable (fun u => p u * f (x + u - β)) :=
      hp.mul (hf.comp ((measurable_const.add measurable_id).sub_const _))
    have hm' (β : lattice l) : Measurable (fun u => f u * p (x - u - β)) :=
      hf.mul (hp.comp ((measurable_const.sub measurable_id).sub_const _))
    simp_rw [← ENNReal.tsum_mul_left]
    rw [lintegral_tsum (fun β => (hm β).aemeasurable)]
    have he (β : lattice l) : (∫⁻ u, p u * f (x + u - β)) = ∫⁻ u, f u * p (x - u - β) := by
      conv_rhs => rw [← lintegral_add_right_eq_self _ (x - (β : Plane))]
      apply lintegral_congr
      intro u
      rw [show x - (u + (x - (β : Plane))) - β = -u by abel,
        show u + (x - (β : Plane)) = x + u - β by abel]
      have hpneg : p (-u) = p u := by simp only [p, heatKernel, norm_neg]
      rw [hpneg, mul_comm]
    simp_rw [he]
    rw [← lintegral_tsum (fun β => (hm' β).aemeasurable)]
    simp_rw [ENNReal.tsum_mul_left]
    calc
      _ ≤ ∫⁻ u, f u * ENNReal.ofReal A := by
        apply lintegral_mono
        intro u
        change f u * (∑' β : lattice l, p (x - u - β)) ≤ _
        have hh : (∑' β : lattice l, p (x - u - β)) =
            ENNReal.ofReal (periodize l (heatKernel (2 * s)) (x - u)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ =>
            resolvent_heatKernel_nonneg (by positivity) _)
            (resolvent_shifted_heat_bounds hl hs (x - u)).1).symm
        change _ ≤ f u * ENNReal.ofReal A
        rw [hh]
        have h := (resolvent_shifted_heat_bounds hl hs (x - u)).2
        gcongr
      _ ≤ _ := by
        rw [lintegral_mul_const _ hf, ENNReal.ofReal_mul (mul_nonneg hV hr.le)]
        have h := resolvent_weight_ball d r hr
        gcongr
  change _ ≤ ENNReal.ofReal ((2 + 3 * V) * (1 + s ^ (-(1 / 2) : ℝ)))
  calc
    _ ≤ ∫⁻ u, p u * ENNReal.ofReal (1 + r⁻¹) + p u * ∑' β : lattice l, f (x + u - β) := by
      apply lintegral_mono
      intro u
      change p u * ENNReal.ofReal (resolventWeight d l (x + u)) ≤
        p u * ENNReal.ofReal (1 + r⁻¹) + p u * ∑' β : lattice l, f (x + u - β)
      rw [← mul_add]
      exact mul_le_mul' le_rfl (hpt u)
    _ ≤ ENNReal.ofReal (1 + r⁻¹) + ENNReal.ofReal (V * r * A) := by
      rw [lintegral_add_left (hp.mul_const _), lintegral_mul_const _ hp]
      change (∫⁻ u, ENNReal.ofReal (heatKernel (2 * s) u)) * _ + _ ≤ _
      rw [resolvent_lintegral_heatKernel (by positivity : 0 < 2 * s), one_mul]
      exact add_le_add le_rfl hsum
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hsq : 0 < Real.sqrt s := by positivity
      have hsq₂ : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
      have hp₁ : 1 ≤ Real.pi := Real.pi_gt_three.le.trans' (by norm_num)
      have hp₂ : Real.sqrt s ≤ Real.sqrt (Real.pi * s) := by
        gcongr
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hp₁ hs.le
      have hAs : A ≤ s⁻¹ + (Real.sqrt s)⁻¹ + 1 := by
        have hπ : 1 ≤ 4 * Real.pi := by linarith
        have hinv := one_div_le_one_div_of_le hs (show s ≤ 4 * Real.pi * s by nlinarith)
        have hi₂ := one_div_le_one_div_of_le hsq hp₂
        dsimp only [A]
        rw [← one_div, ← one_div]
        linarith only [hinv, hi₂]
      have hr₂ : r ≤ Real.sqrt s := min_le_left _ _
      have hR : r * A ≤ (Real.sqrt s)⁻¹ + 2 := by
        calc
          _ ≤ r * (s⁻¹ + (Real.sqrt s)⁻¹ + 1) := by gcongr
          _ ≤ Real.sqrt s * s⁻¹ + 1 + 1 := by
            rw [mul_add, mul_add, mul_one]
            apply add_le_add (add_le_add ?_ ?_) hr₁
            · exact mul_le_mul_of_nonneg_right hr₂ (inv_nonneg.mpr hs.le)
            · rw [← mul_inv_cancel₀ hsq.ne']
              exact mul_le_mul_of_nonneg_right hr₂ (inv_nonneg.mpr hsq.le)
          _ = _ := by
            have he : Real.sqrt s * s⁻¹ = (Real.sqrt s)⁻¹ := by
              field_simp
              exact hsq₂
            rw [he]
            ring
      have hrr : r⁻¹ ≤ 1 + (Real.sqrt s)⁻¹ := by
        rcases le_total (Real.sqrt s) 1 with hh | hh
        · dsimp only [r]; rw [min_eq_left hh]; linarith
        · dsimp only [r]; rw [min_eq_right hh, inv_one]; exact le_add_of_nonneg_right (inv_nonneg.mpr hsq.le)
      rw [Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
      have hmul := mul_le_mul_of_nonneg_left hR hV
      nlinarith only [hrr, hmul, hV, mul_nonneg hV (inv_nonneg.mpr hsq.le),
        inv_nonneg.mpr hsq.le]

end KPZ
