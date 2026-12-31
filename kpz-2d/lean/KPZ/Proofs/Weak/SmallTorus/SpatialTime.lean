module

public import KPZ.Proofs.Sec08.Resolvent.Weight
public import KPZ.Defs.Mollifier
public import KPZ.Proofs.Sec08.Resolvent.SpatialTime
import KPZ.Proofs.Sec08.Resolvent.Convolution
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Sec08.Resolvent.OffDiagonalTime
import Mathlib.Analysis.Real.Pi.Bounds
import KPZ.Proofs.Weak.SmallTorus.HeatBounds
import KPZ.Proofs.Weak.SmallTorus.Convolution

/-!
# The integrated heat average for different pairs

Copy of `lean/KPZ/Proofs/Sec08/Resolvent/SpatialTime.lean` (original paper)
for tori of side `1 ≤ l` in place of `4 ≤ l`, in the namespace `KPZ.SmallTorus` under the
same names, for paper 1, Lemma A.4 (`l.de.pairs`). The
hypothesis on `l` enters only through `KPZ.SmallTorus.resolvent_shifted_heat_bounds`
(`Proofs/Weak/SmallTorus/HeatBounds.lean`), which has the same conclusion for `1 ≤ l`.

Away from the support radius we use the Gaussian spatial decay. Near that
radius the cutoff bound on the density gives the same reciprocal-distance
weight, with its denominator bounded below by (d).
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SmallTorus

private theorem resolvent_heatEnvelope {s : ℝ} (hs : 0 < s) :
    1 / (4 * Real.pi * s) + 1 / Real.sqrt (Real.pi * s) + 1 ≤ s⁻¹ + s ^ (-(1 / 2) : ℝ) + 1 := by
  have hp : (1 : ℝ) ≤ Real.pi := (by norm_num : (1 : ℝ) ≤ 3).trans Real.pi_gt_three.le
  have h₁ : s ≤ 4 * Real.pi * s := by nlinarith
  have h₂ : Real.sqrt s ≤ Real.sqrt (Real.pi * s) := by
    gcongr
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hp hs.le
  rw [Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow, ← one_div s, ← one_div (Real.sqrt s)]
  exact add_le_add (add_le_add (one_div_le_one_div_of_le hs h₁)
    (one_div_le_one_div_of_le (by positivity) h₂)) le_rfl

private theorem resolvent_heatEnvelope_small {s : ℝ} (hs : 0 < s) (h₁ : s ≤ 1) :
    1 / (4 * Real.pi * s) + 1 / Real.sqrt (Real.pi * s) + 1 ≤ 3 * s⁻¹ := by
  have hp : s ^ (-(1 / 2) : ℝ) ≤ s⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hs h₁ (by norm_num)
  have he := (one_le_inv₀ hs).mpr h₁
  linarith only [resolvent_heatEnvelope hs, hp, he]

private theorem resolvent_heatEnvelope_large {s : ℝ} (h₁ : 1 ≤ s) :
    1 / (4 * Real.pi * s) + 1 / Real.sqrt (Real.pi * s) + 1 ≤ 3 := by
  have hs : 0 < s := by linarith
  have hp := Real.rpow_le_one_of_one_le_of_nonpos h₁ (by norm_num : (-(1 / 2) : ℝ) ≤ 0)
  have he := inv_le_one_of_one_le₀ h₁
  linarith only [resolvent_heatEnvelope hs, hp, he]

private theorem resolventHeatAverage_far (η : Mollifier) {l : ℝ≥0∞} (hl : 1 ≤ l)
    {d s : ℝ} (hd : 0 < d) (hs : 0 < s) (hs₁ : s ≤ 1) {x : Plane}
    (hx : d / 2 ≤ torusNorm l x) :
    resolventHeatAverage η d l s x ≤
      ENNReal.ofReal (6 * s⁻¹ * Real.exp (-(torusNorm l x / 2) ^ 2 / (8 * s))) := by
  let c := 6 * s⁻¹ * Real.exp (-(torusNorm l x / 2) ^ 2 / (8 * s))
  unfold resolventHeatAverage
  rw [resolvent_periodized_convolution η hl hd hs]
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (rescale d η.autocorr y) * ENNReal.ofReal c := by
      apply lintegral_mono
      intro y
      change ENNReal.ofReal (rescale d η.autocorr y) *
        ENNReal.ofReal (periodize l (heatKernel (2 * s)) (x - y)) ≤
        ENNReal.ofReal (rescale d η.autocorr y) * ENNReal.ofReal c
      by_cases hy : d / 4 < ‖y‖
      · rw [resolvent_rescale_autocorr_vanishes η hd hy, ENNReal.ofReal_zero, zero_mul, zero_mul]
      have hdist : torusNorm l x / 2 ≤ torusNorm l (x - y) := by
        have h := Metric.infDist_le_infDist_add_dist (x := x) (y := x - y) (s := lattice l)
        rw [dist_eq_norm, sub_sub_cancel] at h
        change torusNorm l x ≤ torusNorm l (x - y) + ‖y‖ at h
        linarith only [h, hx, not_lt.mp hy]
      have h := resolvent_periodize_heat_decay hl hs (x - y)
      have h' := (resolvent_shifted_heat_bounds hl (by positivity : 0 < 2 * s) (x - y)).2
      have hb₁ : 1 / (4 * Real.pi * (2 * s)) + 1 / Real.sqrt (Real.pi * (2 * s)) + 1 ≤
          1 / (4 * Real.pi * s) + 1 / Real.sqrt (Real.pi * s) + 1 := by
        have hm : s ≤ 2 * s := by linarith
        gcongr
      have hb : periodize l (heatKernel (2 * (2 * s))) (x - y) ≤ 3 * s⁻¹ :=
        h'.trans (hb₁.trans (resolvent_heatEnvelope_small hs hs₁))
      have hc : periodize l (heatKernel (2 * s)) (x - y) ≤ c := by
        refine h.trans ?_
        have hnon : 0 ≤ torusNorm l x / 2 := by linarith
        calc
          _ ≤ 2 * Real.exp (-(torusNorm l x / 2) ^ 2 / (8 * s)) * (3 * s⁻¹) := by
            gcongr
            exact tsum_nonneg fun _ => resolvent_heatKernel_nonneg (by positivity) _
          _ = c := by dsimp only [c]; ring
      gcongr
    _ = _ := by
      rw [lintegral_mul_const _ (resolvent_continuous_rescale_autocorr η d).measurable.ennreal_ofReal,
        resolvent_lintegral_rescale_autocorr η hd, one_mul]

public theorem resolventHeatAverage_weight (η : Mollifier) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℝ}, 0 < d → ∀ {l : ℝ≥0∞}, 1 ≤ l →
      ENNReal.ofReal d ≤ l → ∀ x : Plane,
      (∫⁻ s in Ioi 0, ENNReal.ofReal (Real.exp (-s) * (1 + s ^ (-(1 / 2) : ℝ))) *
        resolventHeatAverage η d l s x) ≤ ENNReal.ofReal (C * resolventWeight d l x) := by
  let D := η.autocorr 0
  have hD : 0 ≤ D := by
    simpa only [rescale, one_pow, inv_one, one_smul, one_mul] using
      resolvent_rescale_autocorr_nonneg η (d := 1) 0
  let A := max 12 (2 * D)
  have hA : 0 ≤ A := (by norm_num : (0 : ℝ) ≤ 12).trans (le_max_left _ _)
  let C := 128 * A + 6
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro d hd l hl hdl x
  let f : ℝ → ℝ≥0∞ := fun s =>
    ENNReal.ofReal (Real.exp (-s) * (1 + s ^ (-(1 / 2) : ℝ))) * resolventHeatAverage η d l s x
  have hprofile (s : ℝ) (hs : 0 < s) : 0 ≤ s ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hs.le _
  have hsmall (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      Real.exp (-s) * (1 + s ^ (-(1 / 2) : ℝ)) ≤ 2 * s ^ (-(1 / 2) : ℝ) := by
    have he : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le)
    have hp : 1 ≤ s ^ (-(1 / 2) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      hs.1 hs.2.le (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right he
      (show 0 ≤ 1 + s ^ (-(1 / 2) : ℝ) by linarith only [hprofile s hs.1]), hp]
  have hpow (s : ℝ) (hs : 0 < s) : s ^ (-(1 / 2) : ℝ) * s⁻¹ = s ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hs]
    norm_num
  have hbig (s : ℝ) (hs : 1 < s) : f s ≤ ENNReal.ofReal (6 * Real.exp (-s)) := by
    have hpos : 0 < s := by linarith
    have hB := (resolvent_periodized_convolution_le η hl hd hpos hdl x).trans
      (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (resolvent_heatEnvelope_large hs.le)))
    have hp := Real.rpow_le_one_of_one_le_of_nonpos hs.le (by norm_num : (-(1 / 2) : ℝ) ≤ 0)
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-s) * (1 + s ^ (-(1 / 2) : ℝ))) * ENNReal.ofReal 3 := by
        exact mul_le_mul' le_rfl hB
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by have := hprofile s hpos; positivity)]
        apply ENNReal.ofReal_le_ofReal
        nlinarith only [mul_le_mul_of_nonneg_left hp (Real.exp_pos (-s)).le]
  change (∫⁻ s in Ioi 0, f s) ≤ _
  by_cases hx : d / 2 ≤ torusNorm l x
  · have hr : 0 < torusNorm l x / 2 := by linarith
    have hsBound (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : f s ≤ ENNReal.ofReal
        (A * s ^ (-(3 / 2) : ℝ) * Real.exp (-(torusNorm l x / 2) ^ 2 / (8 * s))) := by
      let g := Real.exp (-(torusNorm l x / 2) ^ 2 / (8 * s))
      calc
        _ ≤ ENNReal.ofReal (2 * s ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (6 * s⁻¹ * g) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (hsmall s hs))
            (resolventHeatAverage_far η hl hd hs.1 hs.2.le hx)
        _ ≤ _ := by
          have hp := hprofile s hs.1
          rw [← ENNReal.ofReal_mul (show 0 ≤ 2 * s ^ (-(1 / 2) : ℝ) by positivity)]
          apply ENNReal.ofReal_le_ofReal
          calc
            _ = 12 * (s ^ (-(1 / 2) : ℝ) * s⁻¹) * g := by ring
            _ ≤ _ := by
              rw [hpow s hs.1]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left 12 (2 * D)) (Real.rpow_nonneg hs.1.le _))
                (Real.exp_pos _).le
    have ht := resolvent_offTime_gaussian hr hA (by norm_num : (0 : ℝ) ≤ 6) hsBound hbig
    refine ht.trans (ENNReal.ofReal_le_ofReal ?_)
    have hx₀ : 0 < torusNorm l x := by linarith
    have hm : max d (torusNorm l x) ≤ 2 * torusNorm l x := max_le (by linarith) (by linarith)
    have hinv := inv_anti₀ (lt_max_of_lt_left hd) hm
    have hf : (torusNorm l x / 2)⁻¹ ≤ 4 * (max d (torusNorm l x))⁻¹ := by
      rw [mul_inv_rev, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num] at hinv
      rw [inv_div, div_eq_mul_inv]
      nlinarith only [hinv]
    rw [resolventWeight, div_eq_mul_inv]
    dsimp only [C]
    have hn : 0 ≤ (max d (torusNorm l x))⁻¹ := inv_nonneg.mpr (hd.le.trans (le_max_left _ _))
    nlinarith only [mul_le_mul_of_nonneg_left hf (show 0 ≤ 32 * A by positivity), hA, hn]
  · have hs₁ (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
        f s ≤ ENNReal.ofReal (A * s ^ (-(3 / 2) : ℝ)) := by
      have hB := (resolvent_periodized_convolution_le η hl hd hs.1 hdl x).trans
        (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (resolvent_heatEnvelope_small hs.1 hs.2.le)))
      calc
        _ ≤ ENNReal.ofReal (2 * s ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (3 * s⁻¹) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (hsmall s hs)) hB
        _ ≤ _ := by
          have hp := hprofile s hs.1
          rw [← ENNReal.ofReal_mul (show 0 ≤ 2 * s ^ (-(1 / 2) : ℝ) by positivity)]
          apply ENNReal.ofReal_le_ofReal
          calc
            _ = 6 * (s ^ (-(1 / 2) : ℝ) * s⁻¹) := by ring
            _ ≤ _ := by
              rw [hpow s hs.1]
              exact mul_le_mul_of_nonneg_right ((by norm_num : (6 : ℝ) ≤ 12).trans (le_max_left _ _))
                (Real.rpow_nonneg hs.1.le _)
    have hs₂ (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
        f s ≤ ENNReal.ofReal (A / d ^ 2 * s ^ (-(1 / 2) : ℝ)) := by
      have hB := (resolvent_periodized_convolution_le η hl hd hs.1 hdl x).trans
        (ENNReal.ofReal_le_ofReal (min_le_left _ _))
      have hd' : rescale d η.autocorr 0 = D / d ^ 2 := by simp only [rescale, smul_zero, D]; ring
      rw [hd'] at hB
      calc
        _ ≤ ENNReal.ofReal (2 * s ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (D / d ^ 2) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (hsmall s hs)) hB
        _ ≤ _ := by
          have hp := hprofile s hs.1
          rw [← ENNReal.ofReal_mul (show 0 ≤ 2 * s ^ (-(1 / 2) : ℝ) by positivity)]
          apply ENNReal.ofReal_le_ofReal
          calc
            _ = 2 * D / d ^ 2 * s ^ (-(1 / 2) : ℝ) := by ring
            _ ≤ _ := by gcongr; exact le_max_right _ _
    refine (resolvent_offTime_cutoff hd hA (by norm_num : (0 : ℝ) ≤ 6) hs₁ hs₂ hbig).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hx' : torusNorm l x ≤ d := by linarith [not_le.mp hx]
    rw [resolventWeight, max_eq_left hx', div_eq_mul_inv]
    dsimp only [C]
    nlinarith only [hA, inv_nonneg.mpr hd.le, mul_nonneg hA (inv_nonneg.mpr hd.le)]

end KPZ.SmallTorus
