module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Local approximation of a logarithmic mass

The restricted mass keeps a fraction `1 - u`
of the full mass. Truncating its centred logarithm bounds the squared error
in terms of the lost fraction and the fourth moment of the full logarithm.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

public noncomputable def clippedLog (L m : ℝ) : ℝ :=
  Real.log (min (Real.exp L) (max (Real.exp (-L)) m))

private theorem clippedLog_bounds {L : ℝ} (hL : 0 ≤ L) (m : ℝ) : |clippedLog L m| ≤ L := by
  have hh : Real.exp (-L) ≤ min (Real.exp L) (max (Real.exp (-L)) m) :=
    le_min (Real.exp_le_exp.mpr (by linarith)) (le_max_left _ _)
  have hp := (Real.exp_pos _).trans_le hh
  unfold clippedLog
  exact abs_le.mpr ⟨by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hh,
    by simpa only [Real.log_exp] using Real.log_le_log hp (min_le_left _ _)⟩

private theorem clippedLog_exp (L a : ℝ) :
    clippedLog L (Real.exp a) = min L (max (-L) a) := by
  unfold clippedLog
  rw [← Real.exp_monotone.map_max, ← Real.exp_monotone.map_min, Real.log_exp]

private theorem clip_lipschitz (L a b : ℝ) :
    |min L (max (-L) a) - min L (max (-L) b)| ≤ |a - b| := by
  have h₁ := abs_min_sub_min_le_max L (max (-L) a) L (max (-L) b)
  have h₂ := abs_max_sub_max_le_max (-L) a (-L) b
  simp only [sub_self, abs_zero, max_eq_right (abs_nonneg (_ : ℝ))] at h₁ h₂
  exact h₁.trans h₂

private theorem clip_error {L : ℝ} (hL : 0 < L) (a : ℝ) :
    |a - min L (max (-L) a)| ≤ a ^ 2 / L := by
  by_cases hu : L ≤ a
  · rw [max_eq_right (by linarith), min_eq_left hu, abs_of_nonneg (sub_nonneg.mpr hu)]
    apply (le_div_iff₀ hL).2
    nlinarith only [mul_nonneg hL.le (sub_nonneg.mpr hu), sq_nonneg (a - L), sq_nonneg L]
  by_cases hl : a ≤ -L
  · rw [max_eq_left hl, min_eq_right (by linarith), abs_of_nonpos (by linarith)]
    apply (le_div_iff₀ hL).2
    nlinarith only [mul_nonneg hL.le (sub_nonneg.mpr hl), sq_nonneg (a + L), sq_nonneg L]
  · rw [max_eq_right (le_of_not_ge hl), min_eq_right (le_of_not_ge hu), sub_self, abs_zero]
    positivity

private theorem sq_clippedLog_error {L a u : ℝ} (hL : 0 < L) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (a - clippedLog L (Real.exp a * (1 - u))) ^ 2 ≤
      2 * a ^ 4 / L ^ 2 + 8 * (1 + L ^ 2) * u := by
  by_cases hb : u ≤ 1 / 2
  · have hp : 0 < 1 - u := by linarith
    have hlog : |Real.log (1 - u)| ≤ 2 * u := by
      rw [abs_of_nonpos (Real.log_nonpos hp.le (by linarith)), ← Real.log_inv]
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
      apply h.trans
      rw [sub_le_iff_le_add, ← one_div, div_le_iff₀ hp]
      nlinarith only [mul_nonneg hu (show 0 ≤ 1 - 2 * u by linarith)]
    have hclip := clip_lipschitz L a (a + Real.log (1 - u))
    rw [show a - (a + Real.log (1 - u)) = -Real.log (1 - u) by ring, abs_neg] at hclip
    have hle : |a - clippedLog L (Real.exp a * (1 - u))| ≤ a ^ 2 / L + 2 * u := by
      rw [← Real.exp_log hp, ← Real.exp_add, clippedLog_exp]
      exact (abs_sub_le a (min L (max (-L) a)) _).trans
        (add_le_add (clip_error hL _) (hclip.trans hlog))
    have ha := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rw [sq_abs] at ha
    have hu₂ : u ^ 2 ≤ u := by nlinarith only [mul_nonneg hu (sub_nonneg.mpr hu')]
    calc
      _ ≤ 2 * (a ^ 2 / L) ^ 2 + 8 * u ^ 2 :=
        ha.trans (by nlinarith only [sq_nonneg (a ^ 2 / L - 2 * u)])
      _ = 2 * a ^ 4 / L ^ 2 + 8 * u ^ 2 := by ring
      _ ≤ 2 * a ^ 4 / L ^ 2 + 8 * (1 + L ^ 2) * u := by
        have haux := mul_nonneg (sq_nonneg L) hu
        linarith only [hu₂, show 0 ≤ L ^ 2 * u from haux]
  · let c := clippedLog L (Real.exp a * (1 - u))
    have hc := pow_le_pow_left₀ (abs_nonneg c) (clippedLog_bounds hL.le _) 2
    rw [sq_abs] at hc
    have hA : a ^ 2 ≤ a ^ 4 / L ^ 2 + L ^ 2 := by
      rw [← sub_le_iff_le_add, le_div_iff₀ (sq_pos_of_pos hL)]
      nlinarith only [sq_nonneg (a ^ 2 - L ^ 2), mul_nonneg (sq_nonneg a) (sq_nonneg L)]
    have hb' : (1 / 2 : ℝ) ≤ u := le_of_lt (lt_of_not_ge hb)
    change (a - c) ^ 2 ≤ _
    calc
      _ ≤ 2 * (a ^ 2 + c ^ 2) := by nlinarith only [sq_nonneg (a + c)]
      _ ≤ 2 * (a ^ 4 / L ^ 2 + L ^ 2 + L ^ 2) := by linarith only [hA, hc]
      _ = 2 * a ^ 4 / L ^ 2 + 4 * L ^ 2 := by ring
      _ ≤ _ := by
        apply add_le_add_right
        calc
          _ = 8 * (L ^ 2 * (1 / 2)) := by ring
          _ ≤ 8 * (L ^ 2 * u) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb' (sq_nonneg L)) (by norm_num)
          _ ≤ _ := by
            rw [mul_assoc, add_mul, one_mul]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hu) (by norm_num)

public theorem measurable_clippedLog {E : Type} [MeasurableSpace E] {f : E → ℝ}
    (hf : Measurable f) (L : ℝ) : Measurable (fun x => clippedLog L (f x)) :=
  Real.measurable_log.comp (measurable_const.min (measurable_const.max hf))

public theorem norm_clippedLog_le {L : ℝ} (hL : 0 ≤ L) (m : ℝ) : ‖clippedLog L m‖ ≤ L :=
  clippedLog_bounds hL m

public theorem integral_sq_clippedLog_error {E : Type} [MeasurableSpace E] {Q : Measure E}
    [IsProbabilityMeasure Q] {a u f : E → ℝ} {L : ℝ} (hL : 0 < L)
    (ha : MemLp a 4 Q) (hu : Integrable u Q)
    (hf : MemLp f 2 Q) (he : ∀ᵐ q ∂Q, 0 ≤ u q ∧ u q ≤ 1 ∧
      f q = clippedLog L (Real.exp (a q) * (1 - u q))) :
    (∫ q, (a q - f q) ^ 2 ∂Q) ≤
      (2 / L ^ 2) * (∫ q, a q ^ 4 ∂Q) + (8 * (1 + L ^ 2)) * (∫ q, u q ∂Q) := by
  have h2 := ha.mono_exponent (by norm_num : (2 : ENNReal) ≤ 4)
  have h4 : Integrable (fun q => a q ^ 4) Q := by
    have hh := ha.integrable_norm_rpow'
    change Integrable (fun q => ‖a q‖ ^ (4 : ENNReal).toReal) Q at hh
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs] at hh
    convert hh using 1
    ext q
    change a q ^ (4 : ℕ) = |a q| ^ (4 : ℝ)
    rw [← Real.rpow_natCast _ (4 : ℕ)]
    norm_num
    exact (Even.pow_abs (by decide : Even (4 : ℕ)) (a q)).symm
  have hi := (memLp_two_iff_integrable_sq (h2.sub hf).aestronglyMeasurable).1 (h2.sub hf)
  calc
    _ ≤ ∫ q, (2 / L ^ 2) * a q ^ 4 + (8 * (1 + L ^ 2)) * u q ∂Q := by
      refine integral_mono_ae hi ((h4.const_mul _).add (hu.const_mul _)) ?_
      filter_upwards [he] with q hq
      have hh := sq_clippedLog_error (a := a q) hL hq.1 hq.2.1
      rw [← hq.2.2] at hh
      exact hh.trans_eq (by ring)
    _ = _ := by
      rw [integral_add (h4.const_mul _) (hu.const_mul _), integral_const_mul, integral_const_mul]

end KPZ
