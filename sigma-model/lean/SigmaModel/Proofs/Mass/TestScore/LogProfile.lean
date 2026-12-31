module

public import SigmaModel.Defs.Mass.Angles
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Scalar logarithmic increments for L6300 and L6313–L6317. -/

public section

namespace SigmaModel.MassTestScore

private theorem log_increment {a b d : ℝ} (hd : 0 < d) (ha : d ≤ a) (hb : d ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / d := by
  have ha' := hd.trans_le ha
  have hb' := hd.trans_le hb
  have haux (x y : ℝ) (hx : d ≤ x) (hy : d ≤ y) (hxy : y ≤ x) :
      Real.log x - Real.log y ≤ (x-y)/d := by
    have hx' := hd.trans_le hx
    have hy' := hd.trans_le hy
    rw [← Real.log_div hx'.ne' hy'.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hx' hy')).trans ?_
    rw [show x / y - 1 = (x-y)/y by field_simp]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hd hy
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log ha' h)),
      abs_of_nonpos (sub_nonpos.mpr h), neg_sub, neg_sub]
    exact haux b a hb ha h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb' h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact haux a b ha hb h

private theorem log_profile_clamp {ell M r : ℝ} (he : 0 < ell) (hM : 8 * ell < M) :
    massLogProfile ell M r =
      Real.log (M / (4 * max (2 * ell) (min (M / 4) r))) /
        Real.log (M / (8 * ell)) := by
  have hD : 0 < Real.log (M / (8*ell)) := Real.log_pos
    ((lt_div_iff₀ (by positivity)).2 (by linarith))
  unfold massLogProfile
  split
  · rename_i h
    rw [max_eq_left ((min_le_right _ _).trans h)]
    rw [show 4 * (2*ell) = 8*ell by ring, div_self hD.ne']
  · rename_i h
    split
    · rename_i hr
      rw [min_eq_left hr, max_eq_right (by linarith)]
      rw [show 4*(M/4) = M by ring, div_self (by linarith : M ≠ 0)]
      simp
    · rename_i hr
      rw [min_eq_right (le_of_lt (lt_of_not_ge hr)), max_eq_right (le_of_lt (lt_of_not_ge h))]

/-- The logarithmic ramp is Lipschitz with the inverse of any common lower
bound for its clipped radii. -/
theorem log_profile_increment {ell M r s d : ℝ}
    (he : 0 < ell) (hM : 8 * ell < M) (hd : 0 < d)
    (hr : d ≤ max (2 * ell) (min (M/4) r))
    (hs : d ≤ max (2 * ell) (min (M/4) s)) :
    |massLogProfile ell M r - massLogProfile ell M s| ≤
      |r-s| / (d * Real.log (M / (8 * ell))) := by
  let a := max (2 * ell) (min (M/4) r)
  let b := max (2 * ell) (min (M/4) s)
  have hD : 0 < Real.log (M / (8*ell)) := Real.log_pos
    ((lt_div_iff₀ (by positivity)).2 (by linarith))
  have hM' : 0 < M := by linarith
  have ha : 0 < a := hd.trans_le hr
  have hb : 0 < b := hd.trans_le hs
  rw [log_profile_clamp he hM, log_profile_clamp he hM]
  change |Real.log (M/(4*a)) / _ - Real.log (M/(4*b)) / _| ≤ _
  rw [← sub_div, abs_div, abs_of_pos hD, Real.log_div hM'.ne' (by positivity),
    Real.log_div hM'.ne' (by positivity), Real.log_mul (by norm_num) ha.ne',
    Real.log_mul (by norm_num) hb.ne']
  rw [show Real.log M - (Real.log 4 + Real.log a) -
    (Real.log M - (Real.log 4 + Real.log b)) = Real.log b - Real.log a by ring]
  rw [show |r-s| / (d * Real.log (M/(8*ell))) =
    (|r-s| / d) / Real.log (M/(8*ell)) by ring]
  apply div_le_div_of_nonneg_right _ hD.le
  refine (log_increment hd hs hr).trans (div_le_div_of_nonneg_right ?_ hd.le)
  rw [abs_sub_comm b a]
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  simp only [sub_self, abs_zero, max_eq_right (abs_nonneg (min (M/4) r - min (M/4) s))]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp

end SigmaModel.MassTestScore
