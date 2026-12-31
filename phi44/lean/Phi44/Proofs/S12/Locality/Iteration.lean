module

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iteration of the squared tail estimate of Lemma 12.5

The iteration at paper line 4202 starts at distance at least one step.
For smaller initial distances, monotonicity costs at most one extra step.
-/

open scoped ENNReal

namespace Phi44.Proofs

/-- A factor of (1/4) per step yields exponential decay of the squared tail,
including the initial interval in which the step estimate is unavailable. -/
public theorem locality_tail_iteration (F : ℝ → ℝ≥0∞) (hF : Antitone F)
    {B R H : ℝ} (hB : 0 < B) (hR : 0 < R) (hH : 0 < H) (hHR : H ≤ B * R)
    (step : ∀ t ≥ H, F (t + H) ≤ ENNReal.ofReal (1 / 4) * F t)
    {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d') :
    F (d + d') ≤ ENNReal.ofReal ((4 * Real.exp (-(Real.log 4 / (2 * B)) * d' / R)) ^ 2) * F d := by
  let n : ℕ := ⌊d' / H - 1⌋₊
  let s := d + H
  have hs : H ≤ s := by dsimp [s]; linarith only [hd]
  have hiter (m : ℕ) :
      F (s + m * H) ≤ ENNReal.ofReal (Real.exp (-Real.log 4 * (m : ℝ))) * F s := by
    induction m with
    | zero => simp
    | succ m hm =>
      have ht : H ≤ s + (m : ℝ) * H :=
        hs.trans (le_add_of_nonneg_right (by positivity))
      have ht' : s + (↑(m + 1) : ℝ) * H = s + (m : ℝ) * H + H := by push_cast; ring
      have he : Real.exp (-Real.log 4 * (↑(m + 1) : ℝ)) =
          (1 / 4) * Real.exp (-Real.log 4 * (m : ℝ)) := by
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add, Real.exp_neg,
          Real.exp_log (by norm_num : (0 : ℝ) < 4), one_div]
        ac_rfl
      rw [ht', he, ENNReal.ofReal_mul (by positivity), mul_assoc]
      exact (step _ ht).trans (mul_le_mul_right hm _)
  have heq : (4 * Real.exp (-(Real.log 4 / (2 * B)) * d' / R)) ^ 2 =
      Real.exp (Real.log 4 * (2 - d' / (B * R))) := by
    have hexp : Real.log 4 * (2 - d' / (B * R)) =
        (Real.log 4 + -(Real.log 4 / (2 * B)) * d' / R) +
        (Real.log 4 + -(Real.log 4 / (2 * B)) * d' / R) := by
      field_simp
      ring
    rw [hexp, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4),
      sq]
  have hratio : d' / (B * R) ≤ d' / H :=
    div_le_div_of_nonneg_left hd' hH hHR
  have hlog : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  rw [heq]
  by_cases hshort : d' < H
  · have hsmall : d' / H < 1 := (div_lt_one hH).mpr hshort
    have hcoef : 1 ≤ Real.exp (Real.log 4 * (2 - d' / (B * R))) :=
      Real.one_le_exp_iff.mpr (mul_nonneg hlog (by linarith only [hratio, hsmall]))
    calc
      F (d + d') ≤ F d := hF (le_add_of_nonneg_right hd')
      _ = 1 * F d := (one_mul _).symm
      _ ≤ _ := mul_le_mul_left (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hcoef) _
  · have hn : (n : ℝ) ≤ d' / H - 1 :=
      Nat.floor_le (sub_nonneg.mpr ((one_le_div hH).mpr (le_of_not_gt hshort)))
    have hdH : s + (n : ℝ) * H ≤ d + d' := by
      have hn' := (le_div_iff₀ hH).mp (show (n : ℝ) + 1 ≤ d' / H by linarith only [hn])
      dsimp [s]
      linarith only [hn']
    have hfloor : d' / H - 1 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hexp : -Real.log 4 * n ≤ Real.log 4 * (2 - d' / (B * R)) := by
      rw [neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith only [hfloor, hratio]) hlog
    exact (hF hdH).trans ((hiter n).trans (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp)) (hF (by dsimp [s]; linarith only [hH]))))

end Phi44.Proofs
