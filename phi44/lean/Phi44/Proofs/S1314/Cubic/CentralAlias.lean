module

public import Phi44.Proofs.S7.Ref.PeriodicPrecision
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Small-momentum estimates for the central alias

The centered fine frequency is the coarse frequency divided by
the block width. Its scaled dispersion and normalized block
factor satisfy bounds uniform in that width, as used in line 4855.
-/

open Finset Real Complex

namespace Phi44.Proofs

private theorem abs_sin_add_le' (w : ℝ) : |Real.sin w + w| ≤ 2 * |w| := by
  exact (abs_add_le ..).trans (by linarith only [Real.abs_sin_le_abs (x := w)])

private theorem scaled_axis {s : ℕ} [NeZero s] (x : ℝ) :
    |4 * ((s : ℝ) * Real.sin (x / (2 * s))) ^ 2 - x ^ 2| ≤ x ^ 4 / 12 := by
  let w := x / (2 * (s : ℝ))
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos _)
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast NeZero.pos s
  have hw : (s : ℝ) * w = x / 2 := by dsimp [w]; field_simp
  have he : 4 * ((s : ℝ) * Real.sin w) ^ 2 - x ^ 2 =
      (4 * (s : ℝ) ^ 2) * ((Real.sin w - w) * (Real.sin w + w)) := by
    calc
      _ = 4 * ((s : ℝ) * Real.sin w) ^ 2 - 4 * ((s : ℝ) * w) ^ 2 := by rw [hw]; ring
      _ = _ := by ring
  change |4 * ((s : ℝ) * Real.sin w) ^ 2 - x ^ 2| ≤ _
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * (s : ℝ) ^ 2), abs_mul]
  have hsin : |Real.sin w - w| ≤ |w| ^ 3 / 6 := by rw [abs_sub_comm]; exact Real.abs_sub_sin_le w
  have ha := mul_le_mul hsin
    (abs_sin_add_le' w) (abs_nonneg _) (by positivity : 0 ≤ |w| ^ 3 / 6)
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 4 * (s : ℝ) ^ 2)).trans ?_
  have hcalc : 4 * (s : ℝ) ^ 2 * (|w| ^ 3 / 6 * (2 * |w|)) = x ^ 4 / (12 * (s : ℝ) ^ 2) := by
    dsimp [w]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (s : ℝ))]
    have h : |x| ^ 4 = x ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]
    calc
      _ = |x| ^ 4 / (12 * (s : ℝ) ^ 2) := by field_simp; ring
      _ = _ := by rw [h]
  rw [hcalc]
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
    (by nlinarith only [hs₁, sq_nonneg ((s : ℝ) - 1)])

/-- The real value of the central scaled symbol and its
uniform fourth-order error. -/
public theorem cubic_central_scaled_dispersion {s : ℕ} [NeZero s] (x : Fin 4 → ℝ) :
    let O : ℝ := ∑ j, 4 * ((s : ℝ) * Real.sin (x j / (2 * s))) ^ 2
    let W : ℝ := ∑ j, (x j) ^ 2
    complexScaledOmega s (fun j => (x j : ℂ)) 0 = (O : ℂ) ∧
    0 ≤ O ∧ O ≤ W ∧ |O - W| ≤ W ^ 2 / 12 := by
  intro O W
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos _)
  have hO (j : Fin 4) : 4 * ((s : ℝ) * Real.sin (x j / (2 * s))) ^ 2 ≤ (x j) ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := x j / (2 * s))) hs.le
    have hh' : |(s : ℝ) * Real.sin (x j / (2 * s))| ≤ |x j / 2| := by
      rw [abs_mul, abs_of_pos hs, ← show (s : ℝ) * (x j / (2 * s)) = x j / 2 by field_simp,
        abs_mul, abs_of_pos hs]
      exact hh
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hh' 2
    rw [sq_abs, sq_abs] at hsq
    linarith
  refine ⟨?_, sum_nonneg (fun _ _ => by positivity), sum_le_sum (fun j _ => hO j), ?_⟩
  · simp only [complexScaledOmega, complexAliasMomentum, Pi.zero_apply, Int.cast_zero, zero_mul,
      add_zero, O, ofReal_sum, ofReal_mul, ofReal_pow, ofReal_sin, ofReal_div, ofReal_natCast, ofReal_ofNat]
    exact sum_congr rfl fun j _ => by rw [div_div]
                                      congr 4
                                      ring
  · have hW (j : Fin 4) : (x j) ^ 2 ≤ W := single_le_sum (fun _ _ => sq_nonneg _) (mem_univ j)
    change |(∑ j, 4 * ((s : ℝ) * Real.sin (x j / (2 * s))) ^ 2) - ∑ j, (x j) ^ 2| ≤ _
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => scaled_axis (s := s) (x j)).trans ?_)
    calc
      _ ≤ ∑ j, (x j) ^ 2 * (W / 12) := by
        exact sum_le_sum fun j _ => by
          have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hW j) (by norm_num : (0 : ℝ) ≤ 12))
            (sq_nonneg (x j))
          convert h using 1; ring
      _ = _ := by rw [← sum_mul]; change W * (W / 12) = _; ring

private theorem axis_sine_error {s : ℕ} [NeZero s] (x : ℝ) :
    |(s : ℝ) * Real.sin (x / (2 * s)) - x / 2| ≤ |x| ^ 3 / 48 := by
  let w := x / (2 * (s : ℝ))
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos _)
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast NeZero.pos s
  have hw : (s : ℝ) * w = x / 2 := by dsimp [w]; field_simp
  change |(s : ℝ) * Real.sin w - x / 2| ≤ _
  rw [← hw, ← mul_sub, abs_mul, abs_of_pos hs]
  have hsin : |Real.sin w - w| ≤ |w| ^ 3 / 6 := by rw [abs_sub_comm]; exact Real.abs_sub_sin_le w
  have h := mul_le_mul_of_nonneg_left hsin hs.le
  refine h.trans ?_
  dsimp only [w]
  rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (s : ℝ))]
  calc
    _ = |x| ^ 3 / (48 * (s : ℝ) ^ 2) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by nlinarith only [hs₁, sq_nonneg ((s : ℝ) - 1)])

/-- The normalized real central factor is one at zero, with
quadratic error uniformly in the block width. -/
public theorem cubic_central_aliasFactor {s : ℕ} [NeZero s] {x : ℝ}
    (hx : |x| ≤ 1) : |aliasFactor s (x / s) - 1| ≤ x ^ 2 := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos _)
  by_cases hz : x = 0
  · simp [hz, aliasFactor]
  let A := (s : ℝ) * Real.sin (x / (2 * s))
  have hE : |A - x / 2| ≤ |x| ^ 3 / 48 := axis_sine_error x
  have hPow : |x| ^ 3 ≤ |x| := by
    simpa only [pow_one] using pow_le_pow_of_le_one (abs_nonneg x) hx (show 1 ≤ (3 : ℕ) by decide)
  have hA : |x| / 4 ≤ |A| := by
    have hh := norm_le_norm_sub_add (x / 2) A
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (x / 2), abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
    linarith only [hh, hE, hPow, abs_nonneg x]
  have hApos : 0 < |A| := (div_pos (abs_pos.mpr hz) (by norm_num)).trans_le hA
  have hsin : Real.sin (x / s / 2) ≠ 0 := by
    intro he
    have hf : x / (2 * (s : ℝ)) = x / s / 2 := by ring
    exact hApos.ne' (by simp [A, hf, he])
  rw [aliasFactor, ite_eq_right hsin]
  have hz' : A ≠ 0 := abs_ne_zero.mp hApos.ne'
  rw [show (s : ℝ) * (x / (s : ℝ)) / 2 = x / 2 by field_simp,
    show (s : ℝ) * Real.sin (x / (s : ℝ) / 2) = A by dsimp [A]; congr 2; ring]
  have hi : Real.sin (x / 2) / A - 1 = (Real.sin (x / 2) - A) / A := by field_simp
  rw [hi, abs_div]
  apply (div_le_iff₀ hApos).mpr
  have hh : |Real.sin (x / 2) - A| ≤ |x| ^ 3 / 24 := by
    have ht := Real.abs_sub_sin_le (x / 2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht
    exact (abs_sub_le (Real.sin (x / 2)) (x / 2) A).trans (by
      have h₁ : |Real.sin (x / 2) - x / 2| ≤ |x| ^ 3 / 48 := by
        rw [abs_sub_comm]
        convert ht using 1; ring
      have h₂ : |x / 2 - A| ≤ |x| ^ 3 / 48 := by rwa [abs_sub_comm]
      linarith only [h₁, h₂])
  refine hh.trans ((show |x| ^ 3 / 24 ≤ x ^ 2 * (|x| / 4) from ?_).trans (mul_le_mul_of_nonneg_left hA (sq_nonneg x)))
  have hp : |x| ^ 3 = x ^ 2 * |x| := by rw [pow_succ, sq_abs]
  rw [hp]
  nlinarith only [mul_nonneg (sq_nonneg x) (abs_nonneg x)]

end Phi44.Proofs
