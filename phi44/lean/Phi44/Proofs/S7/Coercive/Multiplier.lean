module

public import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7.Coercive.Scalar
import Mathlib.Tactic.Linarith

/-! # The logarithm of the multiplier in Lemma 7.6. -/

open Real

namespace Phi44.Proofs

variable {N : ℕ}

/-- The base of the power factor in line 959. -/
@[expose] public noncomputable def coerciveBase (b : ℕ) (o x : TorusSite N) : ℝ :=
  1 + b / (1 + torusDist x o)

/-- The exponent `ψ + ζ'ϑ` in line 990. -/
@[expose] public noncomputable def coerciveExponent (b : ℕ) (o : TorusSite N)
    (ψ : TorusField N) (s : ℝ) (x : TorusSite N) : ℝ :=
  ψ x + s * log (coerciveBase b o x)

public theorem coercive_base_ge_one (b : ℕ) (o x : TorusSite N) :
    1 ≤ coerciveBase b o x := by
  have := coercive_dist_nonneg x o
  exact le_add_of_nonneg_right (by positivity)

public theorem coercive_base_pos (b : ℕ) (o x : TorusSite N) :
    0 < coerciveBase b o x := zero_lt_one.trans_le (coercive_base_ge_one b o x)

public theorem coercive_exp_eq (b : ℕ) (o : TorusSite N) (ψ : TorusField N)
    (s : ℝ) (x : TorusSite N) :
    exp (coerciveExponent b o ψ s x) = exp (ψ x) * coerciveBase b o x ^ s := by
  rw [coerciveExponent, exp_add, rpow_def_of_pos (coercive_base_pos b o x), mul_comm s]

public theorem coercive_pair_cost [NeZero N] {b : ℕ} (hb : 0 < b) {c s : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (o : TorusSite N) (ψ : TorusField N)
    (hψ : ∀ x y, |ψ x - ψ y| ≤ c * torusDist x y / b) (x y : TorusSite N) :
    cosh (coerciveExponent b o ψ s x - coerciveExponent b o ψ s y) - 1 ≤
      exp (c / b * torusDist x y) * (1 + torusDist x y) ^ 5 *
        ((c / b) ^ 2 + s ^ 2 / (1 + torusDist x o) ^ 2) := by
  have hψ' : |ψ x - ψ y| ≤ c / b * torusDist x y := by simpa only [div_mul_eq_mul_div] using hψ x y
  have hd : |(1 + torusDist x o) - (1 + torusDist y o)| ≤ torusDist x y := by
    simpa only [add_sub_add_left_eq_sub] using coercive_dist_increment x y o
  have h := coercive_cost_far (by exact_mod_cast hb) hs hs1
    (le_add_of_nonneg_right (coercive_dist_nonneg x o))
    (le_add_of_nonneg_right (coercive_dist_nonneg y o)) hd hψ'
  convert h using 3
  unfold coerciveExponent coerciveBase
  ring

private theorem log_base_le (b : ℕ) (o x : TorusSite N) :
    log (coerciveBase b o x) ≤ log (1 + b) := by
  apply log_le_log (coercive_base_pos b o x)
  unfold coerciveBase
  apply add_le_add_right
  exact div_le_self (by positivity) (le_add_of_nonneg_right (coercive_dist_nonneg x o))

public theorem coercive_pair_cost_coarse {b : ℕ} {c s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (o : TorusSite N) (ψ : TorusField N)
    (hψ : ∀ x y, |ψ x - ψ y| ≤ c * torusDist x y / b) (x y : TorusSite N) :
    cosh (coerciveExponent b o ψ s x - coerciveExponent b o ψ s y) - 1 ≤
      (1 + b) * exp (c / b * torusDist x y) := by
  let L := coerciveExponent b o ψ s x - coerciveExponent b o ψ s y
  have hlog (z : TorusSite N) : 0 ≤ log (coerciveBase b o z) :=
    log_nonneg (coercive_base_ge_one b o z)
  have hl : |log (coerciveBase b o x) - log (coerciveBase b o y)| ≤ log (1 + b) := by
    rw [abs_sub_le_iff]
    exact ⟨by linarith only [log_base_le b o x, hlog y],
      by linarith only [log_base_le b o y, hlog x]⟩
  have hL : |L| ≤ c / b * torusDist x y + log (1 + b) := by
    change |(ψ x + s * log (coerciveBase b o x)) - (ψ y + s * log (coerciveBase b o y))| ≤ _
    rw [show (ψ x + s * log (coerciveBase b o x)) - (ψ y + s * log (coerciveBase b o y)) =
      (ψ x - ψ y) + s * (log (coerciveBase b o x) - log (coerciveBase b o y)) by ring]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · simpa only [div_mul_eq_mul_div] using hψ x y
    · rw [abs_mul, abs_of_nonneg hs]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans hl
  have hcosh : cosh L ≤ exp |L| := by
    rw [← cosh_abs, cosh_eq]
    have := exp_le_exp.mpr (show -|L| ≤ |L| by linarith [abs_nonneg L])
    linarith only [this]
  calc
    cosh L - 1 ≤ exp |L| := by linarith only [hcosh]
    _ ≤ exp (c / b * torusDist x y + log (1 + b)) := exp_le_exp.mpr hL
    _ = _ := by rw [exp_add, exp_log (by positivity), mul_comm]

end Phi44.Proofs
