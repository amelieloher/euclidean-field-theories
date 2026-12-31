module

public import Phi44.Defs.S7b.LocalFactor
public import Phi44.Proofs.S7.Coercive.Geometry

/-! Extracting a summable envelope about one coarse site of a connected block
(paper line 3523). -/

open Finset Real

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {k : ℕ}

/-- An envelope with a list of coarse indices has a one-site growth factor.
A second selected index supplies a summable distance factor. -/
public theorem chains_block_envelope {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (ys : Fin k → TorusSite N) (i j : Fin k) (p : TorusField N) :
    envGrowth R 1 ys p ≤
      coerciveExpMass (r / 4) * exp (-(r / 4) * torusDist (ys i) (ys j)) *
        ∑ u, exp (-(r / 4) * torusDist (ys i) u) * exp |p u| := by
  let s := r / 4
  let x := ys i
  let y := ys j
  have hs : 0 < s := by dsimp [s]; positivity
  have hdist (v u : TorusSite N) :
      s * (torusDist v x + torusDist x y + torusDist x u) ≤
        R * (∑ ℓ, torusDist v (ys ℓ)) + R * torusDist v u := by
    have hh (ℓ : Fin k) : torusDist v (ys ℓ) ≤ ∑ t, torusDist v (ys t) :=
      single_le_sum (f := fun t => torusDist v (ys t)) (fun _ _ => coercive_dist_nonneg _ _) (mem_univ ℓ)
    have hxy : torusDist x y ≤ torusDist v x + torusDist v y := by
      simpa only [torusDist_comm x v] using coercive_dist_triangle x v y
    have hxu : torusDist x u ≤ torusDist v x + torusDist v u := by
      simpa only [torusDist_comm x v] using coercive_dist_triangle x v u
    calc
      _ ≤ s * (4 * (∑ ℓ, torusDist v (ys ℓ)) + torusDist v u) := by
        apply mul_le_mul_of_nonneg_left _ hs.le
        linarith only [hxy, hxu, hh i, hh j]
      _ = r * (∑ ℓ, torusDist v (ys ℓ)) + s * torusDist v u := by dsimp [s]; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hR (sum_nonneg fun _ _ => coercive_dist_nonneg _ _))
        (mul_le_mul_of_nonneg_right (by dsimp [s]; linarith only [hr, hR]) (coercive_dist_nonneg _ _))
  unfold envGrowth
  simp only [Pi.one_apply, one_mul]
  change _ ≤ coerciveExpMass s * exp (-s * torusDist x y) *
    ∑ u, exp (-s * torusDist x u) * exp |p u|
  calc
    _ = ∑ v, ∑ u, exp (-R * ∑ ℓ, torusDist v (ys ℓ)) *
        exp (-R * torusDist v u + |p u|) := sum_congr rfl fun _ _ => mul_sum _ _ _
    _ ≤ ∑ v, ∑ u, exp (-s * torusDist v x) * (exp (-s * torusDist x y) *
        (exp (-s * torusDist x u) * exp |p u|)) := by
      refine sum_le_sum fun v _ => sum_le_sum fun u _ => ?_
      simp only [← exp_add]
      apply exp_le_exp.mpr
      linarith only [hdist v u]
    _ = (∑ v, exp (-s * torusDist v x)) * exp (-s * torusDist x y) *
        ∑ u, exp (-s * torusDist x u) * exp |p u| := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (exp_nonneg _))
        (sum_nonneg fun u _ => mul_nonneg (exp_nonneg _) (exp_nonneg _))
      simpa only [torusDist_comm _ x] using coercive_sum_exp s hs x

/-- With at most six factors and five indices the output rate dominates c/144. -/
public theorem chains_cumulant_rate_lower {c : ℝ} (hc : 0 < c) {l k : ℕ}
    (hl : 1 ≤ l) (hl' : l ≤ 6) (hk' : k ≤ 5) : c / 144 ≤ cumulantRate c l k := by
  have h₁ : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have h₂ : (l : ℝ) ≤ 6 := by exact_mod_cast hl'
  have h₃ : (k : ℝ) ≤ 5 := by exact_mod_cast hk'
  have h₄ : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  unfold cumulantRate
  apply div_le_div_of_nonneg_left hc.le (mul_pos (mul_pos (by norm_num) h₁) h₄)
  have hh : (l : ℝ) * ((k : ℝ) + 1) ≤ 6 * 6 :=
    mul_le_mul h₂ (by linarith only [h₃]) h₄.le (by norm_num)
  linarith only [hh]

end Phi44.Proofs
