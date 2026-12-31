module

public import Phi44.Proofs.S7.Ref.ProfileTranslation
public import Phi44.Proofs.S7.Ref.ProfileWeighted
public import Phi44.Statements.S7.BlockAveragePlaneWave
import Phi44.Proofs.S7.Ref.ConstantMode

/-!
# Decay of the intermediate noise term

Paper line 679. The column weight of the block matrix gives three
inverse powers of the width. That is sufficient even across a block
boundary, where a difference is bounded by the two neighboring values.
-/

namespace Phi44.Proofs

/-- Applying the transposed block weights to a decaying coarse function
preserves the decay in scaled fine distance. -/
public theorem profileNoise_abs_le (hp : GaussianReference.planeWave.Stmt)
    {s N : ℕ} [NeZero s] [NeZero N] (hs : Odd s) (r K : ℝ) (hr : 0 ≤ r) (hK : 0 ≤ K)
    (f : TorusSite N → ℝ) (y : TorusSite N)
    (hf : ∀ z, |f z| ≤ K * Real.exp (-r * (torusDist1 z y : ℝ))) (x : TorusSite (s * N)) :
    |∑ z, blockAvg s N z x * f z| ≤ K * Real.exp (2 * r) * ((s : ℝ) ^ 3)⁻¹ *
      Real.exp (-r * (torusDist1 x (scaleSite s y) : ℝ) / (s : ℝ)) := by
  let T := blockAvg s N
  let S : ℝ := s
  let R := Real.exp (-r * (torusDist1 x (scaleSite s y) : ℝ) / S)
  have hS : 0 < S := Nat.cast_pos.mpr (NeZero.pos s)
  have hz (z : TorusSite N) (hz : T z x ≠ 0) : |f z| ≤ K * (Real.exp (2 * r) * R) := by
    have hh : inBlock s z x := by
      by_contra hn
      exact hz (ite_eq_right hn)
    have h1 := (inBlock_dist1_lt z x hh).le
    have h2 : (torusDist1 x (scaleSite s y) : ℝ) ≤
        (torusDist1 x (scaleSite s z) : ℝ) + (torusDist1 (scaleSite s z) (scaleSite s y) : ℝ) := by
      exact_mod_cast torusDist1_triangle x (scaleSite s z) (scaleSite s y)
    rw [torusDist1_scaleSite, Nat.cast_mul] at h2
    have h3 : (torusDist1 x (scaleSite s y) : ℝ) / S ≤ 2 + (torusDist1 z y : ℝ) := by
      apply (div_le_iff₀ hS).mpr
      linarith only [h1, h2, show S = (s : ℝ) by rfl]
    have h4 : Real.exp (-r * (torusDist1 z y : ℝ)) ≤ Real.exp (2 * r) * R := by
      dsimp only [R]
      rw [← Real.exp_add, mul_div_assoc]
      exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left h3 hr])
    exact (hf z).trans (mul_le_mul_of_nonneg_left h4 hK)
  have hh := profile_sum_abs_le (fun z => T z x) f (fun z => blockAvg_nonneg s N z x) hz
  have hw : (∑ z, T z x) = (S ^ 3)⁻¹ := by
    simpa only [T, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one] using
      congrFun (blockAvg_transpose_const hp s N hs) x
  rw [hw] at hh
  exact hh.trans_eq (by ring)

/-- A fine difference of the transposed block weights applied to a
decaying coarse function has the same inverse cube bound, including
at the interface between blocks. -/
public theorem profileNoise_difference_le (hp : GaussianReference.planeWave.Stmt)
    {s N : ℕ} [NeZero s] [NeZero N] (hs : Odd s) (r K : ℝ) (hr : 0 ≤ r) (hK : 0 ≤ K)
    (f : TorusSite N → ℝ) (y : TorusSite N)
    (hf : ∀ z, |f z| ≤ K * Real.exp (-r * (torusDist1 z y : ℝ))) (x : TorusSite (s * N))
    (k : Fin 4) :
    |(∑ z, blockAvg s N z (x + unitSite k) * f z) - ∑ z, blockAvg s N z x * f z| ≤
      K * Real.exp (2 * r) * (Real.exp r + 1) * ((s : ℝ) ^ 3)⁻¹ *
        Real.exp (-r * (torusDist1 x (scaleSite s y) : ℝ) / (s : ℝ)) := by
  let S : ℝ := s
  let y' := scaleSite s y
  let R (w : TorusSite (s * N)) := Real.exp (-r * (torusDist1 w y' : ℝ) / S)
  let L := K * Real.exp (2 * r) * (S ^ 3)⁻¹
  let F (w : TorusSite (s * N)) := ∑ z, blockAvg s N z w * f z
  have hS : 0 < S := Nat.cast_pos.mpr (NeZero.pos s)
  have hS1 : 1 ≤ S := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne s)
  have hstep : (torusDist1 x (x + unitSite k) : ℝ) ≤ 1 := by
    rw [torusDist1_symm, ← one_nsmul (unitSite k : TorusSite (s * N))]
    simpa only [Nat.cast_one] using torusDist1_unit_nsmul_le x 1 k
  have ht : (torusDist1 x y' : ℝ) ≤ (torusDist1 x (x + unitSite k) : ℝ) +
      (torusDist1 (x + unitSite k) y' : ℝ) := by
    exact_mod_cast torusDist1_triangle x (x + unitSite k) y'
  have hu : (torusDist1 x y' : ℝ) / S ≤ 1 + (torusDist1 (x + unitSite k) y' : ℝ) / S := by
    apply (div_le_iff₀ hS).mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hS.ne']
    linarith only [ht, hstep, hS1]
  have hR : R (x + unitSite k) ≤ Real.exp r * R x := by
    simp only [R, ← Real.exp_add, mul_div_assoc]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hu hr])
  have hF (w : TorusSite (s * N)) : |F w| ≤ L * R w :=
    profileNoise_abs_le hp hs r K hr hK f y hf w
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  change |F (x + unitSite k) - F x| ≤ _
  refine (abs_sub _ _).trans ((add_le_add ((hF _).trans (mul_le_mul_of_nonneg_left hR hL)) (hF x)).trans_eq ?_)
  dsimp only [L, R]
  ring

end Phi44.Proofs
