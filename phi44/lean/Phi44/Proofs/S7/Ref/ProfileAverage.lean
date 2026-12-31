module

public import Phi44.Proofs.S7.Ref.ProfileTranslation
public import Phi44.Proofs.S7.Ref.ProfileWeighted
public import Phi44.Statements.S7.BlockAveragePlaneWave
import Phi44.Proofs.S7.Ref.ConstantMode

/-!
# Decay under an intermediate block average

Paper line 677. Translating an averaging block by one intermediate site
gives a telescoping sum of fine differences.
-/

namespace Phi44.Proofs

private theorem profileFine_exp_le {b N i m : ℕ} [NeZero b] [NeZero N]
    (hi : i ≤ m) {r : ℝ} (hr : 0 ≤ r) {x : TorusSite (b ^ (m - i) * N)} {y : TorusSite N}
    {w : TorusSite (b ^ i * (b ^ (m - i) * N))} (hw : inBlock (b ^ i) x w)
    (k : Fin 4) {n : ℕ} (hn : n ≤ b ^ i) :
    Real.exp (-r * (torusDist1 (profileFineSiteEquiv hi (w + n • unitSite k)) (scaleSite (b ^ m) y) : ℝ) /
      ((b : ℝ) ^ m)) ≤ Real.exp (3 * r) *
        Real.exp (-r * (torusDist1 x (scaleSite (b ^ (m - i)) y) : ℝ) / ((b : ℝ) ^ (m - i))) := by
  let a := b ^ i
  let s := b ^ (m - i)
  let A : ℝ := a
  let S : ℝ := s
  let z := scaleSite a x
  let v := scaleSite a (scaleSite s y)
  let w' := w + n • unitSite k
  have ha : 0 < A := Nat.cast_pos.mpr (NeZero.pos a)
  have hs : 0 < S := Nat.cast_pos.mpr (NeZero.pos s)
  have hAS : A * S = (b : ℝ) ^ m := by
    simp only [A, S, a, s, Nat.cast_pow, ← pow_add, Nat.add_sub_of_le hi]
  have hzx : (torusDist1 z w : ℝ) ≤ 2 * A := by
    rw [torusDist1_symm]
    exact (inBlock_dist1_lt x w hw).le
  have hzw : (torusDist1 z w' : ℝ) ≤ 3 * A := by
    have hh : (torusDist1 z w' : ℝ) ≤ (torusDist1 z w : ℝ) + (torusDist1 w w' : ℝ) := by
      exact_mod_cast torusDist1_triangle z w w'
    have hstep : (torusDist1 w w' : ℝ) ≤ (n : ℝ) := by
      rw [torusDist1_symm]
      exact torusDist1_unit_nsmul_le w n k
    linarith only [hh, hzx, hstep, show (n : ℝ) ≤ A by exact Nat.cast_le.mpr hn]
  have htv : (torusDist1 z v : ℝ) ≤ (torusDist1 z w' : ℝ) + (torusDist1 w' v : ℝ) := by
    exact_mod_cast torusDist1_triangle z w' v
  have hscale : (torusDist1 z v : ℝ) = A * (torusDist1 x (scaleSite s y) : ℝ) := by
    simp only [z, v, torusDist1_scaleSite, Nat.cast_mul, A]
  have hlo : (torusDist1 x (scaleSite s y) : ℝ) / S ≤ 3 + (torusDist1 w' v : ℝ) / (A * S) := by
    apply le_of_mul_le_mul_right ?_ (mul_pos ha hs)
    have h1 (u : ℝ) : (u / S) * (A * S) = A * u := by field_simp
    rw [h1, add_mul, div_mul_cancel₀ _ (mul_pos ha hs).ne']
    have hs1 : 1 ≤ S := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne s)
    have hh := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ 3 * A by positivity)
    rw [mul_one, mul_assoc] at hh
    linarith only [hscale, htv, hzw, hh]
  have hd : torusDist1 (profileFineSiteEquiv hi w') (scaleSite (b ^ m) y) = torusDist1 w' v := by
    rw [← profileFineSite_scale hi y]
    exact profileFineSite_dist1 hi w' v
  simp only [← hAS, ← Nat.cast_pow]
  rw [hd, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [mul_div_assoc, mul_div_assoc]
  nlinarith only [mul_le_mul_of_nonneg_left hlo hr]

private theorem profileAverage_weight_sum (hp : GaussianReference.planeWave.Stmt)
    {a M : ℕ} [NeZero a] [NeZero M] (ha : Odd a) (x : TorusSite M) :
    ∑ w, blockAvg a M x w = (a : ℝ) := by
  simpa only [Matrix.mulVec, dotProduct, mul_one] using congrFun (blockAvg_const hp a M ha) x

private theorem profileAverage_support {a M : ℕ} {x : TorusSite M} {w : TorusSite (a * M)}
    (h : blockAvg a M x w ≠ 0) : inBlock a x w := by
  by_contra hn
  exact h (ite_eq_right hn)

/-- Averaging a decaying fine profile through level `i` costs one block
width, changing (b^{-m}) to (b^{i-m}). -/
public theorem profileAverage_abs_le (hp : GaussianReference.planeWave.Stmt)
    {b N i m : ℕ} [NeZero b] [NeZero N] (hodd : Odd b) (hi : i ≤ m) (r K : ℝ)
    (hr : 0 ≤ r) (hK : 0 ≤ K) (f : TorusSite (b ^ m * N) → ℝ) (y : TorusSite N)
    (hf : ∀ w, |f w| ≤ K * ((b : ℝ) ^ m)⁻¹ *
      Real.exp (-r * (torusDist1 w (scaleSite (b ^ m) y) : ℝ) / ((b : ℝ) ^ m)))
    (x : TorusSite (b ^ (m - i) * N)) :
    |∑ w, blockAvg (b ^ i) (b ^ (m - i) * N) x w * f (profileFineSiteEquiv hi w)| ≤
      K * Real.exp (3 * r) * ((b : ℝ) ^ (m - i))⁻¹ *
        Real.exp (-r * (torusDist1 x (scaleSite (b ^ (m - i)) y) : ℝ) / ((b : ℝ) ^ (m - i))) := by
  let S : ℝ := (b : ℝ) ^ (m - i)
  let A : ℝ := (b : ℝ) ^ i
  let M : ℝ := (b : ℝ) ^ m
  let R := Real.exp (-r * (torusDist1 x (scaleSite (b ^ (m - i)) y) : ℝ) / S)
  have hh : A * S = M := by rw [← pow_add, Nat.add_sub_of_le hi]
  have ha : 0 < A := pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _
  have hs : 0 < S := pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _
  have hw (w : TorusSite (b ^ i * (b ^ (m - i) * N)))
      (h : blockAvg (b ^ i) (b ^ (m - i) * N) x w ≠ 0) :
      |f (profileFineSiteEquiv hi w)| ≤ K * M⁻¹ * (Real.exp (3 * r) * R) := by
    have he := profileFine_exp_le (y := y) hi hr (profileAverage_support h) 0 (Nat.zero_le _)
    simp only [zero_nsmul, add_zero] at he
    exact (hf _).trans (mul_le_mul_of_nonneg_left he
      (mul_nonneg hK (inv_nonneg.mpr (by positivity))))
  have h := profile_sum_abs_le _ _ (blockAvg_nonneg _ _ x) hw
  rw [profileAverage_weight_sum hp hodd.pow, Nat.cast_pow] at h
  refine h.trans_eq ?_
  change A * (K * M⁻¹ * (Real.exp (3 * r) * R)) = K * Real.exp (3 * r) * S⁻¹ * R
  rw [← hh]
  field_simp

private theorem profile_telescoping {N : ℕ} (f : TorusSite N → ℝ) (w : TorusSite N)
    (k : Fin 4) (n : ℕ) {K : ℝ}
    (h : ∀ j < n, |f ((w + j • unitSite k) + unitSite k) - f (w + j • unitSite k)| ≤ K) :
    |f (w + n • unitSite k) - f w| ≤ (n : ℝ) * K := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc, Nat.cast_succ, add_mul, one_mul]
    exact (abs_sub_le _ (f (w + n • unitSite k)) _).trans (by
      rw [add_comm]
      exact add_le_add (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h n (Nat.lt_succ_self _)))

private theorem profile_shift_sum {a M : ℕ} [NeZero a] [NeZero M] (hM : 1 < M)
    (x : TorusSite M) (k : Fin 4) (f : TorusSite (a * M) → ℝ) :
    (∑ w, blockAvg a M (x + unitSite k) w * f w) =
      ∑ w, blockAvg a M x w * f (w + a • unitSite k) := by
  let e : TorusSite (a * M) ≃ TorusSite (a * M) := Equiv.addRight (a • unitSite k)
  let F (w : TorusSite (a * M)) := blockAvg a M (x + unitSite k) w * f w
  calc
    (∑ w, F w) = ∑ w, F (e w) := (Equiv.sum_comp e F).symm
    _ = _ := Finset.sum_congr rfl fun w _ => by
      simp only [F, e, Equiv.coe_addRight, blockAvg_translate_unit hM x w k]

/-- The extra factor from telescoping a coarse difference is the width
of the block, so the resulting difference scales as (b^{2(i-m)}). -/
public theorem profileAverage_difference_le (hp : GaussianReference.planeWave.Stmt)
    {b N i m : ℕ} [NeZero b] [NeZero N] (hodd : Odd b) (hN : 1 < N) (hi : i ≤ m) (r K : ℝ)
    (hr : 0 ≤ r) (hK : 0 ≤ K) (f : TorusSite (b ^ m * N) → ℝ) (y : TorusSite N)
    (hf : ∀ w k, |f (w + unitSite k) - f w| ≤ K * (((b : ℝ) ^ m) ^ 2)⁻¹ *
      Real.exp (-r * (torusDist1 w (scaleSite (b ^ m) y) : ℝ) / ((b : ℝ) ^ m)))
    (x : TorusSite (b ^ (m - i) * N)) (k : Fin 4) :
    |(∑ w, blockAvg (b ^ i) (b ^ (m - i) * N) (x + unitSite k) w * f (profileFineSiteEquiv hi w)) -
      ∑ w, blockAvg (b ^ i) (b ^ (m - i) * N) x w * f (profileFineSiteEquiv hi w)| ≤
      K * Real.exp (3 * r) * (((b : ℝ) ^ (m - i)) ^ 2)⁻¹ *
        Real.exp (-r * (torusDist1 x (scaleSite (b ^ (m - i)) y) : ℝ) / ((b : ℝ) ^ (m - i))) := by
  let a := b ^ i
  let s := b ^ (m - i)
  let S : ℝ := (b : ℝ) ^ (m - i)
  let A : ℝ := (b : ℝ) ^ i
  let M : ℝ := (b : ℝ) ^ m
  let R := Real.exp (-r * (torusDist1 x (scaleSite s y) : ℝ) / S)
  let W := blockAvg a (s * N)
  let e := profileFineSiteEquiv (b := b) (N := N) hi
  have hh : A * S = M := by rw [← pow_add, Nat.add_sub_of_le hi]
  have ha : 0 < A := pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _
  have hs : 0 < S := pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _
  have hN' : 1 < s * N := hN.trans_le (Nat.le_mul_of_pos_left _ (NeZero.pos s))
  have hshift :
      (∑ w, W (x + unitSite k) w * f (e w)) = ∑ w, W x w * f (e (w + a • unitSite k)) :=
    profile_shift_sum hN' x k (fun w => f (e w))
  have hpoint (w : TorusSite (a * (s * N))) (hw : W x w ≠ 0) :
      |f (e (w + a • unitSite k)) - f (e w)| ≤ A * (K * (M ^ 2)⁻¹ * (Real.exp (3 * r) * R)) := by
    have he (n : ℕ) : e (w + n • unitSite k) = e w + n • unitSite k := profileFineSite_add_unit hi w n k
    rw [he]
    rw [← (show (a : ℝ) = A from Nat.cast_pow b i)]
    refine profile_telescoping f (e w) k a (fun n hn => ?_)
    rw [← he]
    exact (hf _ k).trans (mul_le_mul_of_nonneg_left
      (profileFine_exp_le (y := y) hi hr (profileAverage_support hw) k hn.le)
      (mul_nonneg hK (inv_nonneg.mpr (sq_nonneg _))))
  change |(∑ w, W (x + unitSite k) w * f (e w)) - ∑ w, W x w * f (e w)| ≤ _
  rw [hshift, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  have h := profile_sum_abs_le (W x) (fun w => f (e (w + a • unitSite k)) - f (e w))
    (blockAvg_nonneg a (s * N) x) hpoint
  rw [profileAverage_weight_sum hp hodd.pow, Nat.cast_pow] at h
  refine h.trans_eq ?_
  change A * (A * (K * (M ^ 2)⁻¹ * (Real.exp (3 * r) * R))) =
    K * Real.exp (3 * r) * (S ^ 2)⁻¹ * R
  rw [← hh]
  field_simp

end Phi44.Proofs
