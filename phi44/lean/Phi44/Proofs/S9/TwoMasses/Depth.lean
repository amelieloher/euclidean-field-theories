module

public import Phi44.Proofs.S9.TwoMasses.Magnetization
public import Phi44.Proofs.S9.TwoMasses.Fluctuations
import Phi44.Proofs.S7.Ref.RealSymbol
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-! The depth cutoff and the final pressure estimate at the below-tuned mass. -/

open Filter MeasureTheory

namespace Phi44.Proofs

private theorem inv_levelSide_sq_small {b Q n : ℕ} [NeZero Q] (hb : 3 ≤ b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → (levelSide Q b M n : ℝ)⁻¹ ^ 2 ≤ ε := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ε⁻¹ hb'
  refine ⟨n + k, fun M hM => ?_⟩
  let N := (levelSide Q b M n : ℝ)
  have hN : (b : ℝ) ^ k ≤ N := by
    dsimp [N, levelSide]
    push_cast
    calc
      _ ≤ (b : ℝ) ^ (M - n) := pow_le_pow_right₀ hb'.le (by omega)
      _ ≤ (Q : ℝ) * (b : ℝ) ^ (M - n) :=
        le_mul_of_one_le_left (by positivity) (by exact_mod_cast NeZero.pos Q)
  have hN₁ : 1 ≤ N := (one_le_pow₀ hb'.le).trans hN
  have hN₀ : 0 < N := zero_lt_one.trans_le hN₁
  have hinv := inv_anti₀ (inv_pos.mpr hε) (hk.le.trans hN)
  rw [inv_inv] at hinv
  have hm := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hN₁) (inv_nonneg.mpr hN₀.le)
  have hs : N⁻¹ ^ 2 ≤ N⁻¹ := by simpa only [pow_two, mul_one] using hm
  exact hs.trans hinv

/-- At fixed bare coupling and stop, the depth controls the scheduled
mass and the noise in the averaged observation. -/
public theorem twoMasses_depth_cutoff {b Q n : ℕ} [NeZero b] [NeZero Q]
    (hb : 3 ≤ b) {θ d : ℝ} (hθ : 0 < θ) (hd : 0 < d) :
    ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → n ≤ M →
      schedAt b M θ n ≤ d ^ 2 ∧ schedAt b M θ n * tau b n ≤ 1 ∧
        (levelSide Q b M n : ℝ)⁻¹ ^ 2 *
          Real.sqrt (tau b n + ((b : ℝ) ^ n)⁻¹ ^ 2 / 64) ≤ Real.sqrt d / 2 := by
  let q := θ * (Q : ℝ) ^ 2
  have hq : 0 < q := mul_pos hθ (pow_pos (Nat.cast_pos.mpr (NeZero.pos _)) _)
  let ε := min ((min (1 / 2) (d ^ 2)) / q) (Real.sqrt d / 4)
  have hε : 0 < ε := lt_min (div_pos (lt_min (by norm_num) (sq_pos_of_pos hd)) hq)
    (div_pos (Real.sqrt_pos.mpr hd) (by norm_num))
  obtain ⟨M₀, hM₀⟩ := inv_levelSide_sq_small (Q := Q) (n := n) hb hε
  refine ⟨M₀, fun M hM hn => ?_⟩
  let N := (levelSide Q b M n : ℝ)
  have hn' : 2 * ((n : ℤ) - M) = -(((2 * (M - n) : ℕ) : ℤ)) := by
    push_cast [Nat.cast_sub hn]
    ring
  have he : schedAt b M θ n = q * N⁻¹ ^ 2 := by
    rw [schedAt, hn', zpow_neg, zpow_natCast]
    dsimp [q, N, levelSide]
    push_cast
    rw [pow_mul]
    have hQ : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    have hB : (b : ℝ) ^ (M - n) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne _))
    field_simp [hQ, hB]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hi : N⁻¹ ^ 2 ≤ ε := hM₀ M hM
  have ht : schedAt b M θ n ≤ min (1 / 2) (d ^ 2) := by
    rw [he, mul_comm q]
    exact (le_div_iff₀ hq).mp (hi.trans (min_le_left _ _))
  have htpos : 0 ≤ schedAt b M θ n := by rw [he]; positivity
  have hτ := tau_mem_Icc hb n
  have hR : 1 ≤ (b : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
  have hR' : ((b : ℝ) ^ n)⁻¹ ^ 2 ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hR)
  have hnoise : Real.sqrt (tau b n + ((b : ℝ) ^ n)⁻¹ ^ 2 / 64) ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith only [hτ.2, hR'])
  refine ⟨ht.trans (min_le_right _ _), ?_, ?_⟩
  · have hh := mul_le_mul (ht.trans (min_le_left _ _)) hτ.2 hτ.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    norm_num at hh
    exact hh
  · calc
      _ ≤ N⁻¹ ^ 2 * 2 := mul_le_mul_of_nonneg_left hnoise (sq_nonneg _)
      _ ≤ (Real.sqrt d / 4) * 2 :=
        mul_le_mul_of_nonneg_right (hi.trans (min_le_right _ _)) (by norm_num)
      _ = _ := by ring

/-- For nonnegative fields, a mean absolute magnetization at level `n`
gives the lower pressure bound after the averaged Gaussian noise is removed. -/
public theorem twoMasses_pressure_from_coarse_mean (hs : SumOfLevelField.Stmt)
    (hd : DataGibbsIsProbability.Stmt) {b Q M n : ℕ} [NeZero b] [NeZero Q]
    (hb : Odd b) (hn : n ≤ M) {g mass h d : ℝ} (hg : 0 < g) (hh : 0 ≤ h)
    (hmean : Real.sqrt d ≤ ∫ φ, |twoMassesFieldMean φ| ∂levelLaw b Q M mass g n)
    (hnoise : (levelSide Q b M n : ℝ)⁻¹ ^ 2 *
      Real.sqrt (tau b n + ((b : ℝ) ^ n)⁻¹ ^ 2 / 64) ≤ Real.sqrt d / 2) :
    (Real.sqrt d / 2) * ((b : ℝ) ^ n)⁻¹ * h -
        Real.log 2 / (levelSide Q b M 0 : ℝ) ^ 4 ≤
      torusPressure (levelSide Q b M 0) mass g h - torusPressure (levelSide Q b M 0) mass g 0 := by
  let L := (levelSide Q b M 0 : ℝ)
  let N := (levelSide Q b M n : ℝ)
  let R := (b : ℝ) ^ n
  let U := ∫ φ, |twoMassesSpinSum φ| ∂torusGibbs (levelSide Q b M 0) mass g
  have hL : 0 < L := Nat.cast_pos.mpr (NeZero.pos _)
  have hR : 0 < R := pow_pos (Nat.cast_pos.mpr (NeZero.pos _)) _
  have hD := (hd g hg).2.2 (levelSide Q b M 0) mass
  have htrans := twoMasses_abs_mean_transfer hs hd (Q := Q) hb hn (mass := mass) hg
  dsimp only at htrans
  simp only [twoMassesFieldMean, abs_mul, integral_const_mul, ← inv_pow] at hmean
  change Real.sqrt d ≤ |N⁻¹ ^ 4| * (∫ φ, |twoMassesSpinSum φ| ∂levelLaw b Q M mass g n) at hmean
  rw [abs_of_nonneg (by positivity : 0 ≤ N⁻¹ ^ 4)] at hmean
  have h₀ : Real.sqrt d / 2 ≤ R * L⁻¹ ^ 4 * U := by
    change N⁻¹ ^ 4 * (∫ φ, |twoMassesSpinSum φ| ∂levelLaw b Q M mass g n) ≤
      R * L⁻¹ ^ 4 * U + N⁻¹ ^ 2 * Real.sqrt (tau b n + R⁻¹ ^ 2 / 64) at htrans
    linarith only [htrans, hmean, hnoise]
  have h₁ := mul_le_mul_of_nonneg_right h₀ (show 0 ≤ R⁻¹ * h by positivity)
  have hl := twoMasses_pressure_lower (fun u => (hD u).1) (hD 0).2 (h := h)
  refine le_trans ?_ hl
  change Real.sqrt d / 2 * R⁻¹ * h - Real.log 2 / L ^ 4 ≤
    (h * U - Real.log 2) / L ^ 4
  rw [sub_div, sub_le_sub_iff_right]
  convert h₁ using 1
  · ring
  · rw [div_eq_mul_inv, ← inv_pow L 4]
    calc
      _ = h * U * L⁻¹ ^ 4 * (R * R⁻¹) := by rw [mul_inv_cancel₀ hR.ne', mul_one]
      _ = _ := by ring

end Phi44.Proofs
