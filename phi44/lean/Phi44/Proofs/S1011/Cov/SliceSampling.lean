module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.ToIntervalMod

/-! The two nearby real sample points used for the second difference at
paper line 3197. -/

namespace Phi44.Proofs

/-- The real one-dimensional dispersion in paper line 3128. -/
@[expose] public noncomputable def covariance_realSliceOmega (t : ℝ) : ℝ := 2 - 2 * Real.cos t

private theorem dispersion_difference {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ Real.pi) :
    (4 / Real.pi ^ 2) * (v - u) ^ 2 ≤ covariance_realSliceOmega v - covariance_realSliceOmega u := by
  let d := (v - u) / 2
  let s := (u + v) / 2
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hdπ : d ≤ Real.pi / 2 := by dsimp [d]; linarith
  have hsd : Real.sin d ≤ Real.sin s := by
    have hh : Real.sin s - Real.sin d = 2 * Real.cos (v / 2) * Real.sin (u / 2) := by
      rw [Real.sin_sub_sin, show (s + d) / 2 = v / 2 by dsimp only [s, d]; ring,
        show (s - d) / 2 = u / 2 by dsimp only [s, d]; ring]
      ring
    rw [← sub_nonneg]
    rw [hh]
    have hcos := Real.cos_nonneg_of_mem_Icc (x := v / 2) ⟨by linarith [Real.pi_pos], by linarith⟩
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (x := u / 2) (by linarith) (by linarith [Real.pi_pos])
    exact mul_nonneg (mul_nonneg (by norm_num) hcos) hsin
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hd (hdπ.trans (by linarith [Real.pi_pos]))
  have h := Real.mul_abs_le_abs_sin (x := d) (by rwa [abs_of_nonneg hd])
  rw [abs_of_nonneg hd, abs_of_nonneg hsin] at h
  have he : covariance_realSliceOmega v - covariance_realSliceOmega u = 4 * (Real.sin s * Real.sin d) := by
    have hh := Real.cos_sub_cos u v
    have hh' : Real.cos u - Real.cos v = 2 * Real.sin s * Real.sin d := by
      rw [show (u - v) / 2 = -d by dsimp only [d]; ring, Real.sin_neg] at hh
      dsimp only [s]
      linarith only [hh]
    unfold covariance_realSliceOmega
    linarith only [hh']
  rw [he]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 / Real.pi * d) h 2
  have hrw : (4 / Real.pi ^ 2) * (v - u) ^ 2 = 4 * (2 / Real.pi * d) ^ 2 := by
    dsimp only [d]
    ring
  have hh : Real.sin d ^ 2 ≤ Real.sin s * Real.sin d := by
    exact (sq (Real.sin d)).le.trans (mul_le_mul_of_nonneg_right hsd hsin)
  exact hrw.le.trans (mul_le_mul_of_nonneg_left (hsq.trans hh) (by norm_num))

private theorem sample_nonneg {t e : ℝ} (ht : 0 ≤ t) (htπ : t ≤ Real.pi)
    (he : 0 ≤ e) (hey : e ≤ covariance_realSliceOmega t) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ t ∧ covariance_realSliceOmega u = covariance_realSliceOmega t - e ∧
      (t - u) ^ 2 ≤ Real.pi ^ 2 / 4 * e := by
  let z := Real.cos t + e / 2
  have hzlo : -1 ≤ z := (Real.neg_one_le_cos t).trans (le_add_of_nonneg_right (by positivity))
  have hzhi : z ≤ 1 := by unfold covariance_realSliceOmega at hey; dsimp only [z]; linarith only [hey]
  let u := Real.arccos z
  have hu₀ : 0 ≤ u := Real.arccos_nonneg _
  have hu : u ≤ t := (Real.arccos_le_arccos (le_add_of_nonneg_right (by positivity : 0 ≤ e / 2))).trans_eq
    (Real.arccos_cos ht htπ)
  have heq : covariance_realSliceOmega u = covariance_realSliceOmega t - e := by
    rw [covariance_realSliceOmega, covariance_realSliceOmega, show Real.cos u = z from Real.cos_arccos hzlo hzhi]
    dsimp only [z]
    ring
  refine ⟨u, hu₀, hu, heq, ?_⟩
  have hdiff := dispersion_difference hu₀ hu htπ
  rw [heq, sub_sub_cancel] at hdiff
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
  rw [div_mul_eq_mul_div] at hdiff
  have hh := (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mp hdiff
  linarith only [hh]

/-- Lower a slice dispersion by any admissible amount, with displacement
bounded quadratically by that amount. -/
public theorem covariance_slice_sample {t e : ℝ}
    (he : 0 ≤ e) (hey : e ≤ covariance_realSliceOmega t) :
    ∃ u : ℝ, covariance_realSliceOmega u = covariance_realSliceOmega t - e ∧
      (t - u) ^ 2 ≤ Real.pi ^ 2 / 4 * e := by
  let period := 2 * Real.pi
  have hper : 0 < period := by dsimp only [period]; positivity
  let v := toIcoMod hper (-Real.pi) t
  let k := toIcoDiv hper (-Real.pi) t
  have hv := toIcoMod_mem_Ico hper (-Real.pi) t
  have hvπ : |v| ≤ Real.pi := by
    apply abs_le.mpr
    refine ⟨hv.1, ?_⟩
    have hh := hv.2
    dsimp only [period] at hh
    linarith only [hh]
  have htv : t = v + (k : ℝ) * period := by
    simpa only [v, k, zsmul_eq_mul] using (toIcoMod_add_toIcoDiv_zsmul hper (-Real.pi) t).symm
  have hperiod : Function.Periodic covariance_realSliceOmega period := by
    intro x
    simp only [covariance_realSliceOmega, period, Real.cos_add_two_pi]
  have hv' : covariance_realSliceOmega t = covariance_realSliceOmega v := by
    rw [htv, ← zsmul_eq_mul]
    exact hperiod.zsmul k v
  have habs : covariance_realSliceOmega |v| = covariance_realSliceOmega v := by
    rw [covariance_realSliceOmega, covariance_realSliceOmega, Real.cos_abs]
  obtain ⟨u, hu, huv, hω, hsq⟩ := sample_nonneg (abs_nonneg v) hvπ he (by rwa [habs, ← hv'])
  let w := if 0 ≤ v then u else -u
  have hw : covariance_realSliceOmega w = covariance_realSliceOmega u := by
    dsimp only [w]
    split_ifs
    · rfl
    · simp only [covariance_realSliceOmega, Real.cos_neg]
  refine ⟨w + (k : ℝ) * period, ?_, ?_⟩
  · rw [← zsmul_eq_mul, hperiod.zsmul k w, hw, hω, habs, hv']
  · rw [htv, add_sub_add_right_eq_sub]
    dsimp only [w]
    split_ifs with h
    · rwa [abs_of_nonneg h] at hsq
    · rw [abs_of_neg (lt_of_not_ge h)] at hsq
      convert hsq using 1
      ring

end Phi44.Proofs
