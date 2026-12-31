module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logarithmic normalization at the stops

Passing from the exponential scale of the stop masses to the logarithm in
the susceptibility formula (paper lines 3026–3030).
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

/-- Bounded positive terminal masses and a positive limiting prefactor leave
only the exponential decay rate in the normalized logarithm. -/
public theorem chi_stop_log_rate {x a t : ℕ → ℝ} {a₀ tmin tmax r : ℝ}
    (ha₀ : 0 < a₀) (ha : Tendsto a atTop (𝓝 a₀))
    (htmin : 0 < tmin) (ht : ∀ n, tmin ≤ t n ∧ t n ≤ tmax)
    (hr : 0 < r)
    (hx : ∀ᶠ n in atTop, x n = a n * t n * r ^ n * (n : ℝ) ^ (1 / 3 : ℝ)) :
    Tendsto (fun n => |Real.log (x n)| / (n : ℝ)) atTop (𝓝 |Real.log r|) := by
  have hnInv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have han := ha.eventually_const_lt ha₀
  have hat : Tendsto (fun n => Real.log (a n)) atTop (𝓝 (Real.log a₀)) :=
    (Real.continuousAt_log ha₀.ne').tendsto.comp ha
  have halog : Tendsto (fun n => Real.log (a n) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hat.mul hnInv
  have htt : Tendsto (fun n => Real.log (t n) / (n : ℝ)) atTop (𝓝 0) := by
    simp_rw [div_eq_mul_inv]
    refine bdd_le_mul_tendsto_zero (b := Real.log tmin) (B := Real.log tmax) ?_ ?_ hnInv
    · exact Eventually.of_forall fun n => Real.log_le_log htmin (ht n).1
    · exact Eventually.of_forall fun n => Real.log_le_log (htmin.trans_le (ht n).1) (ht n).2
  have hlogn : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hsum : Tendsto (fun n => Real.log (x n) / (n : ℝ)) atTop (𝓝 (Real.log r)) := by
    have hh := ((halog.add htt).add (tendsto_const_nhds (x := Real.log r))).add (hlogn.const_mul (1 / 3 : ℝ))
    rw [zero_add, zero_add, mul_zero, add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hx, han, eventually_gt_atTop (0 : ℕ)] with n hxn hpos hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have htn := htmin.trans_le (ht n).1
    rw [hxn, Real.log_mul (by positivity) (Real.rpow_pos_of_pos hn' _).ne',
      Real.log_mul (mul_ne_zero hpos.ne' htn.ne') (pow_ne_zero _ hr.ne'),
      Real.log_mul hpos.ne' htn.ne', Real.log_pow, Real.log_rpow hn']
    field_simp [hn'.ne']
  refine hsum.abs.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change |Real.log (x n) / (n : ℝ)| = _
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- The asymptotic prefactor along any sequence of terminal masses with the
uniform stop estimates. Here the depth has already tended to infinity. -/
public theorem chi_normalized_stop_limit {x f a t : ℕ → ℝ} {a₀ tmin tmax r : ℝ}
    (ha₀ : 0 < a₀) (ha : Tendsto a atTop (𝓝 a₀))
    (htmin : 0 < tmin) (ht : ∀ n, tmin ≤ t n ∧ t n ≤ tmax)
    (hr : 0 < r) (hr₁ : r < 1)
    (hx : ∀ᶠ n in atTop, x n = a n * t n * r ^ n * (n : ℝ) ^ (1 / 3 : ℝ))
    (hf : Tendsto (fun n => f n * t n * r ^ n) atTop (𝓝 1)) :
    Tendsto (fun n => f n * x n / |Real.log (x n)| ^ (1 / 3 : ℝ)) atTop
      (𝓝 (a₀ / |Real.log r| ^ (1 / 3 : ℝ))) := by
  have hrate := chi_stop_log_rate ha₀ ha htmin ht hr hx
  have hlog : 0 < |Real.log r| := abs_pos.mpr (Real.log_neg hr hr₁).ne
  have hp := (Real.continuousAt_rpow_const |Real.log r| (1 / 3 : ℝ) (Or.inl hlog.ne')).tendsto.comp hrate
  have h := (ha.mul hf).div hp (Real.rpow_pos_of_pos hlog _).ne'
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [hx, eventually_gt_atTop (0 : ℕ)] with n hxn hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  change a n * (f n * t n * r ^ n) / (|Real.log (x n)| / (n : ℝ)) ^ (1 / 3 : ℝ) =
    f n * x n / |Real.log (x n)| ^ (1 / 3 : ℝ)
  rw [Real.div_rpow (abs_nonneg _) hn'.le, div_div_eq_mul_div, hxn]
  ring

private theorem chi_cube_root_error {x : ℝ} (hx : 0 < x) :
    |x ^ (1 / 3 : ℝ) - 1| ≤ |x - 1| := by
  by_cases h : 1 ≤ x
  · have hl := Real.rpow_le_rpow zero_le_one h (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hu := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1 / 3 : ℝ) ≤ 1)
    rw [Real.one_rpow] at hl
    rw [Real.rpow_one] at hu
    rw [abs_of_nonneg (sub_nonneg.mpr hl), abs_of_nonneg (sub_nonneg.mpr h)]
    exact sub_le_sub_right hu _
  · have h' := le_of_not_ge h
    have hu := Real.rpow_le_rpow hx.le h' (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hl := Real.rpow_le_rpow_of_exponent_ge hx h' (by norm_num : (1 / 3 : ℝ) ≤ 1)
    rw [Real.one_rpow] at hu
    rw [Real.rpow_one] at hl
    rw [abs_of_nonpos (sub_nonpos.mpr hu), abs_of_nonpos (sub_nonpos.mpr h')]
    exact neg_le_neg (sub_le_sub_right hl _)

/-- The initial coupling, the initial mass derivative and the tuned ratio
give the relative amplitude error at the end of Step 5 (line 3035). -/
public theorem chi_amplitude_error {g g₀ z₀ Z C : ℝ}
    (hg : 0 < g) (hg₀ : 0 < g₀) (hC : 0 ≤ C) (hsmall : C * g ≤ 1 / 4)
    (hCoupling : |g₀ - g| ≤ C * g ^ 2) (hInitial : |z₀ - 1| ≤ C * g)
    (hRatio : |Z - z₀ / g₀ ^ (1 / 3 : ℝ)| ≤ C * g * (z₀ / g₀ ^ (1 / 3 : ℝ))) :
    |(9 / (16 * Real.pi ^ 2)) ^ (1 / 3 : ℝ) / Z - (9 * g / (16 * Real.pi ^ 2)) ^ (1 / 3 : ℝ)| ≤
      (13 / 2 * C) * g * (9 * g / (16 * Real.pi ^ 2)) ^ (1 / 3 : ℝ) := by
  let e := C * g
  let u := (g₀ / g) ^ (1 / 3 : ℝ)
  let v := Z * g₀ ^ (1 / 3 : ℝ)
  have he : 0 ≤ e := mul_nonneg hC hg.le
  have hp := Real.rpow_pos_of_pos hg₀ (1 / 3 : ℝ)
  have hu : |u - 1| ≤ e := by
    refine (chi_cube_root_error (div_pos hg₀ hg)).trans ?_
    dsimp [e]
    rw [div_sub_one hg.ne', abs_div, abs_of_pos hg, div_le_iff₀ hg]
    exact hCoupling.trans_eq (by ring)
  have hv : |v - z₀| ≤ e * z₀ := by
    have heq : v - z₀ = (Z - z₀ / g₀ ^ (1 / 3 : ℝ)) * g₀ ^ (1 / 3 : ℝ) := by
      dsimp only [v]
      field_simp [hp.ne']
    rw [heq, abs_mul, abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_right hRatio hp.le).trans_eq (by
      dsimp only [e]
      field_simp [hp.ne'])
  have hzlo : 1 - e ≤ z₀ := by linarith only [(abs_le.mp hInitial).1]
  have hzhi : z₀ ≤ 1 + e := by linarith only [(abs_le.mp hInitial).2]
  have hvl : 1 / 2 ≤ v := by
    have hs := (abs_le.mp hv).1
    have h₁ : (1 - e) * (1 - e) ≤ (1 - e) * z₀ :=
      mul_le_mul_of_nonneg_left hzlo (by linarith only [hsmall])
    nlinarith only [h₁, hs, hsmall, sq_nonneg e]
  have hv₁ : |v - 1| ≤ (9 / 4 : ℝ) * e := by
    have heq : v - 1 = (v - z₀) + (z₀ - 1) := by ring
    rw [heq]
    have hh := (abs_add_le _ _).trans (add_le_add hv hInitial)
    refine hh.trans ?_
    have hz : z₀ ≤ 5 / 4 := by linarith only [hzhi, hsmall]
    nlinarith only [mul_le_mul_of_nonneg_left hz he]
  have hnorm : |u / v - 1| ≤  (13 / 2 : ℝ) * e := by
    have hv₀ : 0 < v := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hvl
    rw [div_sub_one hv₀.ne', abs_div, abs_of_pos hv₀, div_le_iff₀ hv₀]
    have hh : u - v = (u - 1) - (v - 1) := by ring
    rw [hh]
    have hbound := (abs_sub _ _).trans (add_le_add hu hv₁)
    nlinarith only [hbound, mul_le_mul_of_nonneg_left hvl (mul_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 2) he)]
  have hZ : 0 < Z := pos_of_mul_pos_left ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hvl) hp.le
  let P := (9 / (16 * Real.pi ^ 2)) ^ (1 / 3 : ℝ)
  let A := (9 * g / (16 * Real.pi ^ 2)) ^ (1 / 3 : ℝ)
  have hA : A = P * g ^ (1 / 3 : ℝ) := by
    dsimp only [A, P]
    rw [show 9 * g / (16 * Real.pi ^ 2) = (9 / (16 * Real.pi ^ 2)) * g by ring,
      Real.mul_rpow (by positivity) hg.le]
  have hAP : 0 ≤ A := by dsimp [A]; positivity
  have hgp := Real.rpow_pos_of_pos hg (1 / 3 : ℝ)
  have hf : P / Z - A = A * (u / v - 1) := by
    rw [hA]
    dsimp only [u, v]
    rw [Real.div_rpow hg₀.le hg.le]
    field_simp [hZ.ne', hp.ne', hgp.ne']
  change |P / Z - A| ≤ _
  rw [hf, abs_mul, abs_of_nonneg hAP]
  exact (mul_le_mul_of_nonneg_left hnorm hAP).trans_eq (by dsimp only [e]; ring)

end Phi44.Proofs
