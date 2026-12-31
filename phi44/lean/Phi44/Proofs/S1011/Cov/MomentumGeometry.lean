module

public import Phi44.Proofs.S1011.Cov.CenteredAliases
public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S7.Levels.FormFactor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Dispersion, scale ordering and the central block factor for the induction
in paper lines 3101–3120. -/

namespace Phi44.Proofs

open Finset

public theorem covariance_latticeSymbol_eq (p : Fin 4 → ℝ) :
    latticeSymbol p = omegaSymbol p := by
  rw [latticeSymbol, omegaSymbol, mul_sum]

private theorem norm_sq (p : Fin 4 → ℝ) : euclidNorm p ^ 2 = ∑ i, p i ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

private theorem norm_nonneg (p : Fin 4 → ℝ) : 0 ≤ euclidNorm p := Real.sqrt_nonneg _

public theorem covariance_coordinate_le_norm (p : Fin 4 → ℝ) (i : Fin 4) :
    |p i| ≤ euclidNorm p := by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg p)).mp
  rw [sq_abs, norm_sq]
  exact single_le_sum (f := fun i => p i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

/-- The Euclidean norm scales by the absolute value of a scalar. -/
public theorem covariance_euclidNorm_smul (a : ℝ) (p : Fin 4 → ℝ) :
    euclidNorm (a • p) = |a| * euclidNorm p := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp
  simp only [norm_sq, Pi.smul_apply, smul_eq_mul, mul_pow, sq_abs, mul_sum]

public theorem covariance_dispersion_upper (p : Fin 4 → ℝ) :
    omegaSymbol p ≤ euclidNorm p ^ 2 := by
  rw [omegaSymbol, norm_sq]
  apply sum_le_sum
  intro i _
  rw [show p i = 2 * (p i / 2) by ring, Real.cos_two_mul_eq_one_sub]
  nlinarith only [Real.sin_sq_le_sq (x := p i / 2)]

public theorem covariance_dispersion_lower {p : Fin 4 → ℝ} (hp : p ∈ brillouinZone) :
    (4 / Real.pi ^ 2) * euclidNorm p ^ 2 ≤ omegaSymbol p := by
  rw [omegaSymbol, norm_sq, mul_sum]
  exact sum_le_sum fun i _ => by
    have hc := Real.cos_le_one_sub_mul_cos_sq (abs_le.mpr ⟨hp.1 i, hp.2 i⟩)
    calc
      _ = 2 * (2 / Real.pi ^ 2 * p i ^ 2) := by ring
      _ ≤ _ := by linarith only [hc]

public theorem covariance_centeredAlias_zero (s : ℕ) (q : Fin 4 → ℝ) :
    covariance_centeredAlias s q 0 = (s : ℝ)⁻¹ • q := by
  funext i
  simp only [covariance_centeredAlias, levelsAliasAngle, levelsUnscaledAlias,
    covariance_centeredIndex, Pi.zero_apply, ZMod.valMinAbs_zero, Int.cast_zero,
    mul_zero, add_zero, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

private theorem large_coordinate {s : ℕ} [NeZero s] {q : Fin 4 → ℝ}
    (hq : euclidNorm q ≤ 1) {k : Fin 4 → ZMod s} (hk : k ≠ 0) :
    5 < (s : ℝ) * euclidNorm (covariance_centeredAlias s q k) := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  let z : ℤ := (k i).valMinAbs
  have hz : |(z : ℝ)| ≥ 1 := by exact_mod_cast Int.one_le_abs (mt (ZMod.valMinAbs_eq_zero _).mp hi)
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hi' := mul_le_mul_of_nonneg_left (covariance_coordinate_le_norm
    (covariance_centeredAlias s q k) i) hs.le
  change (s : ℝ) * |(q i + 2 * Real.pi * (z : ℝ)) / s| ≤ _ at hi'
  rw [abs_div, abs_of_pos hs, mul_div_cancel₀ _ hs.ne'] at hi'
  have ht := abs_add_le (q i + 2 * Real.pi * (z : ℝ)) (-q i)
  rw [add_neg_cancel_comm, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at ht
  have hpi := Real.pi_gt_three
  have hmul := mul_le_mul_of_nonneg_left hz (show 0 ≤ 2 * Real.pi by positivity)
  linarith only [hi', ht, hpi, hmul, (covariance_coordinate_le_norm q i).trans hq]

/-- Every noncentral alias belongs to a lower level. The level difference is
bounded by the unscaled alias radius. -/
public theorem covariance_noncentral_level {b m : ℕ} (hb : 3 ≤ b) (hm : 0 < m)
    {q : Fin 4 → ℝ} (hq : euclidNorm q ≤ 1) {k : Fin 4 → ZMod (b ^ m)} (hk : k ≠ 0) :
    let r := euclidNorm (covariance_centeredAlias (b ^ m) q k)
    let R := (b : ℝ) ^ m * r
    let i := momentumLevel b r
    5 < R ∧ i < m ∧ ((m : ℝ) - i) ≤ R := by
  let : NeZero b := ⟨by omega⟩
  let r := euclidNorm (covariance_centeredAlias (b ^ m) q k)
  let R := (b : ℝ) ^ m * r
  let i := momentumLevel b r
  have hR : 5 < R := by simpa only [R, r, Nat.cast_pow] using large_coordinate hq hk
  have hr : 0 < r := by
    by_contra! hz
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (b : ℝ) ^ m by positivity) hz
    linarith only [hR, show R ≤ 0 from this]
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have spec := momentumLevel_spec (by omega : 2 ≤ b) hr
  have hprev : (b : ℝ)⁻¹ ≤ (b : ℝ) ^ (m - 1) * r := by
    apply (inv_le_iff_one_le_mul₀ hb₀).mpr
    change 1 ≤ (b : ℝ) ^ (m - 1) * r * b
    rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
    exact le_of_lt (by linarith only [hR] : 1 < R)
  have hi : i < m := lt_of_le_of_lt (spec.2 _ hprev) (by omega)
  let d := m - i - 1
  have hm' : d + (i + 1) = m := by dsimp [d]; omega
  have hunit : 1 ≤ (b : ℝ) ^ (i + 1) * r := by
    have hh := (inv_le_iff_one_le_mul₀ hb₀).mp spec.1
    rw [pow_succ, mul_right_comm]
    exact hh
  have hpow : (b : ℝ) ^ d ≤ R := by
    calc
      _ ≤ (b : ℝ) ^ d * ((b : ℝ) ^ (i + 1) * r) := le_mul_of_one_le_right (by positivity) hunit
      _ = R := by rw [← mul_assoc, ← pow_add, hm']
  have hd : d + 1 ≤ b ^ d := Nat.lt_pow_self (by omega : 1 < b)
  refine ⟨hR, hi, ?_⟩
  have hcast : ((d + 1 : ℕ) : ℝ) ≤ (b : ℝ) ^ d := by exact_mod_cast hd
  have hh : ((d : ℕ) : ℝ) = (m : ℝ) - i - 1 := by
    dsimp only [d]
    rw [Nat.cast_sub (by omega : 1 ≤ m - i), Nat.cast_sub hi.le, Nat.cast_one]
  rw [Nat.cast_add, Nat.cast_one, hh] at hcast
  change (m : ℝ) - i ≤ R
  linarith only [hcast, hpow]

private theorem sinc_small_lower {x : ℝ} (hx : |x| ≤ 1 / 2) :
    23 / 24 ≤ Real.sinc x := by
  have he : |Real.sinc x - 1| ≤ x ^ 2 / 6 := by
    by_cases hz : x = 0
    · simp [hz]
    rw [Real.sinc_of_ne_zero hz, div_sub_one hz, abs_div, abs_sub_comm]
    apply (div_le_iff₀ (abs_pos.mpr hz)).mpr
    convert Real.abs_sub_sin_le x using 1
    rw [← sq_abs x]
    ring
  have hs := (sq_le_sq₀ (abs_nonneg x) (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr hx
  rw [sq_abs] at hs
  linarith only [(abs_le.mp he).1, hs]

/-- On the unit ball the central factor is bounded away from zero with a
constant strong enough for alias contraction. -/
public theorem covariance_central_shape_lower {s : ℕ} [NeZero s] {q : Fin 4 → ℝ}
    (hq : euclidNorm q ≤ 1) :
    (4 / 5 : ℝ) ≤ levelsAliasShape s q (covariance_centeredIndex (0 : Fin 4 → ZMod s)) := by
  have hs : (1 : ℝ) ≤ s := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne s)
  have hf (i : Fin 4) : (23 / 24 : ℝ) ≤ aliasFactor s (q i / s) := by
    have hqi := (covariance_coordinate_le_norm q i).trans hq
    have hfi : |q i / (s : ℝ)| ≤ Real.pi := by
      rw [abs_div, abs_of_pos (zero_lt_one.trans_le hs)]
      exact (div_le_self (abs_nonneg _) hs).trans (hqi.trans (by linarith only [Real.pi_gt_three]))
    have hsmall : |q i / 2| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right hqi (by norm_num)
    have hrecip := (levels_sinc_reciprocal (x := q i / (s : ℝ) / 2) (by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right hfi (by norm_num))).1
    rw [levels_aliasFactor_sinc (q i) hfi]
    exact (sinc_small_lower hsmall).trans
      (le_mul_of_one_le_right ((by norm_num : (0 : ℝ) ≤ 23 / 24).trans
        (sinc_small_lower hsmall)) hrecip)
  unfold levelsAliasShape
  simp only [levelsAliasAngle, levelsUnscaledAlias, covariance_centeredIndex, Pi.zero_apply,
    ZMod.valMinAbs_zero, Int.cast_zero, mul_zero, add_zero]
  calc
    _ ≤ ∏ _ : Fin 4, (23 / 24 : ℝ) := by norm_num
    _ ≤ _ := prod_le_prod₀ (by norm_num) (fun i _ => hf i)

end Phi44.Proofs
