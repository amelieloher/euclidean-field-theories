module

public import Phi44.Proofs.S1011.Cov.MomentumGeometry
public import Phi44.Statements.S7.BlockAveragePlaneWave
import Phi44.Proofs.S1011.Cov.ContinuousAliasMass
import Phi44.Proofs.S1011.Cov.TorusTests
import Mathlib.Analysis.Real.Pi.Bounds

/-! The weights in the momentum induction and the subtraction of the first
observation noise (paper lines 3091–3099 and 3107–3110). -/

namespace Phi44.Proofs

open Finset

/-- The squared alias form factor in the centered enumeration. -/
@[expose] public noncomputable def covariance_aliasSq {s : ℕ} (q : Fin 4 → ℝ)
    (k : Fin 4 → ZMod s) : ℝ := levelsAliasShape s q (covariance_centeredIndex k) ^ 2

/-- The observation multiplier in paper line 3065. -/
@[expose] public noncomputable def covariance_smoothing (p : Fin 4 → ℝ) : ℝ := 1 - omegaSymbol p / 64

/-- The coefficient of the dispersion-weighted error in paper line 3098. -/
@[expose] public noncomputable def covariance_sigma (s : ℕ) (q : Fin 4 → ℝ)
    (k : Fin 4 → ZMod s) : ℝ :=
  let p := covariance_centeredAlias s q k
  covariance_aliasSq q k * covariance_smoothing p ^ 2 / ((s : ℝ) ^ 2 * omegaSymbol p)

private theorem smoothing_bounds (p : Fin 4 → ℝ) :
    (3 / 4 : ℝ) ≤ covariance_smoothing p ∧ covariance_smoothing p ≤ 1 := by
  simpa only [covariance_torusSmoothing_eval, covariance_smoothing] using
    covariance_torusSmoothing_bounds (covariance_momentumQuotient p)

private theorem scaled_central_dispersion {s : ℕ} [NeZero s] (q : Fin 4 → ℝ) :
    (s : ℝ) ^ 2 * omegaSymbol (covariance_centeredAlias s q 0) ≤ euclidNorm q ^ 2 := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  rw [covariance_centeredAlias_zero]
  calc
    _ ≤ (s : ℝ) ^ 2 * euclidNorm ((s : ℝ)⁻¹ • q) ^ 2 :=
      mul_le_mul_of_nonneg_left (covariance_dispersion_upper _) (sq_nonneg _)
    _ = _ := by
      rw [covariance_euclidNorm_smul, abs_of_pos (inv_pos.mpr hs), mul_pow,
        ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs.ne', one_pow, one_mul]

/-- On the unit ball the central coefficient is at least 9/25. -/
public theorem covariance_sigma_central_lower {s : ℕ} [NeZero s] {q : Fin 4 → ℝ}
    (hq : euclidNorm q ≤ 1) (hω : 0 < omegaSymbol (covariance_centeredAlias s q 0)) :
    (9 / 25 : ℝ) ≤ covariance_sigma s q 0 := by
  have hnorm : 0 ≤ euclidNorm q := Real.sqrt_nonneg _
  have hs := scaled_central_dispersion (s := s) q
  have hs' : (s : ℝ) ^ 2 * omegaSymbol (covariance_centeredAlias s q 0) ≤ 1 :=
    hs.trans (by simpa only [one_pow] using pow_le_pow_left₀ hnorm hq 2)
  have hF := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 5)
    (covariance_central_shape_lower (s := s) hq) 2
  have hB := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (smoothing_bounds (covariance_centeredAlias s q (0 : Fin 4 → ZMod s))).1 2
  unfold covariance_sigma covariance_aliasSq
  apply (le_div_iff₀ (mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos s))) hω)).mpr
  calc
    _ ≤ 9 / 25 := mul_le_of_le_one_right (by norm_num) hs'
    _ = (4 / 5 : ℝ) ^ 2 * (3 / 4) ^ 2 := by norm_num
    _ ≤ _ := mul_le_mul hF hB (by norm_num) (sq_nonneg _)

/-- The single alias of level zero has a uniform lower bound even outside the
unit ball. -/
public theorem covariance_sigma_one_lower (hp : GaussianReference.planeWave.Stmt)
    {q : Fin 4 → ℝ} (hω : 0 < omegaSymbol (covariance_centeredAlias 1 q 0)) :
    (1 / 32 : ℝ) ≤ covariance_sigma 1 q 0 := by
  have hf := covariance_centered_mass hp (s := 1) (by decide) q
  rw [Fintype.sum_unique] at hf
  have hB := (smoothing_bounds (covariance_centeredAlias 1 q (0 : Fin 4 → ZMod 1))).1
  have hu : omegaSymbol (covariance_centeredAlias 1 q 0) ≤ 16 := by
    dsimp only [covariance_smoothing] at hB
    linarith only [hB]
  have hB' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) hB 2
  unfold covariance_sigma covariance_aliasSq
  rw [show (default : Fin 4 → ZMod 1) = 0 from Subsingleton.elim _ _] at hf
  dsimp only
  rw [hf, Nat.cast_one, one_pow, one_mul, one_mul]
  apply (le_div_iff₀ hω).mpr
  linarith only [hB', hu]

/-- The off-center coefficient, divided by the central coefficient, decays
quadratically in the unscaled alias radius. -/
public theorem covariance_sigma_offcenter {s : ℕ} [NeZero s] {q : Fin 4 → ℝ} {k : Fin 4 → ZMod s}
    (hp : covariance_centeredAlias s q k ∈ brillouinZone)
    (hr : 0 < euclidNorm (covariance_centeredAlias s q k))
    (hcentral : (9 / 25 : ℝ) ≤ covariance_sigma s q 0) :
    covariance_sigma s q k ≤
      8 * covariance_aliasSq q k / ((s : ℝ) * euclidNorm (covariance_centeredAlias s q k)) ^ 2 *
        covariance_sigma s q 0 := by
  let p := covariance_centeredAlias s q k
  let R := (s : ℝ) * euclidNorm p
  let F := covariance_aliasSq q k
  have hs : 0 < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  have hR : 0 < R := mul_pos hs hr
  have hF : 0 ≤ F := sq_nonneg _
  have hπ : (2 / 5 : ℝ) ≤ 4 / Real.pi ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
    have := Real.pi_lt_d2
    nlinarith only [this, mul_nonneg (sub_nonneg.mpr this.le) (show 0 ≤ Real.pi + 3.15 by positivity)]
  have hlow : (2 / 5 : ℝ) * R ^ 2 ≤ (s : ℝ) ^ 2 * omegaSymbol p := by
    rw [show R = (s : ℝ) * euclidNorm p from rfl, mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hπ (sq_nonneg _)).trans (covariance_dispersion_lower hp))
      (sq_nonneg _)
  have hden : 0 < (s : ℝ) ^ 2 * omegaSymbol p := (mul_pos (by norm_num) (sq_pos_of_pos hR)).trans_le hlow
  have hB := smoothing_bounds p
  have hB₀ : 0 ≤ covariance_smoothing p := (by norm_num : (0 : ℝ) ≤ 3 / 4).trans hB.1
  have hB₁ := pow_le_pow_left₀ hB₀ hB.2 2
  change F * covariance_smoothing p ^ 2 / _ ≤ 8 * F / R ^ 2 * _
  calc
    _ ≤ F / ((2 / 5 : ℝ) * R ^ 2) := by
      have hFB : F * covariance_smoothing p ^ 2 ≤ F := by
        simpa only [one_pow, mul_one] using mul_le_mul_of_nonneg_left hB₁ hF
      exact (div_le_div_of_nonneg_right hFB hden.le).trans
        (div_le_div_of_nonneg_left hF (mul_pos (by norm_num) (sq_pos_of_pos hR)) hlow)
    _ = 8 * F / R ^ 2 * (5 / 16) := by field_simp [hR.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((by norm_num : (5 / 16 : ℝ) ≤ 9 / 25).trans hcentral)
      (by positivity)

/-- Use the unit mass of the aliases to remove the noise term. The factor
(1 + m)² / b^(2m) is at most one. -/
public theorem covariance_remove_observation_noise
    (hp : GaussianReference.planeWave.Stmt) {b m : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b)
    {q : Fin 4 → ℝ} {ν A K u : ℝ} (hν : 0 < ν) (hK : 0 ≤ K)
    (hflow : |1 - ν⁻¹| ≤ K * (1 + (m : ℝ)) ^ 2 * u ^ 2)
    {G : (Fin 4 → ℝ) → ℝ} :
    let s := b ^ m
    let p (k : Fin 4 → ZMod s) := covariance_centeredAlias s q k
    (∀ k, 0 < omegaSymbol (p k)) →
    |(s : ℝ)⁻¹ ^ 2 * ∑ k : Fin 4 → ZMod s, covariance_aliasSq q k *
        (covariance_smoothing (p k) ^ 2 * G (p k) + covariance_smoothing (p k) / 64 -
          covariance_smoothing (p k) / (ν * omegaSymbol (p k)))| ≤ A * u ^ 2 →
    |∑ k : Fin 4 → ZMod s, covariance_sigma s q k * (omegaSymbol (p k) * G (p k) - ν⁻¹)| ≤
      (A + K / 64) * u ^ 2 := by
  intro s p hω h
  let : NeZero s := inferInstanceAs (NeZero (b ^ m))
  have hs : 0 < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  let N := (s : ℝ)⁻¹ ^ 2 * ((1 - ν⁻¹) / 64) *
    ∑ k : Fin 4 → ZMod s, covariance_aliasSq q k * covariance_smoothing (p k)
  have hmass₀ : 0 ≤ ∑ k : Fin 4 → ZMod s, covariance_aliasSq q k * covariance_smoothing (p k) :=
    sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) ((by norm_num : (0 : ℝ) ≤ 3 / 4).trans
      (smoothing_bounds (p k)).1)
  have hmass₁ : ∑ k : Fin 4 → ZMod s, covariance_aliasSq q k * covariance_smoothing (p k) ≤ 1 := by
    calc
      _ ≤ ∑ k : Fin 4 → ZMod s, covariance_aliasSq q k :=
        sum_le_sum fun k _ => mul_le_of_le_one_right (sq_nonneg _) (smoothing_bounds (p k)).2
      _ = 1 := covariance_centered_mass hp (ho.pow) q
  have hterm (k : Fin 4 → ZMod s) :
      (s : ℝ)⁻¹ ^ 2 * (covariance_aliasSq q k *
        (covariance_smoothing (p k) ^ 2 * G (p k) + covariance_smoothing (p k) / 64 -
          covariance_smoothing (p k) / (ν * omegaSymbol (p k)))) =
        covariance_sigma s q k * (omegaSymbol (p k) * G (p k) - ν⁻¹) +
          ((s : ℝ)⁻¹ ^ 2 * ((1 - ν⁻¹) / 64)) * (covariance_aliasSq q k * covariance_smoothing (p k)) := by
    let B := covariance_smoothing (p k)
    let w := omegaSymbol (p k)
    have hB : B = 1 - w / 64 := rfl
    change (s : ℝ)⁻¹ ^ 2 * (covariance_aliasSq q k * (B ^ 2 * G (p k) + B / 64 - B / (ν * w))) =
      covariance_aliasSq q k * B ^ 2 / ((s : ℝ) ^ 2 * w) * (w * G (p k) - ν⁻¹) +
        ((s : ℝ)⁻¹ ^ 2 * ((1 - ν⁻¹) / 64)) * (covariance_aliasSq q k * B)
    rw [hB]
    have hw : w ≠ 0 := (hω k).ne'
    field_simp [hs.ne', hν.ne', hw]
    ring
  rw [mul_sum] at h
  simp_rw [hterm] at h
  rw [sum_add_distrib, ← mul_sum] at h
  have hNs : |N| ≤ K / 64 * u ^ 2 := by
    have hs' : 1 + (m : ℝ) ≤ s := by
      have hh : m + 1 ≤ b ^ m := Nat.lt_pow_self (by omega : 1 < b)
      exact_mod_cast (show 1 + m ≤ s by omega)
    have hscale : (s : ℝ)⁻¹ ^ 2 * (1 + (m : ℝ)) ^ 2 ≤ 1 := by
      rw [← mul_pow]
      exact (pow_le_pow_left₀ (by positivity)
        ((inv_mul_le_iff₀ hs).mpr (by rwa [mul_one])) 2).trans_eq (one_pow _)
    dsimp only [N]
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_div,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 64), abs_of_nonneg hmass₀]
    calc
      _ ≤ (s : ℝ)⁻¹ ^ 2 * (|1 - ν⁻¹| / 64) := mul_le_of_le_one_right (by positivity) hmass₁
      _ ≤ (s : ℝ)⁻¹ ^ 2 * (K * (1 + (m : ℝ)) ^ 2 * u ^ 2 / 64) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hflow (by norm_num)) (sq_nonneg _)
      _ = ((s : ℝ)⁻¹ ^ 2 * (1 + (m : ℝ)) ^ 2) * (K * u ^ 2 / 64) := by ring
      _ ≤ _ := by
        calc
          _ ≤ 1 * (K * u ^ 2 / 64) := mul_le_mul_of_nonneg_right hscale (by positivity)
          _ = _ := by ring
  let S := ∑ k : Fin 4 → ZMod s, covariance_sigma s q k * (omegaSymbol (p k) * G (p k) - ν⁻¹)
  change |S + N| ≤ A * u ^ 2 at h
  calc
    |S| = |(S + N) - N| := by rw [add_sub_cancel_right]
    _ ≤ |S + N| + |N| := abs_sub _ _
    _ ≤ A * u ^ 2 + K / 64 * u ^ 2 := add_le_add h hNs
    _ = _ := by ring

end Phi44.Proofs
