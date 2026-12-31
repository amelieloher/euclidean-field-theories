module

public import Phi44.Defs.S7.Reference
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Real dispersion estimates for consecutive levels

The quadratic approximation and the lower bound in paper lines 654 and 755 are used
together, so the estimate on the covariance remains uniform at the zero momentum.
-/

public section

open Finset

namespace Phi44.Proofs

private theorem levels_omega_sin (p : Fin 4 → ℝ) :
    omegaSymbol p = ∑ i, 4 * Real.sin (p i / 2) ^ 2 := by
  apply sum_congr rfl
  intro i _
  rw [show p i = 2 * (p i / 2) by ring, Real.cos_two_mul_eq_one_sub]
  ring_nf

private theorem levels_omega_bounds (p : Fin 4 → ℝ) :
    0 ≤ omegaSymbol p ∧ omegaSymbol p ≤ 16 ∧ omegaSymbol p ≤ ∑ i, p i ^ 2 := by
  rw [levels_omega_sin]
  refine ⟨sum_nonneg (fun _ _ => by positivity), ?_, ?_⟩
  · have h : ∑ i : Fin 4, 4 * Real.sin (p i / 2) ^ 2 ≤ ∑ _ : Fin 4, (4 : ℝ) := by
      apply sum_le_sum
      intro i _
      have h := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (Real.abs_sin_le_one (p i / 2))
      rw [sq_abs] at h
      linarith only [h]
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
      show (4 : ℝ) * 4 = 16 by norm_num] using h
  · exact sum_le_sum fun i _ => by linarith only [Real.sin_sq_le_sq (x := p i / 2)]

private theorem levels_omega_lower (p : Fin 4 → ℝ) (hp : ∀ i, |p i| ≤ Real.pi) :
    (4 / Real.pi ^ 2) * (∑ i, p i ^ 2) ≤ omegaSymbol p := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have h := Real.cos_le_one_sub_mul_cos_sq (hp i)
  calc
    _ = 2 * (2 / Real.pi ^ 2 * p i ^ 2) := by ring
    _ ≤ _ := by linarith only [h]

private theorem abs_sin_sq_sub_sq (x : ℝ) :
    |Real.sin x ^ 2 - x ^ 2| ≤ |x| ^ 4 / 3 := by
  rw [show Real.sin x ^ 2 - x ^ 2 = (Real.sin x - x) * (Real.sin x + x) by ring, abs_mul]
  have h₁ : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
    rw [abs_sub_comm]
    exact Real.abs_sub_sin_le x
  have h₂ : |Real.sin x + x| ≤ 2 * |x| := (abs_add_le ..).trans (by linarith [Real.abs_sin_le_abs (x := x)])
  calc
    _ ≤ (|x| ^ 3 / 6) * (2 * |x|) := mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
    _ = _ := by ring

private theorem levels_omega_error (p : Fin 4 → ℝ) :
    |omegaSymbol p - ∑ i, p i ^ 2| ≤ (∑ i, p i ^ 2) ^ 2 / 12 := by
  have he (i : Fin 4) : |4 * Real.sin (p i / 2) ^ 2 - p i ^ 2| ≤ (p i ^ 2) ^ 2 / 12 := by
    have h := abs_sin_sq_sub_sq (p i / 2)
    rw [show 4 * Real.sin (p i / 2) ^ 2 - p i ^ 2 =
        4 * (Real.sin (p i / 2) ^ 2 - (p i / 2) ^ 2) by ring, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq ?_
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hp : |p i| ^ 4 = (p i ^ 2) ^ 2 := by
      calc
        _ = (|p i| ^ 2) ^ 2 := by ring
        _ = _ := by rw [sq_abs]
    rw [div_pow, hp]
    ring
  let S := ∑ i, p i ^ 2
  have hS (i : Fin 4) : p i ^ 2 ≤ S := single_le_sum (f := fun i => p i ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [levels_omega_sin, ← sum_sub_distrib]
  calc
    _ ≤ ∑ i, |4 * Real.sin (p i / 2) ^ 2 - p i ^ 2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (p i ^ 2 * S) / 12 := by
      apply sum_le_sum
      intro i _
      apply (he i).trans
      rw [pow_two (p i ^ 2)]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hS i) (sq_nonneg _)) (by norm_num)
    _ = _ := by simp only [← sum_div, ← sum_mul, S, pow_two]

/-- Comparison of the lattice dispersion including the smoothing factor with the
quadratic dispersion, for a real alias in the closed fine reciprocal cube. -/
theorem levels_dispersion (s : ℝ) (hs : 0 < s) (r : Fin 4 → ℝ) (hr : ∀ i, |r i / s| ≤ Real.pi) :
    let V := s ^ 2 * omegaSymbol (fun i => r i / s) / (1 - omegaSymbol (fun i => r i / s) / 64)
    let R := ∑ i, r i ^ 2
    (4 / Real.pi ^ 2) * R ≤ V ∧ V ≤ (4 / 3) * R ∧ |V - R| ≤ R ^ 2 / (8 * s ^ 2) := by
  let p : Fin 4 → ℝ := fun i => r i / s
  let ω := omegaSymbol p
  let R := ∑ i, r i ^ 2
  have hsum : ∑ i, p i ^ 2 = R / s ^ 2 := by simp only [p, R, div_pow, sum_div]
  obtain ⟨hω, hω₁, hω₂⟩ := levels_omega_bounds p
  have hω₂' : s ^ 2 * ω ≤ R := by
    rw [hsum] at hω₂
    simpa only [mul_comm (s ^ 2)] using (le_div_iff₀ (sq_pos_of_pos hs)).mp hω₂
  have hlo := levels_omega_lower p hr
  rw [hsum, ← mul_div_assoc] at hlo
  have hlo' : 4 / Real.pi ^ 2 * R ≤ s ^ 2 * ω := by
    have h := (div_le_iff₀ (sq_pos_of_pos hs)).mp hlo
    simpa only [mul_comm (s ^ 2)] using h
  let B := 1 - ω / 64
  have hB : 3 / 4 ≤ B := by dsimp [B]; linarith only [hω₁]
  have hB₀ : 0 < B := by linarith only [hB]
  have hB₁ : B ≤ 1 := by dsimp [B]; linarith only [hω]
  change _ ≤ s ^ 2 * ω / B ∧ _ ≤ _ ∧ |s ^ 2 * ω / B - R| ≤ _
  refine ⟨hlo'.trans ((le_div_iff₀ hB₀).mpr (mul_le_of_le_one_right (by positivity) hB₁)), ?_, ?_⟩
  · calc
      _ ≤ R / (3 / 4) := div_le_div_of_nonneg_right hω₂' hB₀.le |>.trans
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) hB)
      _ = _ := by ring
  have hTaylor := levels_omega_error p
  rw [hsum] at hTaylor
  have hTaylor' : |s ^ 2 * ω - R| ≤ R ^ 2 / (12 * s ^ 2) := by
    calc
      _ = s ^ 2 * |ω - R / s ^ 2| := by
        rw [← abs_of_nonneg (sq_nonneg s), ← abs_mul, abs_sq]
        congr 1
        field_simp [hs.ne']
      _ ≤ s ^ 2 * ((R / s ^ 2) ^ 2 / 12) := mul_le_mul_of_nonneg_left hTaylor (sq_nonneg _)
      _ = _ := by field_simp [hs.ne']
  have hSmoothing : |s ^ 2 * ω / B - s ^ 2 * ω| ≤ R ^ 2 / (48 * s ^ 2) := by
    have hEq : s ^ 2 * ω / B - s ^ 2 * ω = s ^ 2 * ω ^ 2 / (64 * B) := by
      calc
        _ = s ^ 2 * ω * (1 - B) / B := by field_simp [hB₀.ne']
        _ = _ := by
          rw [show 1 - B = ω / 64 by dsimp [B]; ring]
          ring_nf
    rw [hEq, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (s ^ 2 * ω) ^ 2 / (48 * s ^ 2) := by
        apply (div_le_iff₀ (by positivity : 0 < 64 * B)).mpr
        have h := mul_le_mul_of_nonneg_left hB (sq_nonneg ω)
        field_simp [hs.ne']
        nlinarith only [h]
      _ ≤ _ := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hω₂' 2) (by positivity)
  have hsplit := abs_add_le (s ^ 2 * ω / B - s ^ 2 * ω) (s ^ 2 * ω - R)
  rw [sub_add_sub_cancel] at hsplit
  refine hsplit.trans ((add_le_add hSmoothing hTaylor').trans ?_)
  have hbase : 0 ≤ R ^ 2 / s ^ 2 := by positivity
  calc
    R ^ 2 / (48 * s ^ 2) + R ^ 2 / (12 * s ^ 2) = (5 / 48) * (R ^ 2 / s ^ 2) := by ring
    _ ≤ (1 / 8) * (R ^ 2 / s ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) hbase
    _ = _ := by ring

/-- The reciprocal denominator comparison includes the constant mode, with an error
uniform as the positive mass tends to zero (paper line 767). -/
theorem levels_reciprocal_dispersion (s : ℝ) (hs : 0 < s) (r : Fin 4 → ℝ)
    (hr : ∀ i, |r i / s| ≤ Real.pi) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : 0 < t) :
    let V := s ^ 2 * omegaSymbol (fun i => r i / s) / (1 - omegaSymbol (fun i => r i / s) / 64)
    let R := ∑ i, r i ^ 2
    let A := ν * V + t
    R / 8 + t ≤ A ∧ A ≤ (8 / 3) * R + t ∧ |A⁻¹ - (ν * R + t)⁻¹| ≤ 4 / s ^ 2 := by
  let V := s ^ 2 * omegaSymbol (fun i => r i / s) / (1 - omegaSymbol (fun i => r i / s) / 64)
  let R := ∑ i, r i ^ 2
  let A := ν * V + t
  let Ainf := ν * R + t
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hν₀ : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν.1
  obtain ⟨hl, hu, he⟩ := levels_dispersion s hs r hr
  change _ ≤ V at hl
  change V ≤ (4 / 3) * R at hu
  change |V - R| ≤ R ^ 2 / (8 * s ^ 2) at he
  have hV : 0 ≤ V := (mul_nonneg (by positivity) hR).trans hl
  have hc : (1 / 8 : ℝ) ≤ 1 / 2 * (4 / Real.pi ^ 2) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < Real.pi ^ 2)).mpr
    nlinarith only [pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2]
  have hA₁ : R / 8 + t ≤ A := by
    have h := mul_le_mul_of_nonneg_right hc hR
    suffices R / 8 ≤ ν * V by exact add_le_add_left this t
    calc
      _ ≤ 1 / 2 * ((4 / Real.pi ^ 2) * R) := by linarith only [h]
      _ ≤ _ := mul_le_mul hν.1 hl (by positivity) hν₀
  have hA₂ : A ≤ 8 / 3 * R + t := by
    apply add_le_add_left _ t
    calc
      ν * V ≤ 2 * ((4 / 3) * R) := mul_le_mul hν.2 hu hV (by norm_num)
      _ = _ := by ring
  have hA : 0 < A := (by positivity : 0 < R / 8 + t).trans_le hA₁
  have hAinf : 0 < Ainf := by dsimp [Ainf]; positivity
  refine ⟨hA₁, hA₂, ?_⟩
  change |A⁻¹ - Ainf⁻¹| ≤ _
  rw [show A⁻¹ - Ainf⁻¹ = (Ainf - A) / (A * Ainf) by field_simp [hA.ne', hAinf.ne'],
    abs_div, abs_of_pos (mul_pos hA hAinf), abs_sub_comm]
  apply (div_le_iff₀ (mul_pos hA hAinf)).mpr
  have hdiff : |A - Ainf| ≤ R ^ 2 / (4 * s ^ 2) := by
    rw [show A - Ainf = ν * (V - R) by dsimp [A, Ainf]; ring, abs_mul, abs_of_nonneg hν₀]
    exact (mul_le_mul hν.2 he (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  refine hdiff.trans ?_
  have hprod : R / 8 * (R / 2) ≤ A * Ainf := by
    apply mul_le_mul (le_add_of_nonneg_right ht.le |>.trans hA₁) _ (by positivity) hA.le
    have h := mul_le_mul_of_nonneg_right hν.1 hR
    dsimp [Ainf]
    linarith only [h, ht]
  calc
    _ = (4 / s ^ 2) * (R / 8 * (R / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)

end Phi44.Proofs
