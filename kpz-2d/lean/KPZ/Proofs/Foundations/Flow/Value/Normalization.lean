module

public import KPZ.Proofs.Foundations.Flow.Value.Log
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum

/-!
# Scalar normalization of the weighted drift

The product test carries a factor of the mass for each sampled position.
Multiplying the value test by the reciprocal power removes those factors,
as in the proof of Lemma 5.2.
-/

public noncomputable section

open Set
open scoped ContDiff

namespace KPZ.Foundations.Value

@[expose] def normalizedOnLog (n : ℕ) (G : ℝ → ℝ) (y : ℝ) : ℝ :=
  G y * Real.exp (-(n : ℝ) * y)

@[expose] def normalizedTest (n : ℕ) (G : ℝ → ℝ) (m : Fin 1 → ℝ) : ℝ :=
  normalizedOnLog n G (logMass m 0)

private theorem normalizedOnLog_contDiff (n : ℕ) {G : ℝ → ℝ} (hG : ContDiff ℝ 3 G) :
    ContDiff ℝ 3 (normalizedOnLog n G) :=
  hG.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

private theorem iteratedDeriv_normalizedOnLog (n : ℕ) {G : ℝ → ℝ} (hG : ContDiff ℝ 3 G)
    {j : ℕ} (hj : j ≤ 3) (y : ℝ) :
    iteratedDeriv j (normalizedOnLog n G) y =
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * iteratedDeriv i G y *
        ((-(n : ℝ)) ^ (j - i) * Real.exp (-(n : ℝ) * y)) := by
  let e (x : ℝ) := Real.exp (-(n : ℝ) * x)
  have he : ContDiff ℝ 3 e := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  change iteratedDeriv j (fun x => G x * e x) y = _
  rw [iteratedDeriv_fun_mul ((hG.of_le (by exact_mod_cast hj)).contDiffAt)
    ((he.of_le (by exact_mod_cast hj)).contDiffAt)]
  simp only [e, iteratedDeriv_exp_const_mul]

private theorem normalizedOnLog_bound (n : ℕ) {G : ℝ → ℝ} (hG : ContDiff ℝ 3 G)
    {C N : ℝ} (hB : ∀ j ≤ 3, ∀ y, |iteratedDeriv j G y| ≤ C * Real.exp (N * |y|))
    {j : ℕ} (hj : j ≤ 3) (y : ℝ) :
    |iteratedDeriv j (normalizedOnLog n G) y| ≤
      (8 * |C| * (1 + n) ^ 3) * Real.exp ((max 0 N + n) * |y|) := by
  rw [iteratedDeriv_normalizedOnLog n hG hj]
  let P := (1 + (n : ℝ)) ^ 3
  let E := |C| * P * Real.exp ((max 0 N + n) * |y|)
  have hN (i : ℕ) (hi : i ≤ 3) : |iteratedDeriv i G y| ≤ |C| * Real.exp (max 0 N * |y|) := by
    refine (hB i hi y).trans ?_
    gcongr
    · exact le_abs_self C
    · exact le_max_right _ _
  have hExp : Real.exp (-(n : ℝ) * y) ≤ Real.exp ((n : ℝ) * |y|) := by
    rw [Real.exp_le_exp, neg_mul]
    simpa only [mul_neg] using mul_le_mul_of_nonneg_left (neg_le_abs y) (Nat.cast_nonneg n)
  have hPow (i : ℕ) : |-(n : ℝ)| ^ (j - i) ≤ P := by
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith : (n : ℝ) ≤ 1 + n) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg n)) (by omega))
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), |(j.choose i : ℝ) * iteratedDeriv i G y *
        ((-(n : ℝ)) ^ (j - i) * Real.exp (-(n : ℝ) * y))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * E := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ 3 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hj
      simp only [abs_mul, Nat.abs_cast, abs_pow, abs_of_nonneg (Real.exp_pos _).le]
      calc
        _ ≤ ((j.choose i : ℝ) * (|C| * Real.exp (max 0 N * |y|))) *
            (P * Real.exp ((n : ℝ) * |y|)) := by
          gcongr
          · exact hN i hi'
          · exact hPow i
        _ = _ := by
          unfold E
          rw [add_mul, Real.exp_add]
          ring
    _ = (2 : ℝ) ^ j * E := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := by
      calc
        _ ≤ 8 * E := mul_le_mul_of_nonneg_right
          (by simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj) (by positivity)
        _ = _ := by unfold E P; ring

theorem normalizedTest_admissible (n : ℕ) {G : ℝ → ℝ} (hG : ContDiff ℝ 3 G)
    (hGrowth : ∃ C N : ℝ, ∀ j ≤ 3, ∀ y, |iteratedDeriv j G y| ≤ C * Real.exp (N * |y|)) :
    ContDiffOn ℝ 3 (normalizedTest n G) {m | ∀ a, 0 < m a} ∧
    ∃ (C : ℝ) (N : ℕ), ∀ j ≤ 3, ∀ m : Fin 1 → ℝ, (∀ a, 0 < m a) →
      ‖iteratedFDeriv ℝ j (normalizedTest n G) m‖ ≤ C * (1 + ∑ a, (m a + (m a)⁻¹)) ^ N := by
  let L : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let g := normalizedOnLog n G
  have hg := normalizedOnLog_contDiff n hG
  change _ ∧ ∃ (C : ℝ) (N : ℕ), ∀ j ≤ 3, ∀ m : Fin 1 → ℝ, (∀ a, 0 < m a) →
    ‖iteratedFDeriv ℝ j ((g ∘ L) ∘ logMass) m‖ ≤ C * (1 + ∑ a, (m a + (m a)⁻¹)) ^ N
  obtain ⟨C,N,hB⟩ := hGrowth
  refine logMass_comp 1 (hg.comp L.contDiff) ⟨8 * |C| * (1 + n) ^ 3, max 0 N + n, ?_⟩
  intro j hj y
  rw [L.iteratedFDeriv_comp_right hg y (by exact_mod_cast hj)]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro u
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, smul_eq_mul, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, Finset.abs_prod]
  have hu : ∏ i, |L (u i)| ≤ ∏ i, ‖u i‖ :=
    Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => norm_le_pi_norm (u i) 0
  have hy : |L y| ≤ ‖y‖ := norm_le_pi_norm y 0
  calc
    _ ≤ (∏ i, ‖u i‖) * ((8 * |C| * (1 + n) ^ 3) * Real.exp ((max 0 N + n) * |L y|)) :=
      mul_le_mul hu (normalizedOnLog_bound n hG hB hj _) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [mul_comm (∏ i, ‖u i‖)]
      gcongr

private theorem normalizedOnLog_deriv (n : ℕ) {G : ℝ → ℝ} (hG : ContDiff ℝ 3 G) (y : ℝ) :
    iteratedDeriv 1 (normalizedOnLog n G) y =
      (deriv G y - n * G y) * Real.exp (-(n : ℝ) * y) := by
  rw [iteratedDeriv_normalizedOnLog n hG (by decide : 1 ≤ 3)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_zero,
    iteratedDeriv_one]
  norm_num
  ring

private theorem normalizedOnLog_deriv_two (n : ℕ) {G : ℝ → ℝ} (hG : ContDiff ℝ 3 G) (y : ℝ) :
    iteratedDeriv 2 (normalizedOnLog n G) y =
      (iteratedDeriv 2 G y - 2 * n * deriv G y + (n : ℝ) ^ 2 * G y) *
        Real.exp (-(n : ℝ) * y) := by
  rw [iteratedDeriv_normalizedOnLog n hG (by decide : 2 ≤ 3)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_zero,
    iteratedDeriv_one]
  norm_num
  ring

theorem normalizedTest_at_exp (n : ℕ) {G : ℝ → ℝ} (hG : ContDiff ℝ 3 G) (y : ℝ) :
    let m : Fin 1 → ℝ := fun _ => Real.exp y
    normalizedTest n G m * (Real.exp y) ^ n = G y ∧
    fderiv ℝ (normalizedTest n G) m (Pi.single 0 1) * (Real.exp y) ^ (n + 1) =
      deriv G y - n * G y ∧
    iteratedFDeriv ℝ 2 (normalizedTest n G) m ![Pi.single 0 1, Pi.single 0 1] *
        (Real.exp y) ^ (n + 2) =
      iteratedDeriv 2 G y - (2 * n + 1) * deriv G y + n * (n + 1) * G y := by
  let m : Fin 1 → ℝ := fun _ => Real.exp y
  let L : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let g := normalizedOnLog n G
  have hg := normalizedOnLog_contDiff n hG
  have hlog : logMass m = fun _ => y := funext fun _ => Real.log_exp _
  have hD1 := L.iteratedFDeriv_comp_right hg (fun _ => y) (i := 1) (by norm_num)
  have hD2 := L.iteratedFDeriv_comp_right hg (fun _ => y) (i := 2) (by norm_num)
  have hd1 : fderiv ℝ (g ∘ L) (fun _ => y) (Pi.single 0 1) = iteratedDeriv 1 g y := by
    rw [← iteratedFDeriv_one_apply (fun _ => Pi.single 0 1), hD1,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
    simp [L, g]
  have hd2 : iteratedFDeriv ℝ 2 (g ∘ L) (fun _ => y) ![Pi.single 0 1, Pi.single 0 1] =
      iteratedDeriv 2 g y := by
    rw [hD2, ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
    simp [L, g, Fin.prod_univ_two]
  have hcancel : Real.exp (-(n : ℝ) * y) * (Real.exp y) ^ n = 1 := by
    rw [neg_mul, ← Real.exp_nat_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  dsimp only
  constructor
  · change (G (Real.log (Real.exp y)) * Real.exp (-(n : ℝ) * Real.log (Real.exp y))) * _ = _
    rw [Real.log_exp, mul_assoc, hcancel, mul_one]
  constructor
  · change fderiv ℝ ((g ∘ L) ∘ logMass) m (Pi.single 0 1) * _ = _
    rw [fderiv_logMass_comp (hg.comp L.contDiff) (fun _ => Real.exp_pos y), hlog,
      hd1, normalizedOnLog_deriv n hG, pow_succ]
    have hn := Real.exp_ne_zero y
    change (Real.exp y)⁻¹ * ((_ - _) * _) * ((Real.exp y)^n * Real.exp y) = _
    calc
      _ = (deriv G y - n * G y) * (Real.exp (-(n : ℝ) * y) * (Real.exp y)^n) := by
        field_simp
      _ = _ := by rw [hcancel, mul_one]
  · change iteratedFDeriv ℝ 2 ((g ∘ L) ∘ logMass) m ![Pi.single 0 1, Pi.single 0 1] * _ = _
    rw [iteratedFDeriv_two_logMass_comp (hg.comp L.contDiff) (fun _ => Real.exp_pos y),
      hlog, hd1, hd2, normalizedOnLog_deriv_two n hG, normalizedOnLog_deriv n hG]
    simp only [ite_true, pow_add]
    have hn := Real.exp_ne_zero y
    calc
      _ = (iteratedDeriv 2 G y - (2 * n + 1) * deriv G y + n * (n + 1) * G y) *
          (Real.exp (-(n : ℝ) * y) * (Real.exp y)^n) := by
        field_simp
        ring
      _ = _ := by rw [hcancel, mul_one]

end KPZ.Foundations.Value
