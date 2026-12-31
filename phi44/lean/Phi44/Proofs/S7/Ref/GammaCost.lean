module

public import Phi44.Proofs.S7.Ref.WeightedForm
public import Phi44.Statements.S7.BlockAveragePlaneWave
import Phi44.Proofs.S7.Ref.ConstantMode
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Row cost of conjugating the conditional precision

Paper line 691. The exponentially localized reference precision and the
block Gram matrix both contribute at most a constant times `r² / b²`.
-/

open Matrix
open scoped Matrix

namespace Phi44.Proofs

private theorem refBlockGram_apply_nonneg (b N : ℕ) [NeZero b] [NeZero N] (x y : TorusSite (b * N)) :
    0 ≤ ((blockAvg b N)ᵀ * blockAvg b N) x y := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockAvg, Matrix.of_apply]
  exact Finset.sum_nonneg fun z _ => mul_nonneg (by split_ifs <;> positivity)
    (by split_ifs <;> positivity)

private theorem refBlockGram_support (b N : ℕ) [NeZero b] [NeZero N] {x y : TorusSite (b * N)}
    (h : 4 * (b : ℝ) ≤ (torusDist1 x y : ℝ)) :
    ((blockAvg b N)ᵀ * blockAvg b N) x y = 0 := by
  classical
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockAvg, Matrix.of_apply]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hx : inBlock b z x
  · have hy : ¬inBlock b z y := by
      intro hy
      have htri : (torusDist1 x y : ℝ) ≤ torusDist1 x (scaleSite b z) + torusDist1 (scaleSite b z) y := by
        exact_mod_cast torusDist1_triangle x (scaleSite b z) y
      rw [torusDist1_symm (scaleSite b z) y] at htri
      linarith only [h, htri, inBlock_dist1_lt z x hx, inBlock_dist1_lt z y hy]
    simp only [hx, hy, ite_true, ite_false, mul_zero]
  · simp only [hx, ite_false, zero_mul]

private theorem ref_exp_absorb_sq {a : ℝ} (ha : 0 < a) {d : ℝ} (hd : 0 ≤ d) :
    d ^ 2 * Real.exp (-(a / 4) * d) ≤ (16 / a) ^ 2 * Real.exp (-(a / 8) * d) := by
  have ha16 : 0 < a / 16 := by positivity
  have he : a / 16 * d ≤ Real.exp (a / 16 * d) := by
    linarith only [Real.add_one_le_exp (a / 16 * d)]
  have he' : d ≤ (16 / a) * Real.exp (a / 16 * d) := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ ha).mpr (by linarith only [he])
  have hs := pow_le_pow_left₀ hd he' 2
  rw [mul_pow, ← Real.exp_nat_mul] at hs
  calc
    _ ≤ ((16 / a) ^ 2 * Real.exp ((2 : ℝ) * (a / 16 * d))) * Real.exp (-(a / 4) * d) :=
      mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- Uniform quadratic row-cost estimate for the sum of an exponentially
localized matrix and the block Gram matrix. -/
public theorem refGamma_row_cost (hp : GaussianReference.planeWave.Stmt)
    {a M : ℝ} (ha : 0 < a) (hM : 0 < M) :
    ∃ D > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N], Odd b →
      ∀ P : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ,
        (∀ x y, |P x y| ≤ M * Real.exp (-a * torusDist x y)) →
      ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 → r ≤ a / 4 →
        ∀ (o x : TorusSite (b * N)),
          let ψ (y : TorusSite (b * N)) := (r / b) * (torusDist1 y o : ℝ)
          ∑ y, |(P + (blockAvg b N)ᵀ * blockAvg b N) x y| *
            (Real.cosh (ψ x - ψ y) - 1) ≤ D * (r / b) ^ 2 := by
  obtain ⟨L, hL, hsum⟩ := torusDist1_exp_row_le (show 0 < a / 8 by positivity)
  let Dp := M / 2 * (16 / a) ^ 2 * L
  let Dt := 8 * Real.exp 4
  refine ⟨Dp + Dt, by dsimp [Dp, Dt]; positivity, ?_⟩
  intro b N _ _ hb P hP r hr hr1 hra o x ψ
  let T := (blockAvg b N)ᵀ * blockAvg b N
  let W (y : TorusSite (b * N)) := Real.cosh (ψ x - ψ y) - 1
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hb1 : (1 : ℝ) ≤ b := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne b)
  have hrb : 0 ≤ r / b := div_nonneg hr hb'.le
  have hψ (y : TorusSite (b * N)) :
      |ψ x - ψ y| ≤ (r / b) * (torusDist1 x y : ℝ) := by
    simp only [ψ, ← mul_sub, abs_mul, abs_of_nonneg hrb]
    exact mul_le_mul_of_nonneg_left (abs_torusDist1_sub_le x y o) hrb
  have hW (y : TorusSite (b * N)) : 0 ≤ W y := sub_nonneg.mpr (Real.one_le_cosh _)
  have htermP (y : TorusSite (b * N)) :
      |P x y| * W y ≤ (M / 2 * (16 / a) ^ 2 * (r / b) ^ 2) *
        Real.exp (-(a / 8) * (torusDist1 x y : ℝ)) := by
    let d := (torusDist1 x y : ℝ)
    have hd : 0 ≤ d := Nat.cast_nonneg _
    have hd2 : (ψ x - ψ y) ^ 2 ≤ (r / b) ^ 2 * d ^ 2 := by
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hψ y) 2
    have hex : |ψ x - ψ y| ≤ (a / 4) * d :=
      (hψ y).trans (mul_le_mul_of_nonneg_right ((div_le_self hr hb1).trans hra) hd)
    have hdecay : |P x y| ≤ M * Real.exp (-(a / 2) * d) :=
      (hP x y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        nlinarith only [mul_le_mul_of_nonneg_left (torusDist1_le_two_dist x y) ha.le])) hM.le)
    have hcost : W y ≤ ((r / b) ^ 2 * d ^ 2 / 2) * Real.exp ((a / 4) * d) :=
      (ref_cosh_sub_one_le _).trans (mul_le_mul (div_le_div_of_nonneg_right hd2 (by norm_num))
        (Real.exp_le_exp.mpr hex) (Real.exp_pos _).le (by positivity))
    calc
      _ ≤ (M * Real.exp (-(a / 2) * d)) *
          ((r / b) ^ 2 * d ^ 2 / 2 * Real.exp ((a / 4) * d)) :=
        mul_le_mul hdecay hcost (hW y) (by positivity)
      _ = (M / 2 * (r / b) ^ 2) * (d ^ 2 * Real.exp (-(a / 4) * d)) := by
        rw [show -(a / 4) * d = -(a / 2) * d + (a / 4) * d by ring, Real.exp_add]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (ref_exp_absorb_sq ha hd) (by positivity)).trans_eq (by ring)
  have htermT (y : TorusSite (b * N)) :
      |T x y| * W y ≤ 8 * Real.exp 4 * r ^ 2 * T x y := by
    have hnonneg : 0 ≤ T x y := refBlockGram_apply_nonneg b N x y
    rw [abs_of_nonneg hnonneg]
    by_cases h : 4 * (b : ℝ) ≤ (torusDist1 x y : ℝ)
    · have hzero : T x y = 0 := refBlockGram_support b N h
      rw [hzero, zero_mul, mul_zero]
    · have hsmall : |ψ x - ψ y| ≤ 4 * r := by
        calc
          _ ≤ (r / b) * (torusDist1 x y : ℝ) := hψ y
          _ ≤ (r / b) * (4 * (b : ℝ)) := mul_le_mul_of_nonneg_left (le_of_not_ge h) hrb
          _ = _ := by field_simp
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hsmall 2
      rw [sq_abs, mul_pow] at hsq
      have hex : Real.exp |ψ x - ψ y| ≤ Real.exp 4 := Real.exp_le_exp.mpr
        (hsmall.trans (by linarith only [hr1]))
      have hh := (ref_cosh_sub_one_le (ψ x - ψ y)).trans
        (mul_le_mul (div_le_div_of_nonneg_right hsq (by norm_num)) hex (Real.exp_pos _).le (by positivity))
      have hc : W y ≤ 8 * Real.exp 4 * r ^ 2 := by
        convert hh using 1
        ring
      rw [mul_comm (T x y)]
      exact mul_le_mul_of_nonneg_right hc (refBlockGram_apply_nonneg b N x y)
  have hsumP : ∑ y, |P x y| * W y ≤ Dp * (r / b) ^ 2 := by
    refine (Finset.sum_le_sum (fun y _ => htermP y)).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hsum (b * N) x) (by positivity)).trans_eq (by
      dsimp only [Dp]; ring)
  have hsumT : ∑ y, |T x y| * W y ≤ Dt * (r / b) ^ 2 := by
    refine (Finset.sum_le_sum (fun y _ => htermT y)).trans_eq ?_
    rw [← Finset.mul_sum, blockAvg_gram_row_sum hp b N hb x]
    dsimp only [Dt]
    rw [div_pow]
    ring
  calc
    _ ≤ ∑ y, (|P x y| * W y + |T x y| * W y) := Finset.sum_le_sum fun y _ => by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (abs_add_le ..) (hW y)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, add_mul]
      exact add_le_add hsumP hsumT

end Phi44.Proofs
