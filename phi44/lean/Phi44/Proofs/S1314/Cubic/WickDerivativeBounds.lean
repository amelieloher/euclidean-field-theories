module

public import Phi44.Proofs.S1314.Cubic.LocalizedGradient
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Growth envelopes for a localized cubic gradient

The quadratic, linear, and constant entries of the gradient and its
derivatives satisfy a common growth bound, as used in line 4812.
-/

open Matrix Finset Real
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- An exponential bracket is at least the contribution with a
specified center. -/
public theorem cubic_envGrowth_anchor {n : ℕ} (a : Fin n → TorusSite N)
    (r : ℝ) (v : TorusSite N) (φ : TorusField N) :
    exp (-r * ∑ i, torusDist v (a i)) * ∑ z, exp (-r * torusDist v z + |φ z|) ≤ envGrowth r 1 a φ := by
  unfold envGrowth
  simpa only [Pi.one_apply, one_mul] using single_le_sum
    (f := fun x => exp (-r * ∑ i, torusDist x (a i)) * ∑ z, exp (-r * torusDist x z + |φ z|))
    (fun x _ => mul_nonneg (exp_nonneg _) (sum_nonneg fun _ _ => exp_nonneg _)) (mem_univ v)

private theorem abs_sq_le_exp (x : ℝ) : |x| ^ 2 ≤ 2 * exp |x| := by
  have hh := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) 2
  norm_num at hh
  rw [sq_abs]
  linarith only [hh]

private theorem abs_product_centered_le {V C : ℝ} (hV : 0 ≤ V) (hC : |C| ≤ V) (x y : ℝ) :
    |x * y - C| ≤ (2 + V) * (exp |x| + exp |y|) := by
  have hh : |x| * |y| ≤ (|x| ^ 2 + |y| ^ 2) / 2 := by nlinarith only [sq_nonneg (|x| - |y|)]
  have he (z : ℝ) : 1 ≤ exp |z| := Real.one_le_exp_iff.mpr (abs_nonneg _)
  calc
    _ ≤ |x| * |y| + |C| := by simpa only [abs_mul, abs_neg, sub_eq_add_neg] using abs_add_le (x * y) (-C)
    _ ≤ (exp |x| + exp |y|) + V := by linarith only [hh, hC, abs_sq_le_exp x, abs_sq_le_exp y]
    _ ≤ _ := by
      nlinarith only [mul_nonneg hV (sub_nonneg.mpr (he x)), mul_nonneg hV (exp_nonneg |y|),
        exp_nonneg |x|, exp_nonneg |y|]

/-- Local kernel control gives the three brackets of a cubic Wick
polynomial's gradient. The first index of each tuple is the gradient
site, so it can be contracted with the corresponding score index. -/
public theorem cubic_wick_gradient_envelopes
    (C : Matrix (TorusSite N) (TorusSite N) ℝ) (K : TorusSite N × TorusSite N × TorusSite N → ℝ)
    (h₁ : ∀ i j k, K (j, i, k) = K (i, j, k)) (h₂ : ∀ i j k, K (i, k, j) = K (i, j, k))
    {r B V : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hK : ∀ p, |K p| ≤ B / (N : ℝ) ^ 2 * exp (-r * cubicRelativeWeight p))
    (hC : ∀ i j, |C i j| ≤ V)
    (v i j : TorusSite N) (φ : TorusField N) :
    let F := cubicWickTensor C K
    let P := 6 * B * (1 + (2 + V) * coerciveExpMass r)
    |sitePartial v F φ| ≤ P / (N : ℝ) ^ 2 * envGrowth r 1 ![v] φ ∧
    |sitePartial i (sitePartial v F) φ| ≤ P / (N : ℝ) ^ 2 * envGrowth r 1 ![v, i] φ ∧
    |sitePartial j (sitePartial i (sitePartial v F)) φ| ≤ P / (N : ℝ) ^ 2 * envGrowth r 1 ![v, i, j] φ := by
  intro F P
  let w (a : TorusSite N) := exp (-r * torusDist v a)
  let W := ∑ a, w a
  let Z := ∑ a, w a * exp |φ a|
  let M := coerciveExpMass r
  let C₀ := B / (N : ℝ) ^ 2
  have hw (a : TorusSite N) : 0 ≤ w a := exp_nonneg _
  have hW : W ≤ M := coercive_sum_exp r hr v
  have hM : 0 ≤ M := (sum_nonneg fun a _ => hw a).trans hW
  have hC₀ : 0 ≤ C₀ := div_nonneg hB (sq_nonneg _)
  have hZ : 0 ≤ Z := sum_nonneg fun a _ => mul_nonneg (hw a) (exp_nonneg _)
  have hZ₁ : 1 ≤ Z := by
    have hh := single_le_sum (f := fun a => w a * exp |φ a|)
      (fun a _ => mul_nonneg (hw a) (exp_nonneg _)) (mem_univ v)
    have he : 1 ≤ w v * exp |φ v| := by
      simpa only [w, coercive_dist_self, mul_zero, exp_zero, one_mul] using
        (Real.one_le_exp_iff.mpr (abs_nonneg (φ v)))
    exact he.trans hh
  have heK (a b : TorusSite N) : |K (v, a, b)| ≤ C₀ * w a * w b := by
    simpa only [cubicRelativeWeight, mul_add, exp_add, w, C₀, mul_assoc] using hK (v, a, b)
  have hE {n : ℕ} (a : Fin n → TorusSite N) :
      exp (-r * ∑ j, torusDist v (a j)) * Z ≤ envGrowth r 1 a φ := by
    simpa only [Z, w, exp_add] using cubic_envGrowth_anchor a r v φ
  have hv : Z ≤ envGrowth r 1 ![v] φ := by
    simpa only [Fin.sum_univ_one, Matrix.cons_val_zero, coercive_dist_self, mul_zero, exp_zero, one_mul] using hE ![v]
  have hi : w i * Z ≤ envGrowth r 1 ![v, i] φ := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, coercive_dist_self, zero_add, w] using hE ![v, i]
  have hj : w i * w j * Z ≤ envGrowth r 1 ![v, i, j] φ := by
    have he : (∑ a : Fin 3, torusDist v (![v, i, j] a)) = torusDist v i + torusDist v j := by
      rw [Fin.sum_univ_three]
      change torusDist v v + torusDist v i + torusDist v j = _
      rw [coercive_dist_self, zero_add]
    simpa only [he, mul_add, exp_add, w] using hE ![v, i, j]
  have hP : 6 * C₀ ≤ P / (N : ℝ) ^ 2 := by
    dsimp only [P, C₀, M]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith only [mul_nonneg (mul_nonneg hB (show 0 ≤ 2 + V by positivity)) hM])
      (sq_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · have hh :
        |∑ a, ∑ b, K (v, a, b) * (φ a * φ b - C a b)| ≤ 2 * C₀ * (2 + V) * W * Z := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ a, ∑ b, C₀ * w a * w b * ((2 + V) * (exp |φ a| + exp |φ b|)) := by
          refine sum_le_sum fun a _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
          rw [abs_mul]
          exact mul_le_mul (heK a b) (abs_product_centered_le hV (hC a b) (φ a) (φ b))
            (abs_nonneg _) (by positivity)
        _ = _ := by
          have hp (a b : TorusSite N) :
              C₀ * w a * w b * ((2 + V) * (exp |φ a| + exp |φ b|)) =
                (C₀ * (2 + V)) * ((w a * exp |φ a|) * w b + w a * (w b * exp |φ b|)) := by ring
          simp_rw [hp]
          let J' (a : TorusSite N) := w a * exp |φ a|
          change (∑ a, ∑ b, (C₀ * (2 + V)) * (J' a * w b + w a * J' b)) = _
          simp only [mul_add, sum_add_distrib, ← sum_mul, ← mul_sum]
          change (C₀ * 2 + C₀ * V) * (Z * W) + (C₀ * 2 + C₀ * V) * (W * Z) = _
          ring
    rw [cubic_wickTensor_first C K h₁ h₂, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    refine (mul_le_mul_of_nonneg_left hh (by norm_num)).trans ?_
    have hd : 3 * (2 * C₀ * (2 + V) * W * Z) ≤ P / (N : ℝ) ^ 2 * Z := by
      have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW hZ)
        (show 0 ≤ 6 * C₀ * (2 + V) by positivity)
      have hpr : P / (N : ℝ) ^ 2 = 6 * C₀ * (1 + (2 + V) * M) := by dsimp [P, C₀, M]; ring
      rw [hpr]
      nlinarith only [ht, mul_nonneg hC₀ hZ]
    exact hd.trans (mul_le_mul_of_nonneg_left hv ((mul_nonneg (by norm_num) hC₀).trans hP))
  · have hh : |∑ z, K (v, i, z) * φ z| ≤ C₀ * w i * Z := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ z, C₀ * w i * w z * exp |φ z| := by
          refine sum_le_sum fun z _ => ?_
          rw [abs_mul]
          exact mul_le_mul (heK i z) ((le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans
            (Real.add_one_le_exp _)) (abs_nonneg _) (by positivity)
        _ = _ := by simp only [mul_assoc, ← mul_sum, Z]
    rw [cubic_wickTensor_second_entry C K h₁ h₂, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
    exact (mul_le_mul_of_nonneg_left hh (by norm_num)).trans ((by rw [mul_assoc, mul_assoc] :
      6 * (C₀ * w i * Z) = (6 * C₀) * (w i * Z)).le.trans
        ((mul_le_mul hP hi (mul_nonneg (hw i) hZ) ((mul_nonneg (by norm_num) hC₀).trans hP))))
  · rw [cubic_wickTensor_third_entry C K h₁ h₂, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
    refine (mul_le_mul_of_nonneg_left (heK i j) (by norm_num)).trans ?_
    rw [mul_assoc, ← mul_assoc 6 C₀]
    exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (mul_nonneg (hw i) (hw j)) hZ₁)
      (mul_nonneg (by norm_num) hC₀)).trans
      (mul_le_mul hP hj (by positivity) ((mul_nonneg (by norm_num) hC₀).trans hP))

end Phi44.Proofs
