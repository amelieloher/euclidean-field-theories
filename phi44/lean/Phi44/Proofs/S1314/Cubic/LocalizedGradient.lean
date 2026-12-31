module

public import Phi44.Proofs.S1314.Cubic.TensorDifferential
public import Phi44.Proofs.S1314.Cubic.SourceLocalization
public import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-!
# Local gradient estimates for the cubic resolvent

A fixed gradient entry is quadratic in the field. Its rescaled square
has a uniformly summable star bound, and the degree-two Wick means
control its expectation as in lines 4810 and 4819.
-/

open Matrix MeasureTheory Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- A bound on the means of quadratic Wick products controls the
expected gradient of the cubic polynomial. -/
public theorem cubic_localized_grad_mean (C : Matrix (TorusSite N) (TorusSite N) ℝ)
    (K : TorusSite N × TorusSite N × TorusSite N → ℝ)
    (h₁ : ∀ i j k, K (j, i, k) = K (i, j, k)) (h₂ : ∀ i j k, K (i, k, j) = K (i, j, k))
    {r B e : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (he : 0 ≤ e)
    (hK : ∀ p, |K p| ≤ B / (N : ℝ) ^ 2 * Real.exp (-r * cubicRelativeWeight p))
    (μ : Measure (TorusField N))
    (hμ : ∀ i j, Integrable (fun φ => φ i * φ j - C i j) μ ∧
      |∫ φ, φ i * φ j - C i j ∂μ| ≤ e) (x : TorusSite N) :
    |∫ φ, sitePartial x (cubicWickTensor C K) φ ∂μ| ≤
      (3 * B * coerciveExpMass r ^ 2 * e) / (N : ℝ) ^ 2 := by
  let w (i : TorusSite N) := Real.exp (-r * torusDist x i)
  have hw (i : TorusSite N) : 0 ≤ w i := Real.exp_nonneg _
  have hwB : (∑ i, w i) ≤ coerciveExpMass r := coercive_sum_exp r hr x
  have hK' (i j : TorusSite N) : |K (x, i, j)| ≤ (B / (N : ℝ) ^ 2) * w i * w j := by
    refine (hK (x, i, j)).trans_eq ?_
    simp only [cubicRelativeWeight, mul_add, Real.exp_add, w, mul_assoc]
  simp_rw [cubic_wickTensor_first C K h₁ h₂ x]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ fun j _ => (hμ i j).1.const_mul _)]
  simp_rw [integral_finsetSum _ (fun j (_ : j ∈ (univ : Finset _)) => (hμ _ j).1.const_mul (K (x, _, j))),
    integral_const_mul, abs_mul]
  norm_num only [abs_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num)]
  have hh : |∑ i, ∑ j, K (x, i, j) * (∫ φ, φ i * φ j - C i j ∂μ)| ≤
      (B / (N : ℝ) ^ 2) * (coerciveExpMass r) ^ 2 * e := (abs_sum_le_sum_abs _ _).trans (by
    calc
      _ ≤ ∑ i, ∑ j, |K (x, i, j)| * |∫ φ, φ i * φ j - C i j ∂μ| := by
        exact sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])
      _ ≤ ∑ i, ∑ j, (B / (N : ℝ) ^ 2) * w i * w j * e := by
        exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
          mul_le_mul (hK' i j) (hμ i j).2 (abs_nonneg _) (by positivity)
      _ = (B / (N : ℝ) ^ 2) * (∑ i, w i) ^ 2 * e := by
        simp only [← sum_mul, ← mul_sum]
        ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sum_nonneg fun i _ => hw i) hwB 2) (by positivity)) he)
  refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ (3 : ℝ) by norm_num)).trans_eq ?_
  ring

private theorem cubic_weighted_cube (w v : TorusSite N → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < ∑ i, w i) (hv : ∀ i, 0 ≤ v i) :
    (∑ i, w i * v i) ^ 3 ≤ (∑ i, w i) ^ 2 * ∑ i, w i * (v i) ^ 3 := by
  let W := ∑ i, w i
  let a i := W⁻¹ * w i
  have hh : ∑ i, a i = 1 := by dsimp [a]; rw [← mul_sum, ← show W = _ from rfl, inv_mul_cancel₀ hW.ne']
  have h := (convexOn_pow (𝕜 := ℝ) 3).map_sum_le (t := univ)
    (w := a) (p := v) (fun i _ => mul_nonneg (inv_nonneg.mpr hW.le) (hw i)) hh
    (fun i _ => hv i)
  simp only [smul_eq_mul, a, mul_assoc, ← mul_sum, mul_pow] at h
  rw [inv_pow] at h
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ W ^ 3 by positivity)
  have h₃ : 0 < W ^ 3 := by positivity
  have h₂ : W ^ 3 * W⁻¹ = W ^ 2 := by rw [pow_succ, mul_assoc, mul_inv_cancel₀ hW.ne', mul_one]
  rw [← mul_assoc, mul_inv_cancel₀ h₃.ne', one_mul, ← mul_assoc, h₂] at h'
  exact h'

/-- The rescaled square of one localized gradient entry has star sum
bounded independently of the torus size. -/
public theorem cubic_localized_gradient_star (C : Matrix (TorusSite N) (TorusSite N) ℝ)
    (K : TorusSite N × TorusSite N × TorusSite N → ℝ)
    (h₁ : ∀ i j k, K (j, i, k) = K (i, j, k)) (h₂ : ∀ i j k, K (i, k, j) = K (i, j, k))
    {r B V : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hK : ∀ p, |K p| ≤ B / (N : ℝ) ^ 2 * Real.exp (-r * cubicRelativeWeight p))
    (hC : ∀ i j, |C i j| ≤ V) (x : TorusSite N) :
    ∃ f : TorusSite N → TorusSite N → ℝ,
      IsStarBound (fun φ => ((N : ℝ) ^ 2 * sitePartial x (cubicWickTensor C K) φ) ^ 2) f ∧
        starSum f ≤ 36 * B ^ 2 * (1 + V) * (coerciveExpMass r) ^ 4 := by
  let w (i : TorusSite N) := Real.exp (-r * torusDist x i)
  let W := ∑ i, w i
  let P (φ : TorusField N) := (N : ℝ) ^ 2 * sitePartial x (cubicWickTensor C K) φ
  let S (φ : TorusField N) := ∑ i, w i * Real.exp |φ i|
  let L := 36 * B ^ 2 * (1 + V)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hw (i : TorusSite N) : 0 ≤ w i := Real.exp_nonneg _
  have hW : 0 < W := (Real.exp_pos _).trans_le (single_le_sum (f := w) (fun i _ => hw i) (mem_univ x))
  have hW' : W ≤ coerciveExpMass r := coercive_sum_exp r hr x
  have hK' (i j : TorusSite N) : |K (x, i, j)| ≤ (B / (N : ℝ) ^ 2) * w i * w j := by
    refine (hK (x, i, j)).trans_eq ?_
    simp only [cubicRelativeWeight, mul_add, Real.exp_add, w, mul_assoc]
  have hF : ContDiff ℝ ∞ (cubicWickTensor C K) := cubic_wickTensor_contDiff C K
  have hP : ContDiff ℝ ∞ P :=
    contDiff_const.mul ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  have hder (i : TorusSite N) (φ : TorusField N) :
      sitePartial i P φ = (N : ℝ) ^ 2 * (6 * ∑ j, K (x, i, j) * φ j) := by
    have hh := ((((hF.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiff_const (c := Pi.single x 1))).differentiable (by simp) φ).hasFDerivAt.const_mul
      ((N : ℝ) ^ 2)).fderiv
    unfold sitePartial P
    change (fderiv ℝ (fun φ => (N : ℝ) ^ 2 * fderiv ℝ (cubicWickTensor C K) φ (Pi.single x 1)) φ) (Pi.single i 1) = _
    rw [show fderiv ℝ (fun φ => (N : ℝ) ^ 2 * fderiv ℝ (cubicWickTensor C K) φ (Pi.single x 1)) φ = _ from hh]
    simp only [_root_.smul_apply, smul_eq_mul]
    exact congrArg (((N : ℝ) ^ 2) * ·) (cubic_wickTensor_second_entry C K h₁ h₂ x i φ)
  have hS (φ : TorusField N) : 0 ≤ S φ := sum_nonneg fun _ _ => by positivity
  have hpol (a b : ℝ) (i j : TorusSite N) : |a * b - C i j| ≤ (1 + V) * (Real.exp |a| * Real.exp |b|) := by
    have h₁' : |a| ≤ Real.exp |a| := (le_add_of_nonneg_right (show 0 ≤ (1 : ℝ) by norm_num)).trans
      (Real.add_one_le_exp _)
    have h₂' : |b| ≤ Real.exp |b| := (le_add_of_nonneg_right (show 0 ≤ (1 : ℝ) by norm_num)).trans
      (Real.add_one_le_exp _)
    have he : 1 ≤ Real.exp |a| * Real.exp |b| := by
      rw [← Real.exp_add, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by positivity)
    calc
      _ ≤ |a| * |b| + |C i j| := by simpa only [← sub_eq_add_neg, abs_mul, abs_neg] using abs_add_le (a * b) (-C i j)
      _ ≤ Real.exp |a| * Real.exp |b| + V :=
        add_le_add (mul_le_mul h₁' h₂' (abs_nonneg _) (Real.exp_nonneg _)) (hC i j)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left he hV]
  have hPabs (φ : TorusField N) : |P φ| ≤ 3 * B * (1 + V) * (S φ) ^ 2 := by
    dsimp [P]
    rw [cubic_wickTensor_first C K h₁ h₂ x, abs_mul, abs_of_nonneg (sq_nonneg (N : ℝ)), abs_mul, abs_of_nonneg
      (show (0 : ℝ) ≤ 3 by norm_num)]
    have hh : |∑ i, ∑ j, K (x, i, j) * (φ i * φ j - C i j)| ≤
        ∑ i, ∑ j, (B / (N : ℝ) ^ 2) * w i * w j *
          ((1 + V) * (Real.exp |φ i| * Real.exp |φ j|)) :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul (hK' i j) (hpol (φ i) (φ j) i j) (abs_nonneg _) (by positivity)))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by norm_num)) (sq_nonneg _)).trans_eq ?_
    have he (i j : TorusSite N) :
        B / (N : ℝ) ^ 2 * w i * w j * ((1 + V) * (Real.exp |φ i| * Real.exp |φ j|)) =
          (B / (N : ℝ) ^ 2 * (1 + V)) * ((w i * Real.exp |φ i|) * (w j * Real.exp |φ j|)) := by ring
    simp only [he, ← mul_sum, ← sum_mul]
    change (N : ℝ) ^ 2 * (3 * (B / (N : ℝ) ^ 2 * (1 + V) * (S φ * S φ))) = _
    field_simp [hN.ne']
  have hDabs (i : TorusSite N) (φ : TorusField N) :
      |sitePartial i P φ| ≤ 6 * B * w i * S φ := by
    rw [hder, abs_mul, abs_of_nonneg (sq_nonneg (N : ℝ)), abs_mul, abs_of_nonneg
      (show (0 : ℝ) ≤ 6 by norm_num)]
    have hh : |∑ j, K (x, i, j) * φ j| ≤ ∑ j, (B / (N : ℝ) ^ 2) * w i * w j * Real.exp |φ j| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (hK' i j)
          ((le_add_of_nonneg_right (show 0 ≤ (1 : ℝ) by norm_num)).trans (Real.add_one_le_exp _))
          (abs_nonneg _) (by positivity))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by norm_num)) (sq_nonneg _)).trans_eq ?_
    simp only [mul_assoc, ← mul_sum]
    change (N : ℝ) ^ 2 * (6 * (B / (N : ℝ) ^ 2 * (w i * S φ))) = _
    field_simp [hN.ne']
  let f (i j : TorusSite N) := L * W ^ 2 * w i * w j
  refine ⟨f, ⟨(hP.pow 2).of_le (by simp), fun i j => by dsimp [f,L]; positivity, ?_⟩, ?_⟩
  · intro i φ
    change |sitePartial i (fun φ => P φ ^ 2) φ| ≤ _
    have hd : sitePartial i (fun ψ => P ψ ^ 2) φ = 2 * P φ * sitePartial i P φ := by
      unfold sitePartial
      rw [((hP.differentiable (by simp) φ).hasFDerivAt.pow 2).fderiv]
      simp only [_root_.smul_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat]
    rw [hd, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num)]
    have hJ := cubic_weighted_cube w (fun z => Real.exp |φ z|) hw hW (fun z => Real.exp_nonneg _)
    have hexp (z : TorusSite N) : (Real.exp |φ z|) ^ 3 ≤ Real.exp (4 * |φ z|) := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by norm_num; linarith only [abs_nonneg (φ z)])
    calc
      _ ≤ (2 * (3 * B * (1 + V) * (S φ) ^ 2)) * (6 * B * w i * S φ) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hPabs φ) (by norm_num))
          (hDabs i φ) (abs_nonneg _) (by positivity)
      _ = L * w i * (S φ) ^ 3 := by dsimp [L]; ring
      _ ≤ (L * w i) * (W ^ 2 * ∑ z, w z * Real.exp (4 * |φ z|)) := by
        apply mul_le_mul_of_nonneg_left (hJ.trans (mul_le_mul_of_nonneg_left
          (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hexp z) (hw z)) (sq_nonneg _)))
        dsimp [L]
        positivity
      _ = _ := by
        simp only [f, Finset.mul_sum]
        exact sum_congr rfl fun _ _ => by ring
  · unfold starSum
    simp only [f, ← mul_sum, ← sum_mul]
    change (L * W ^ 2 * W) * W ≤ _
    rw [mul_assoc (L * W ^ 2), ← pow_two, mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW.le hW' 4) (by dsimp [L]; positivity)

end Phi44.Proofs
