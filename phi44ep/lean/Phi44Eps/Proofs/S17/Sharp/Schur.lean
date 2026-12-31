module

public import Phi44Eps.Defs.S17.Definitions
public import Phi44Eps.Proofs.S17.TestVectors.Heat
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S9.Size.TorusHeat
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Schur's bound with weights

Paper `paper/phi44eps.tex`, lines 7184–7194 and 7227 (`|b|_* ≤ C|b̂|_*`). A matrix with bounded row sums and bounded weighted column sums is bounded between weighted `ℓ²` spaces (`schur_le`). Applications: the norm `|·|_*` and
the kernels of `e^{tΔ}` (`starNormSq_smooth_le`), and kernels of a given range (`kernelNorm_le`, `kernelNorm_neg_le`).
-/

public section

open Finset
open scoped Matrix

namespace Phi44Eps.Proofs.Sharp

/-- `∑ₓ W(x) (Af)(x)² ≤ r c ∑_y V(y) f(y)²` if the row sums of `|A|` are at most `r` and `∑ₓ |A(x,y)| W(x) ≤ c V(y)`. -/
theorem schur_le {X Y : Type*} [Fintype X] [Fintype Y] {A : Matrix X Y ℝ} {W : X → ℝ} {V : Y → ℝ} {r c : ℝ} (hr0 : 0 ≤ r) (hW : ∀ x, 0 ≤ W x) (hr : ∀ x, ∑ y, |A x y| ≤ r)
    (hc : ∀ y, ∑ x, |A x y| * W x ≤ c * V y) (f : Y → ℝ) : ∑ x, W x * (A *ᵥ f) x ^ 2 ≤ r * c * ∑ y, V y * f y ^ 2 := by
  have h1 (x : X) : (A *ᵥ f) x ^ 2 ≤ r * ∑ y, |A x y| * f y ^ 2 := by
    have h2 := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset Y) (r := fun y => A x y * f y) (f := fun y => |A x y|) (g := fun y => |A x y| * f y ^ 2) (fun y _ => abs_nonneg _)
      (fun y _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) (fun y _ => le_of_eq (by rw [mul_pow, ← mul_assoc, abs_mul_abs_self, sq (A x y)]))
    exact h2.trans (mul_le_mul_of_nonneg_right (hr x) (sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)))
  calc ∑ x, W x * (A *ᵥ f) x ^ 2 ≤ ∑ x, W x * (r * ∑ y, |A x y| * f y ^ 2) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h1 x) (hW x)
    _ = r * ∑ y, (∑ x, |A x y| * W x) * f y ^ 2 := by
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
    _ ≤ r * ∑ y, c * V y * f y ^ 2 := by gcongr with y; exact hc y
    _ = _ := by simp only [mul_assoc, ← mul_sum]

/-- `|Af|² ≤ L²|f|²` if the row and column sums of `|A|` are at most `L`. -/
theorem sqNorm_mulVec_le {N : ℕ} [NeZero N] {A : Matrix (TorusSite N) (TorusSite N) ℝ} {L : ℝ} (hL : 0 ≤ L) (hr : ∀ x, ∑ y, |A x y| ≤ L) (hc : ∀ y, ∑ x, |A x y| ≤ L) (f : TorusField N) :
    sqNorm (A *ᵥ f) ≤ L ^ 2 * sqNorm f := by
  have h := schur_le (W := fun _ => 1) (V := fun _ => 1) (c := L) hL (fun _ => zero_le_one) hr (by simpa using hc) f
  simpa [sqNorm, sq] using h

theorem sqNorm_nonneg {N : ℕ} [NeZero N] (f : TorusField N) : 0 ≤ sqNorm f := sum_nonneg fun _ _ => sq_nonneg _

theorem starNormSq_nonneg {N : ℕ} [NeZero N] (c R : ℝ) (x₀ : TorusSite N) (f : TorusField N) : 0 ≤ starNormSq c R x₀ f :=
  sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

/-- `|f| ≤ |f|_*`. -/
theorem sqNorm_le_star {N : ℕ} [NeZero N] {c R : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R) (x₀ : TorusSite N) (f : TorusField N) : sqNorm f ≤ starNormSq c R x₀ f := by
  refine sum_le_sum fun x _ => le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp ?_)
  have := FiniteSet.torusNorm_nonneg (x - x₀)
  positivity

theorem sum_smooth (M : ObsModel) (s : ℝ) (x : TorusSite M.N) : ∑ y, M.smooth s x y = 1 := by
  have h := TestVector.sum_gapKernel M 0 s x
  have e : TestVector.gapKernel M 0 s = M.smooth s := by
    rw [TestVector.gapKernel, show (s ^ 2 - 0 ^ 2) / 2 = s ^ 2 / 2 by ring]
    rfl
  rwa [e] at h

theorem smooth_comm (M : ObsModel) (s : ℝ) (x y : TorusSite M.N) : M.smooth s x y = M.smooth s y x := by
  conv_lhs => rw [← SmoothGrad.smooth_transpose M s]
  rfl

theorem sum_smooth_left (M : ObsModel) (s : ℝ) (y : TorusSite M.N) : ∑ x, M.smooth s x y = 1 := by
  simp only [smooth_comm M s _ y]
  exact sum_smooth M s y

theorem sqNorm_smooth_le (M : ObsModel) (s : ℝ) (f : M.Fld) : sqNorm (M.smooth s *ᵥ f) ≤ sqNorm f := by
  have h := sqNorm_mulVec_le (A := M.smooth s) zero_le_one (fun x => ?_) (fun y => ?_) f
  · simpa using h
  · simp only [abs_of_nonneg (SmoothGrad.smooth_nonneg M s _ _)]
    exact (sum_smooth M s x).le
  · simp only [abs_of_nonneg (SmoothGrad.smooth_nonneg M s _ _)]
    exact (sum_smooth_left M s y).le

/-- `|K_r^{1/2} f|_*² ≤ C|f|_*²` for `1 ≤ r ≤ R` (line 7223). -/
theorem starNormSq_smooth_le (M : ObsModel) {c R r : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1 / 2) (hR : 1 ≤ R) (hr : 0 ≤ r) (hrR : r ≤ R) (x₀ : TorusSite M.N) (f : M.Fld) :
    starNormSq c R x₀ (M.smooth r *ᵥ f) ≤ TestVector.heatConst * starNormSq c R x₀ f := by
  have hR0 : 0 < R := by linarith
  have h := schur_le (A := M.smooth r) (W := fun x => Real.exp (2 * c * torusNorm (x - x₀) / R)) (V := fun x => Real.exp (2 * c * torusNorm (x - x₀) / R)) (r := 1) (c := TestVector.heatConst)
    zero_le_one (fun _ => (Real.exp_pos _).le) (fun x => ?_) (fun y => ?_) f
  · simpa [starNormSq] using h
  · simp only [abs_of_nonneg (SmoothGrad.smooth_nonneg M r _ _)]
    exact (sum_smooth M r x).le
  · simp only [abs_of_nonneg (SmoothGrad.smooth_nonneg M r _ _)]
    have h1 := TestVector.sum_exp_mul_heat_le M.N hR (by positivity : 0 ≤ r ^ 2 / 2) (by nlinarith)
    rw [← Equiv.sum_comp (Equiv.subRight y)] at h1
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
    rw [sum_mul]
    refine sum_le_sum fun x _ => ?_
    have h2 := FiniteSet.torusNorm_add_le (x - y) (y - x₀)
    rw [sub_add_sub_cancel] at h2
    have h3 := FiniteSet.torusNorm_nonneg (x - y)
    have h4 : Real.exp (2 * c * torusNorm (x - x₀) / R) ≤ Real.exp (torusNorm (x - y) / R) * Real.exp (2 * c * torusNorm (y - x₀) / R) := by
      rw [← Real.exp_add, Real.exp_le_exp, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hR0.le
      nlinarith
    calc M.smooth r x y * Real.exp (2 * c * torusNorm (x - x₀) / R) ≤ M.smooth r x y * (Real.exp (torusNorm (x - y) / R) * Real.exp (2 * c * torusNorm (y - x₀) / R)) :=
          mul_le_mul_of_nonneg_left h4 (SmoothGrad.smooth_nonneg M r x y)
      _ = _ := by
          rw [Equiv.subRight_apply]
          change torusHeatKernel M.N (r ^ 2 / 2) (x - y) * _ = _
          ring

/-- A kernel of the range `R` and the mass `q` has `‖𝒦‖ ≤ q` (line 7188). -/
theorem kernelNorm_le {N : ℕ} [NeZero N] {c₁ R q : ℝ} (hc : 0 ≤ c₁) (hR : 0 < R) {k : TorusField N} (h : HasRange c₁ R q k) : kernelNorm c₁ R k ≤ q := by
  refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (h.1 x)) h.2
  have h1 : 0 ≤ c₁ * torusNorm x / R := div_nonneg (mul_nonneg hc (FiniteSet.torusNorm_nonneg x)) hR.le
  calc c₁ * torusNorm x / (2 * R) = c₁ * torusNorm x / R * (1 / 2) := by field_simp
    _ ≤ c₁ * torusNorm x / R * 2 := by gcongr; norm_num
    _ = _ := by ring

theorem kernelNorm_nonneg {N : ℕ} [NeZero N] {c₁ R : ℝ} {k : TorusField N} (h : ∀ x, 0 ≤ k x) : 0 ≤ kernelNorm c₁ R k := sum_nonneg fun x _ => mul_nonneg (h x) (Real.exp_pos _).le

/-- The reflected kernel has the same norm. -/
theorem kernelNorm_neg {N : ℕ} [NeZero N] (c₁ R : ℝ) (k : TorusField N) : kernelNorm c₁ R (fun x => k (-x)) = kernelNorm c₁ R k := by
  rw [kernelNorm, kernelNorm, ← Equiv.sum_comp (Equiv.neg _)]
  exact sum_congr rfl fun x _ => by rw [Equiv.neg_apply, neg_neg, ObsSize.torusNorm_neg]

/-- `‖δ₀‖ = 1`. -/
theorem kernelNorm_single {N : ℕ} [NeZero N] (c₁ R : ℝ) : kernelNorm c₁ R (Pi.single (0 : TorusSite N) (1 : ℝ)) = 1 := by
  classical
  rw [kernelNorm, sum_eq_single 0 (fun x _ hx => by rw [Pi.single_eq_of_ne hx, zero_mul]) fun h => absurd (mem_univ _) h]
  simp [FiniteSet.torusNorm_zero]

/-- `⟨𝒦 * f, g⟩ = ⟨f, 𝒦(-·) * g⟩`. -/
theorem circulant_dotProduct {N : ℕ} [NeZero N] (k f g : TorusField N) : (Matrix.circulant k *ᵥ f) ⬝ᵥ g = f ⬝ᵥ (Matrix.circulant (fun x => k (-x)) *ᵥ g) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  congr 2
  ext x y
  simp [Matrix.circulant_apply]

end Phi44Eps.Proofs.Sharp
