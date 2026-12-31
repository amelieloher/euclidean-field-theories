module

public import Phi44Eps.Statements.S20.KernelStatements
public import Phi44Eps.Proofs.S20.Kernels.Weight
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S8.Cutoff.ExpMoment
import Phi44Eps.Proofs.S8.Cutoff.Flow
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Periodic

/-!
# The operators of a block as functions of the level

Derivatives in the level `t` of the symbols of `D_t`, `d_t`, `G_t⁰` and `𝒰⁰_{s,t}` (`paper/phi44eps.tex`, lines 8658, 8798, 8814), and the moments of `G_t⁰` and `d_t G_t⁰ e^{r_t²Δ}`. The kernel of
`d_t G_t⁰ e^{r_t²Δ}` is nonnegative with the sum one.
-/

public section

open Finset

namespace Phi44Eps.Proofs.LowerKernel

section

variable {B : LowerBlock} (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀)

theorem hasDerivAt_len (B : LowerBlock) (t : ℝ) : HasDerivAt B.len (-(B.len t)) t := by
  have h := ((hasDerivAt_neg t).exp).const_mul B.r₀
  refine h.congr_deriv ?_
  rw [LowerBlock.len]
  ring

theorem len_eq_mul (B : LowerBlock) (s t : ℝ) : B.len s = B.len t * Real.exp (t - s) := by
  rw [LowerBlock.len, LowerBlock.len, mul_assoc, ← Real.exp_add]
  congr 2
  ring

include hr in
theorem len_anti {s t : ℝ} (h : s ≤ t) : B.len t ≤ B.len s := by
  rw [len_eq_mul B s t]
  exact le_mul_of_one_le_right (B.len_pos hr t).le (Real.one_le_exp (by linarith))

include hε hε1 in
theorem alpha_bounds : 3 / 2 ≤ B.α ∧ B.α ≤ 8 / 5 := by
  unfold LowerBlock.α alphaExp
  constructor <;> linarith

include hε hr in
theorem symD_zero (t : ℝ) : B.symD t 0 = B.d t := cutMultiplier_zero hε.le (B.len_pos hr t)

include hε hε1 hr

/-- `∂_t D_t = α d_t e^{r_t²Δ}` (line 8658). -/
theorem hasDerivAt_symD (t : ℝ) {X : ℝ} (hX : 0 ≤ X) : HasDerivAt (fun t => B.symD t X) (B.α * B.d t * B.symHeat t X) t := by
  have hl := B.len_pos hr t
  have h := (Cutoff.hasDerivAt_cutMultiplier hε.le hε1 hl hX).comp t (hasDerivAt_len B t)
  refine h.congr_deriv ?_
  rw [LowerBlock.symHeat, LowerBlock.α, LowerBlock.d, neg_mul (B.len t ^ 2)]
  field_simp

theorem hasDerivAt_d (t : ℝ) : HasDerivAt B.d (B.α * B.d t) t := by
  have h := hasDerivAt_symD hε hε1 hr t le_rfl
  have h1 : B.symHeat t 0 = 1 := by simp [LowerBlock.symHeat]
  rw [h1, mul_one] at h
  simpa only [symD_zero hε hr] using h

theorem d_pos (t : ℝ) : 0 < B.d t := Cutoff.cutMass_pos hε.le hε1 (B.len_pos hr t)

omit hε hε1 in
theorem d_eq_mul (s t : ℝ) : B.d s = B.d t * Real.exp (-(B.α * (t - s))) := by
  have hl := B.len_pos hr t
  rw [LowerBlock.d, LowerBlock.d, cutMass, cutMass, len_eq_mul B s t, Real.mul_rpow hl.le (Real.exp_pos _).le, ← Real.exp_mul, LowerBlock.α]
  rw [show (t - s) * -alphaExp B.ε = -(alphaExp B.ε * (t - s)) by ring]
  ring

theorem den_pos (t : ℝ) {X : ℝ} (hX : 0 ≤ X) : 0 < B.symA X + B.symD t X :=
  add_pos_of_nonneg_of_pos (Real.rpow_nonneg hX _) (cutMultiplier_pos hε.le hε1 (B.len_pos hr t) hX)

theorem symG_mul_den (t : ℝ) {X : ℝ} (hX : 0 ≤ X) : B.symG t X * (B.symA X + B.symD t X) = 1 :=
  inv_mul_cancel₀ (den_pos hε hε1 hr t hX).ne'

theorem hasDerivAt_symG (t : ℝ) {X : ℝ} (hX : 0 ≤ X) :
    HasDerivAt (fun t => B.symG t X) (-(B.α * B.d t) * (B.symG t X * B.symG t X * B.symHeat t X)) t := by
  have h := ((hasDerivAt_symD hε hε1 hr t hX).const_add (B.symA X)).inv (den_pos hε hε1 hr t hX).ne'
  refine h.congr_deriv ?_
  rw [LowerBlock.symG, div_eq_mul_inv, sq, mul_inv]
  ring

/-- (e.lower.U0) for the symbols. -/
theorem hasDerivAt_symU (s t : ℝ) {X : ℝ} (hX : 0 ≤ X) : HasDerivAt (fun t => B.symU s t X)
    (-B.α * B.symU s t X + B.α * B.symHeat t X * (B.d t * B.symG t X) * B.symU s t X) t := by
  have h1 : HasDerivAt (fun t => Real.exp (-(B.α * (t - s)))) (Real.exp (-(B.α * (t - s))) * -(B.α * 1)) t :=
    ((((hasDerivAt_id t).sub_const s).const_mul B.α).neg).exp
  have h := (h1.mul ((hasDerivAt_symD hε hε1 hr t hX).const_add (B.symA X))).mul_const (B.symG s X)
  refine h.congr_deriv ?_
  have h2 := symG_mul_den hε hε1 hr t hX
  simp only [LowerBlock.symU]
  linear_combination (-(B.α * B.symHeat t X * B.d t * Real.exp (-(B.α * (t - s))) * B.symG s X)) * h2

theorem symU_self (t : ℝ) {X : ℝ} (hX : 0 ≤ X) : B.symU t t X = 1 := by
  rw [LowerBlock.symU, sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul, mul_comm, symG_mul_den hε hε1 hr t hX]

theorem d_mul_symG_zero (t : ℝ) : B.d t * B.symG t 0 = 1 := by
  have hα := (alpha_bounds hε hε1).1
  have h : B.symA 0 = 0 := Real.zero_rpow (by linarith)
  rw [LowerBlock.symG, h, zero_add, symD_zero hε hr, mul_inv_cancel₀ (d_pos hε hε1 hr t).ne']

end

/-! ### Moments -/

/-- The moments of `G_t⁰`. -/
theorem symG_moments (M : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ B : LowerBlock, 0 < B.ε → B.ε ≤ 1 / 5 → ∀ t, 1 ≤ B.len t →
    (∀ x, 0 ≤ B.op (B.symG t) x) ∧ wsum (B.len t) M (B.op (B.symG t)) ≤ C * (B.d t)⁻¹ := by
  obtain ⟨C, hC, h⟩ := wsum_gauss_le M
  exact ⟨C, hC, fun B hε hε1 t ht => h B.N B.ε (B.len t) hε.le hε1 ht⟩

theorem symHeat_moments (M : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (B : LowerBlock) (t : ℝ), 1 ≤ B.len t →
    (∀ x, 0 ≤ B.op (B.symHeat t) x) ∧ wsum (B.len t) M (B.op (B.symHeat t)) ≤ C := by
  obtain ⟨C, hC, h⟩ := wsum_heat_le M
  refine ⟨C, hC, fun B t ht => ?_⟩
  have he : B.op (B.symHeat t) = torusHeatKernel B.N (B.len t ^ 2) := torusHeat_eq (B.len t)
  rw [he]
  exact ⟨Kernels.torusHeatKernel_nonneg _ (sq_nonneg _), h B.N _ ht⟩

/-- The weighted sum of a product of functions of `-Δ`. -/
theorem wsum_op_mul_le (B : LowerBlock) {r : ℝ} (hr : 0 < r) (M : ℕ) (S T : ℝ → ℝ) :
    wsum r M (B.op fun X => S X * T X) ≤ wsum r M (B.op S) * wsum r M (B.op T) := by
  have h : B.op (fun X => S X * T X) = fun x => ∑ y, B.op S (x - y) * B.op T y := funext (torusLaplaceKernel_mul S T)
  rw [h]
  exact wsum_conv hr M _ _

/-- The product of functions of `-Δ` with nonnegative kernels has a nonnegative kernel. -/
theorem op_mul_nonneg (B : LowerBlock) {S T : ℝ → ℝ} (hS : ∀ x, 0 ≤ B.op S x) (hT : ∀ x, 0 ≤ B.op T x) (x : TorusSite B.N) :
    0 ≤ B.op (fun X => S X * T X) x := by
  rw [LowerBlock.op, torusLaplaceKernel_mul]
  exact sum_nonneg fun y _ => mul_nonneg (hS _) (hT _)

theorem op_const_mul (B : LowerBlock) (c : ℝ) (S : ℝ → ℝ) : B.op (fun X => c * S X) = fun x => c * B.op S x :=
  funext (torusLaplaceKernel_const_mul c S)

theorem op_congr (B : LowerBlock) {S T : ℝ → ℝ} (h : ∀ X, 0 ≤ X → S X = T X) : B.op S = B.op T := torusLaplaceKernel_congr h

end Phi44Eps.Proofs.LowerKernel
