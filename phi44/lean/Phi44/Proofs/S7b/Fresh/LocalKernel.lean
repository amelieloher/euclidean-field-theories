module

public import Phi44.Proofs.S7b.Fresh.Convolution
import Phi44.Proofs.S7b.Fresh.ResponseKernel

/-!
# Localized factors in the response bound

Each centre carries the weight and its conditional moment. After
summing the two response indices only the output and the coarse
column centre remain attached to it (paper line 1600).
-/

open Finset

namespace Phi44.Proofs.Fresh

variable {N : ℕ} [NeZero N]

/-- First derivative envelope after taking the coordinate moments. -/
@[expose] public noncomputable def localOne (r : ℝ) (M : TorusSite N → ℝ) (x : TorusSite N) :=
  ∑ e, M e * kernel r e x

/-- Two-index envelope after taking the coordinate moments. -/
@[expose] public noncomputable def localTwo (r : ℝ) (M : TorusSite N → ℝ) (x y : TorusSite N) :=
  ∑ e, M e * kernel r e x * kernel r e y

/-- Three-index envelope after taking the coordinate moments. -/
@[expose] public noncomputable def localThree (r : ℝ) (M : TorusSite N → ℝ) (i x y : TorusSite N) :=
  ∑ e, M e * kernel r e i * kernel r e x * kernel r e y

public theorem localOne_nonneg (r : ℝ) {M : TorusSite N → ℝ} (hM : ∀ e, 0 ≤ M e) (x : TorusSite N) :
    0 ≤ localOne r M x := sum_nonneg fun e _ => mul_nonneg (hM e) (kernel_nonneg _ _ _)

public theorem localTwo_nonneg (r : ℝ) {M : TorusSite N → ℝ} (hM : ∀ e, 0 ≤ M e) (x y : TorusSite N) :
    0 ≤ localTwo r M x y :=
  sum_nonneg fun e _ => mul_nonneg (mul_nonneg (hM e) (kernel_nonneg _ _ _)) (kernel_nonneg _ _ _)

public theorem localThree_nonneg (r : ℝ) {M : TorusSite N → ℝ} (hM : ∀ e, 0 ≤ M e) (i x y : TorusSite N) :
    0 ≤ localThree r M i x y :=
  sum_nonneg fun e _ => mul_nonneg
    (mul_nonneg (mul_nonneg (hM e) (kernel_nonneg _ _ _)) (kernel_nonneg _ _ _)) (kernel_nonneg _ _ _)

/-- The integrated kernels of the gradient and Hessian terms in the
one-index inverse bound. -/
public theorem response_localized {a r B D : ℝ} (ha : 0 < a) (hr : a < r)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (M : TorusSite N → ℝ) (hM : ∀ e, 0 ≤ M e)
    (x p : TorusSite N) :
    ∑ i, kernel a x i * ∑ j,
        (D * (kernel (a / 2) j p * kernel (a / 2) i p) * localOne r M j +
          B * kernel a j p * localTwo r M i j) ≤
      (D * (coerciveExpMass (a / 2) * coerciveExpMass (r - a / 2)) +
        B * coerciveExpMass (r - a) ^ 2) * localTwo (a / 4) M x p := by
  let L (i e : TorusSite N) := kernel a x i * kernel (a / 2) i p
  let U (j e : TorusSite N) := kernel (a / 2) j p * kernel r e j
  let L' (i e : TorusSite N) := kernel a x i * kernel r e i
  let U' (j e : TorusSite N) := kernel a j p * kernel r e j
  let T (i j e : TorusSite N) := M e * (D * (L i e * U j e) + B * (L' i e * U' j e))
  have he (i j : TorusSite N) :
      kernel a x i * (D * (kernel (a / 2) j p * kernel (a / 2) i p) * localOne r M j +
        B * kernel a j p * localTwo r M i j) = ∑ e, T i j e := by
    unfold localOne localTwo
    simp only [mul_add, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    unfold T L U L' U'
    ring
  have hswap : (∑ i, ∑ j, ∑ e, T i j e) = ∑ e, ∑ i, ∑ j, T i j e := by
    calc
      _ = ∑ i, ∑ e, ∑ j, T i j e := sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_comm
  have hprod (e : TorusSite N) :
      (∑ i, ∑ j, T i j e) =
      M e * (D * ((∑ i, L i e) * ∑ j, U j e) + B * ((∑ i, L' i e) * ∑ j, U' j e)) := by
    simp only [mul_add, mul_sum, sum_mul, ← sum_add_distrib, T]
    exact sum_comm
  calc
    _ = ∑ i, ∑ j, ∑ e, T i j e := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      simpa only [localOne, localTwo, mul_add, mul_sum, ← sum_add_distrib] using he i j
    _ = _ := hswap
    _ ≤ _ := by
      unfold localTwo
      rw [mul_sum]
      refine sum_le_sum fun e _ => ?_
      rw [hprod]
      have h := add_le_add
        (mul_le_mul_of_nonneg_left (response_gradient_kernel ha hr x e p) hD)
        (mul_le_mul_of_nonneg_left (response_hessian_kernel ha hr x e p) hB)
      refine (mul_le_mul_of_nonneg_left h (hM e)).trans_eq ?_
      rw [kernel_comm (a / 4) x e]
      ring

end Phi44.Proofs.Fresh
