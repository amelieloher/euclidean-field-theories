module

public import Phi44.Proofs.S7b.Shift.Holder
public import Phi44.Proofs.S7b.Shift.Renewal

/-! The integral of the old difference with one fluctuating column
(paper line 1626). -/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n] {μ : Measure (TorusField (b * n))}

omit [NeZero b] [NeZero n] in
private theorem shift_old_error_sum_swap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ι → ι → ι → ι → κ → ℝ) :
    (∑ x, ∑ y, ∑ a, ∑ u, ∑ s, ∑ h, f x y a u s h) =
      ∑ a, ∑ h, ∑ x, ∑ y, ∑ u, ∑ s, f x y a u s h := by
  calc
    _ = ∑ x, ∑ y, ∑ a, ∑ u, ∑ h, ∑ s, f x y a u s h :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ x, ∑ y, ∑ a, ∑ h, ∑ u, ∑ s, f x y a u s h :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ x, ∑ a, ∑ y, ∑ h, ∑ u, ∑ s, f x y a u s h := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a, ∑ x, ∑ y, ∑ h, ∑ u, ∑ s, f x y a u s h := sum_comm
    _ = ∑ a, ∑ x, ∑ h, ∑ y, ∑ u, ∑ s, f x y a u s h :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

omit [NeZero b] [NeZero n] in
private theorem shift_old_error_weighted_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w U : ι → ℝ) (Q : ι → κ → ℝ) (e : κ → ℝ) (P : ι → ι → ι → ι → ι → ℝ)
    {C D R : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hw : ∀ a, 0 ≤ w a)
    (hP : ∀ a x y u s, 0 ≤ P a x y u s)
    (hU : ∀ s u, U s * U u ≤ D * ((∑ h, Q s h * e h) + ∑ h, Q u h * e h))
    (hTree : ∀ flag : Bool, (∑ a, ∑ h, (w a * e h) *
      ∑ x, ∑ y, ∑ u, ∑ s, P a x y u s * Q (if flag then s else u) h) ≤ R) :
    (∑ x, ∑ y, C * ∑ a, ∑ u, ∑ s, w a * P a x y u s * (U s * U u)) ≤ C * D * (2 * R) := by
  let L (flag : Bool) := ∑ x, ∑ y, ∑ a, ∑ u, ∑ s, ∑ h,
    w a * P a x y u s * (Q (if flag then s else u) h * e h)
  have hL (flag) : L flag ≤ R := by
    refine le_trans ?_ (hTree flag)
    apply le_of_eq
    unfold L
    rw [shift_old_error_sum_swap]
    simp only [mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun h _ => sum_congr rfl fun x _ =>
      sum_congr rfl fun y _ => sum_congr rfl fun u _ => sum_congr rfl fun s _ => by ring
  calc
    _ ≤ ∑ x, ∑ y, C * ∑ a, ∑ u, ∑ s, w a * P a x y u s *
        (D * ((∑ h, Q s h * e h) + ∑ h, Q u h * e h)) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun a _ => sum_le_sum fun u _ => sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (hU s u) (mul_nonneg (hw a) (hP a x y u s))) hC
    _ = C * D * (L true + L false) := by
      unfold L
      simp only [ite_true, Bool.false_eq_true, ite_false, mul_add, sum_add_distrib, mul_sum]
      congr 1
      all_goals
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
          sum_congr rfl fun a _ => sum_congr rfl fun u _ => sum_congr rfl fun s _ =>
            sum_congr rfl fun h _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [two_mul]; exact add_le_add (hL true) (hL false))
      (mul_nonneg hC hD)

/-- Hölder followed by the renewed tree estimate for one error term in the
old difference. All input norms are of integrable powers. -/
theorem shift_old_error_integral (hb : Odd b) {r t D C₁ C₂ C₃ C₄ : ℝ} (hr : 0 < r)
    (ht : t ≤ (r * (b : ℝ) / 3) / 2) (hD : 0 ≤ D)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (w : TorusField (b * n)) (wbar : TorusField n) (hw : ∀ a, 0 ≤ w a)
    (hwb : ∀ a, ∑ x ∈ univ.filter (inBlock b a), w x ≤ D * wbar a)
    (y z : TorusSite n) (z' : TorusField n)
    (A B : TorusField (b * n) → TorusSite (b * n) → ℝ)
    (F : TorusField (b * n) → TorusSite (b * n) → TorusSite (b * n) → ℝ)
    (hA : ∀ x, MemLp (fun φ => A φ x) 4 μ) (hB : ∀ x, MemLp (fun φ => B φ x) 4 μ)
    (hF : ∀ x x', MemLp (fun φ => F φ x x') 2 μ)
    (U : TorusField (b * n)) (hU : ∀ s, 0 ≤ U s)
    (hAn : ∀ x, lpNorm (fun φ => A φ x) 4 μ ≤ C₁ * ∑ s,
      shiftKernel (r + r) x s * shiftKernel (r + r) s (scaleSite b y) * U s)
    (hBn : ∀ x', lpNorm (fun φ => B φ x') 4 μ ≤ C₂ * shiftKernel (r + r) x' (scaleSite b z))
    (hFn : ∀ x x', lpNorm (fun φ => F φ x x') 2 μ ≤ C₃ *
      ∑ a, √(w a) * shiftKernel (r + r) a x * shiftKernel (r + r) a x' *
        ∑ u, shiftKernel (r + r) a u * U u)
    (hUn : ∀ s u, U s * U u ≤ C₄ *
      ((∑ h, shiftKernel (r + r) s (scaleSite b h) * Real.exp |z' h|) +
       (∑ h, shiftKernel (r + r) u (scaleSite b h) * Real.exp |z' h|))) :
    Integrable (fun φ => ∑ x, ∑ x', A φ x * B φ x' * F φ x x') μ ∧
      |∫ φ, ∑ x, ∑ x', A φ x * B φ x' * F φ x x' ∂μ| ≤
        (C₁ * C₂ * C₃ * C₄ * 2 *
          (coerciveExpMass r ^ 4 * ((b : ℝ) ^ 2 * √D * Real.exp (r * (b : ℝ) / 3) ^ 3))) *
          envGrowth t (fun a => √(wbar a)) ![y, z] z' := by
  let K := shiftKernel (r + r) (N := b * n)
  let Y := scaleSite b y
  let Z := scaleSite b z
  let P (a x x' u s : TorusSite (b * n)) :=
    K a x * K a x' * K a u * K x s * K s Y * K x' Z
  let T (a : TorusSite (b * n)) (h : TorusSite n) (flag : Bool) :=
    ∑ x, ∑ x', ∑ u, ∑ s, P a x x' u s * K (if flag then s else u) (scaleSite b h)
  let W := fun (a : TorusSite (b * n)) (h : TorusSite n) => √(w a) * Real.exp |z' h|
  let M := coerciveExpMass r ^ 4 * ((b : ℝ) ^ 2 * √D * Real.exp (r * (b : ℝ) / 3) ^ 3)
  let env' := envGrowth t (fun a => √(wbar a)) ![y, z] z'
  have hK (x x') : 0 ≤ K x x' := Real.exp_nonneg _
  have hP (a x x' u s) : 0 ≤ P a x x' u s := by unfold P K shiftKernel; positivity
  have hh (x x') := shift_old_holder (hA x) (hB x') (hF x x')
  have hi (x) : Integrable (fun φ => ∑ x', A φ x * B φ x' * F φ x x') μ :=
    integrable_finsetSum _ fun x' _ => (hh x x').1
  refine ⟨integrable_finsetSum _ (fun x _ => hi x), ?_⟩
  have hpoint (x x') :
      (∫ φ, |A φ x * B φ x' * F φ x x'| ∂μ) ≤
        (C₁ * C₂ * C₃) * ∑ a, ∑ u, ∑ s, √(w a) * P a x x' u s * (U s * U u) := by
    refine (hh x x').2.trans ?_
    have h₁ : 0 ≤ C₁ * ∑ s, K x s * K s Y * U s :=
      mul_nonneg hC₁ (sum_nonneg fun s _ => mul_nonneg (mul_nonneg (hK _ _) (hK _ _)) (hU s))
    have h₂ : 0 ≤ C₂ * K x' Z := mul_nonneg hC₂ (hK _ _)
    calc
      _ ≤ (C₁ * ∑ s, K x s * K s Y * U s) * (C₂ * K x' Z) *
          (C₃ * ∑ a, √(w a) * K a x * K a x' * ∑ u, K a u * U u) :=
        mul_le_mul (mul_le_mul (hAn x) (hBn x') lpNorm_nonneg h₁) (hFn x x')
          lpNorm_nonneg (mul_nonneg h₁ h₂)
      _ = _ := by
        simp only [mul_sum, sum_mul]
        exact sum_congr rfl fun a _ => sum_congr rfl fun u _ => sum_congr rfl fun s _ => by
          unfold P
          ring
  have htree (flag) : (∑ a, ∑ h, W a h * T a h flag) ≤ M * env' :=
    shift_old_error_renewal hb hr ht hD w wbar hw hwb y z z' flag
  have hcoef := mul_nonneg (mul_nonneg hC₁ hC₂) hC₃
  calc
    _ ≤ ∑ x, ∑ x', ∫ φ, |A φ x * B φ x' * F φ x x'| ∂μ := by
      rw [integral_finsetSum _ (fun x _ => hi x)]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro x _
      rw [integral_finsetSum _ (fun x' _ => (hh x x').1)]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x' _ => by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun φ => A φ x * B φ x' * F φ x x'))
    _ ≤ ∑ x, ∑ x', (C₁ * C₂ * C₃) * ∑ a, ∑ u, ∑ s,
        √(w a) * P a x x' u s * (U s * U u) :=
      sum_le_sum fun x _ => sum_le_sum fun x' _ => hpoint x x'
    _ ≤ C₁ * C₂ * C₃ * C₄ * (2 * (M * env')) :=
      shift_old_error_weighted_sum (fun a => √(w a)) U (fun s h => K s (scaleSite b h))
        (fun h => Real.exp |z' h|) P hcoef hC₄ (fun _ => Real.sqrt_nonneg _) hP hUn htree
    _ = _ := by unfold M env'; ring

end Phi44.Proofs
