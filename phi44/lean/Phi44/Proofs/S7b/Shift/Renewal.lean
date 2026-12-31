module

public import Phi44.Proofs.S7b.Shift.Block
public import Phi44.Proofs.S7b.Shift.Remainder

/-! The fine-site tree sum with the renewed envelope on the coarse torus
(paper lines 1612–1620 and 1626). -/

public section

open Finset

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- Summing the remainder tree and using the block-mean estimate gives
the renewed weight and the original external field on the coarse torus. -/
theorem shift_old_error_renewal (hb : Odd b) {r t D : ℝ} (hr : 0 < r)
    (ht : t ≤ (r * (b : ℝ) / 3) / 2) (hD : 0 ≤ D)
    (w : TorusField (b * n)) (wbar : TorusField n)
    (hw : ∀ x, 0 ≤ w x)
    (hwb : ∀ a, ∑ x ∈ univ.filter (inBlock b a), w x ≤ D * wbar a)
    (y z : TorusSite n) (z' : TorusField n) (atFluctuation : Bool) :
    (∑ a, ∑ h, (√(w a) * Real.exp |z' h|) *
      ∑ x, ∑ x', ∑ u, ∑ s,
        shiftKernel (r + r) a x * shiftKernel (r + r) a x' * shiftKernel (r + r) a u *
        shiftKernel (r + r) x s * shiftKernel (r + r) s (scaleSite b y) *
        shiftKernel (r + r) x' (scaleSite b z) *
        shiftKernel (r + r) (if atFluctuation then s else u) (scaleSite b h)) ≤
      (coerciveExpMass r ^ 4 * ((b : ℝ) ^ 2 * √D * Real.exp (r * (b : ℝ) / 3) ^ 3)) *
        envGrowth t (fun a => √(wbar a)) ![y, z] z' := by
  let R := r * (b : ℝ) / 3
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hR : 0 < R := by unfold R; positivity
  have hRb : R / (b : ℝ) = r / 3 := by unfold R; field_simp
  have hblock := shift_old_error_to_coarse hb hR ht hD w wbar hw hwb y z z'
  rw [hRb] at hblock
  calc
    _ ≤ ∑ a, ∑ h, (√(w a) * Real.exp |z' h|) * (coerciveExpMass r ^ 4 *
        (shiftKernel (r / 3) a (scaleSite b y) * shiftKernel (r / 3) a (scaleSite b z) *
        shiftKernel (r / 3) a (scaleSite b h))) := by
      exact sum_le_sum fun a _ => sum_le_sum fun h _ =>
        mul_le_mul_of_nonneg_left (shift_old_error_tree hr a (scaleSite b y) (scaleSite b z)
          (scaleSite b h) atFluctuation) (by positivity)
    _ = coerciveExpMass r ^ 4 * ∑ a, √(w a) * shiftKernel (r / 3) a (scaleSite b y) *
        shiftKernel (r / 3) a (scaleSite b z) *
        ∑ h, shiftKernel (r / 3) a (scaleSite b h) * Real.exp |z' h| := by
      simp only [mul_sum]
      exact sum_congr rfl fun a _ => sum_congr rfl fun h _ => by ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hblock (by positivity : 0 ≤ coerciveExpMass r ^ 4)

end Phi44.Proofs
