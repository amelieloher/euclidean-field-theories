module

public import Phi44.Proofs.S7.Coercive.Geometry

/-!
# Summable majorants for the mean errors

The rows and columns of a kernel between successive levels have
uniform mass. This lets Schur's test in paper line 3980 use the
composed majorants directly.
-/

open Finset Real

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

private theorem metric_scale_injective : Function.Injective (scaleSite (N := N) b) := by
  intro y z h
  funext k
  have hh := congrArg (fun x : TorusSite (b * N) => (x k).val) h
  have hlt (x : ZMod N) : x.val * b < b * N := by
    rw [mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) (NeZero.pos b)
  change (((y k).val * b : ℕ) : ZMod (b * N)).val =
    (((z k).val * b : ℕ) : ZMod (b * N)).val at hh
  rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_natCast_of_lt (hlt _)] at hh
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_right (NeZero.pos b) hh)

/-- The coarse row is summed over a subset of the fine lattice and the
fine column is a standard exponential sum. -/
public theorem metric_link_kernel_mass {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A) :
    (∀ x : TorusSite (b * N), ∑ y : TorusSite N, A * exp (-r * torusDist x (scaleSite b y)) ≤
      A * coerciveExpMass r) ∧
    ∀ y : TorusSite N, ∑ x : TorusSite (b * N), A * exp (-r * torusDist x (scaleSite b y)) ≤
      A * coerciveExpMass r := by
  constructor
  · intro x
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ hA
    rw [← sum_image (f := fun z => exp (-r * torusDist x z))
      (g := scaleSite b) (fun y _ z _ h => metric_scale_injective h)]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => exp_nonneg _)).trans
      (coercive_sum_exp r hr x)
  · intro y
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ hA
    simp_rw [coercive_dist_comm _ (scaleSite b y)]
    exact coercive_sum_exp r hr (scaleSite b y)

end Phi44.Proofs
