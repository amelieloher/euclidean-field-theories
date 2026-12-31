module

public import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation

/-!
# The inverse of the shortest rotation (for CompactMeanTransport, P2:L1710–1714)

For unit vectors `a`, `b` which are not antipodal, the shortest rotation from `b` to `a`
inverts the shortest rotation from `a` to `b`. This is the general lemma behind "the
transport back is the inverse".
-/

public section

namespace SigmaModel.Bg.Shortest

/-- The shortest rotation from `b` to `a` inverts the one from `a` to `b`. -/
theorem rotation_inverse_apply {n : ℕ} {a b : Amb n} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : -1 < inner ℝ a b) (v : Amb n) :
    shortestRotation b a (shortestRotation a b v) = v := by
  have hc : 1 + inner ℝ a b ≠ 0 := ne_of_gt (by linarith)
  have haa : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hbb : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  set k := (1 + inner ℝ a b)⁻¹ with hk
  set s := inner ℝ (a + b) v with hs
  set t := inner ℝ a v with ht
  have hkc : k * (1 + inner ℝ a b) = 1 := inv_mul_cancel₀ hc
  have hR : shortestRotation a b v = v - (k * s) • (a + b) + (2 * t) • b :=
    rotation_apply a b v
  have hsR : inner ℝ (b + a) (shortestRotation a b v) = -s + 2 * t * (1 + inner ℝ a b) := by
    have h1 : inner ℝ (a + b) (a + b) = 2 * (1 + inner ℝ a b) := by
      simp only [inner_add_left, inner_add_right, haa, hbb, real_inner_comm a b]
      ring
    have h2 : inner ℝ (a + b) b = 1 + inner ℝ a b := by rw [inner_add_left, hbb, add_comm]
    rw [add_comm b a, hR, inner_add_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, h1, h2, ← hs]
    linear_combination (-2 * s) * hkc
  have hbR : inner ℝ b (shortestRotation a b v) = t := by
    have h1 : inner ℝ b (a + b) = 1 + inner ℝ a b := by
      rw [inner_add_right, hbb, real_inner_comm a b, add_comm]
    have h2 : s = t + inner ℝ b v := by rw [hs, ht, inner_add_left]
    rw [hR, inner_add_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, h1, hbb]
    linear_combination (-s) * hkc - h2
  have hk' : (1 + inner ℝ b a)⁻¹ = k := by rw [hk, real_inner_comm a b]
  have hcoef : k * (-s + 2 * t * (1 + inner ℝ a b)) = 2 * t - k * s := by
    linear_combination (2 * t) * hkc
  rw [rotation_apply b a, hsR, hbR, hk', hcoef, hR]
  module

end SigmaModel.Bg.Shortest
