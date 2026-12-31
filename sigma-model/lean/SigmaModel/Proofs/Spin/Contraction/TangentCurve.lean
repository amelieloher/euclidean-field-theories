module

public import SigmaModel.Proofs.Spin.Contraction.GraphVelocity

/-!
# Reading tangent directions in the fixed-pole chart

L3439. A variation that fixes the centre is the derivative of the graph
curve obtained from the tangent projection of its velocity.
-/

public section

namespace SigmaModel.SpinContraction

open Bg

private theorem project_linear {n : ℕ} (e : Amb n) (v : Amb n) :
    Bg.spinProj e v = v - inner ℝ e v • e := rfl

/-- The fixed-pole affine graph curve has the prescribed tangent velocity. -/
theorem graph_tangent_curve {n : ℕ} (e q : Sph n) (u : Amb n)
    (h : inner ℝ (e : Amb n) (q : Amb n) > 0)
    (hu : inner ℝ (q : Amb n) u = 0)
    (hsmall : ‖Bg.spinProj (e : Amb n) (q : Amb n)‖ ≤ 1 / 2) :
    let v := Bg.spinProj (e : Amb n) (q : Amb n)
    let k := Bg.spinProj (e : Amb n) u
    HasDerivAt (fun t : ℝ => √(1 - ‖v + t • k‖ ^ 2) • (e : Amb n) + v + t • k) u 0 := by
  intro v k
  have hE : ‖(e : Amb n)‖ = 1 := by simp
  have hQ : ‖(q : Amb n)‖ = 1 := by simp
  have hV : ‖v‖ ^ 2 = 1 - inner ℝ (e : Amb n) (q : Amb n) ^ 2 := by
    dsimp only [v]
    rw [project_linear, norm_sub_sq_real, real_inner_smul_right, real_inner_comm
      (q : Amb n) (e : Amb n), norm_smul, hE, hQ, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hheight : √(1 - ‖v‖ ^ 2) = inner ℝ (e : Amb n) (q : Amb n) := by
    rw [hV, show 1 - (1 - inner ℝ (e : Amb n) (q : Amb n) ^ 2) =
      inner ℝ (e : Amb n) (q : Amb n) ^ 2 by ring, Real.sqrt_sq h.le]
  obtain ⟨hd, _⟩ := affine_graph_deriv e v k (g := 1) (by simpa using hsmall)
  simp only [one_smul, one_pow, one_mul, hheight] at hd
  have hinner : inner ℝ v k = -(inner ℝ (e : Amb n) (q : Amb n) *
      inner ℝ (e : Amb n) u) := by
    dsimp only [v, k]
    rw [project_linear, project_linear, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq, hE, one_pow, hu,
      real_inner_comm (q : Amb n) (e : Amb n)]
    ring
  have hv : k - (inner ℝ v k / inner ℝ (e : Amb n) (q : Amb n)) • (e : Amb n) = u := by
    rw [hinner, neg_div, mul_comm, mul_div_cancel_right₀ _ h.ne', neg_smul]
    dsimp only [k]
    rw [project_linear]
    abel
  rw [hv] at hd
  have he : (fun t : ℝ => √(1 - ‖v + t • k‖ ^ 2) • (e : Amb n) + v + t • k) =
      fun t => √(1 - ‖v + t • k‖ ^ 2) • (e : Amb n) + (v + t • k) := by
    funext t
    abel
  rw [he]
  exact hd

end SigmaModel.SpinContraction
