module

public import SigmaModel.Proofs.Euclid.Inverse.Hessian
public import SigmaModel.Proofs.Euclid.Inverse.Quadratic

/-! # EuclidConjugation, P2:L2543, L2566–2569.
The symmetric error is controlled by a weighted second moment. -/

public section

open Finset

namespace SigmaModel
namespace EuclidInverse

private theorem rate_bounds (a γ M : ℝ) (ha : 0 < a) (hγ : 0 < γ) (hM : 0 ≤ M) :
    0 < euclidRate γ a M ∧ euclidRate γ a M ≤ a ∧
      (euclidRate γ a M)^2 * M ≤ γ / 2 := by
  have hn : 0 < γ / (2 * (M + 1)) := by positivity
  have hp : 0 < Real.sqrt (γ / (2 * (M + 1))) := Real.sqrt_pos.2 hn
  have hrate : 0 < euclidRate γ a M := lt_min ha hp
  have hr : euclidRate γ a M ≤ Real.sqrt (γ / (2 * (M + 1))) := min_le_right _ _
  have hs : (euclidRate γ a M)^2 ≤ γ / (2 * (M + 1)) := by
    rw [← Real.sq_sqrt hn.le]
    nlinarith
  refine ⟨hrate, min_le_left _ _, ?_⟩
  calc
    _ ≤ (γ / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right hs hM
    _ ≤ γ / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity : 0 < 2 * (M + 1))
        (by norm_num : (0 : ℝ) < 2)]
      nlinarith

private theorem site_sq {ι : Type} [Fintype ι] {d : ℕ}
    (v : EuclidCoords ι d) (x : ι) :
    ‖euclidSite v x‖ ^ 2 = ∑ k, v (x,k) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [euclidSite, Real.norm_eq_abs, sq_abs]

private theorem conjugation : EuclidConjugation.Stmt := by
  intro ι _ _ _ d γ a M W B hW hB w hw z v
  classical
  obtain ⟨hr, hra, hrM⟩ := rate_bounds a γ M hB.1 hW.1 hB.2.1
  let r := euclidRate γ a M
  let Q (x y : ι) := ∑ k : Fin d, ∑ l : Fin d,
    v (x,k) * euclidHess W z (x,k) (y,l) * v (y,l)
  let N (x : ι) := ‖euclidSite v x‖
  let E (x y : ι) := r ^ 2 * (dist x y ^ 2 * Real.exp (a * dist x y) * B x y)
  have hN (x : ι) : 0 ≤ N x := norm_nonneg _
  have hE (x y : ι) : 0 ≤ E x y := by
    unfold E
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (hB.2.2.1 x y).1)
  have hEs (x y : ι) : E x y = E y x := by
    simp [E, dist_comm x y, (hB.2.2.1 x y).2]
  have hEr (x : ι) : ∑ y, E x y ≤ γ / 2 := by
    simp only [E, ← mul_sum]
    exact (mul_le_mul_of_nonneg_left (hB.2.2.2.2 x) (sq_nonneg r)).trans hrM
  have hQs (x y : ι) : Q x y = Q y x := by
    unfold Q
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [hess_symm hW.2.1 z (x,l) (y,k)]
    ring
  have hQb (x y : ι) : |Q x y| ≤ B x y * N x * N y :=
    hB.2.2.2.1 z x y (fun k => v (x,k)) (fun l => v (y,l))
  have he (x y : ι) :
      (Real.cosh (w x - w y) - 1) * Q x y ≥ -(E x y * N x * N y) := by
    obtain ⟨h0, h1⟩ := cosh_error (w x - w y)
    have h2 : |w x - w y| ≤ r * dist x y := hw x y
    have h3 : Real.exp |w x - w y| ≤ Real.exp (a * dist x y) :=
      Real.exp_le_exp.mpr (h2.trans (mul_le_mul_of_nonneg_right hra dist_nonneg))
    have h4 : Real.cosh (w x - w y) - 1 ≤
        (r * dist x y)^2 * Real.exp (a * dist x y) :=
      h1.trans (mul_le_mul (by gcongr) h3 (by positivity) (by positivity))
    have h5 := mul_le_mul h4 (hQb x y) (abs_nonneg _) (by positivity :
      0 ≤ (r * dist x y)^2 * Real.exp (a * dist x y))
    rw [← abs_of_nonneg h0, ← abs_mul] at h5
    have h6 : (r * dist x y)^2 * Real.exp (a * dist x y) *
        (B x y * N x * N y) = E x y * N x * N y := by unfold E; ring
    rw [h6] at h5
    exact neg_le.mp ((neg_le_abs _).trans h5)
  have hq : γ * (∑ c, v c ^ 2) ≤ ∑ x, ∑ y, Q x y := by
    refine (hW.2.2.1 z v).trans_eq ?_
    simp only [Fintype.sum_prod_type, Q]
    apply sum_congr rfl fun x _ => ?_
    exact sum_comm
  have hsq : (∑ x, N x ^ 2) = ∑ c, v c ^ 2 := by
    simp only [N, site_sq, Fintype.sum_prod_type]
  have herr : -(γ / 2 * ∑ c, v c ^ 2) ≤
      ∑ x, ∑ y, (Real.cosh (w x - w y) - 1) * Q x y := by
    have h := row_quadratic E hE hEs (γ / 2) hEr N
    rw [hsq] at h
    calc
      _ ≤ -(∑ x, ∑ y, E x y * N x * N y) := neg_le_neg h
      _ ≤ _ := by simp only [← sum_neg_distrib]; exact sum_le_sum fun x _ =>
                    sum_le_sum fun y _ => he x y
  have hconj :
      (∑ c, ∑ e, Real.exp (w c.1 - w e.1) * v c * euclidHess W z c e * v e) =
      ∑ x, ∑ y, Real.exp (w x - w y) * Q x y := by
    simp only [Fintype.sum_prod_type, Q, mul_sum]
    apply sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  rw [hconj, symmetrize w Q hQs]
  linarith

end EuclidInverse

theorem EuclidConjugation.proof : EuclidConjugation.Stmt :=
  EuclidInverse.conjugation

end SigmaModel

