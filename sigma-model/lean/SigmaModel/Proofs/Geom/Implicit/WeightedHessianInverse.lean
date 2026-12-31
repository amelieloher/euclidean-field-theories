module

public import SigmaModel.Statements.Geom.Implicit
public import SigmaModel.Proofs.Compact.Covariance.RealResolvent
public import SigmaModel.Proofs.Obs.Window.Budget

/-! Proof of WeightedHessianInverse, P2:L1049 and P2:L1063.
Use the real Combes–Thomas estimate and the absolute quadratic form bound
for the perturbation. -/

public section

open scoped Matrix

namespace SigmaModel

theorem WeightedHessianInverse.proof : WeightedHessianInverse.Stmt := by
  intro C a γ κ hC ha hγ hκ
  let ε := min 1 (γ / (2 * κ))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  obtain ⟨hb, h⟩ := CompactCovarianceAux.realCombesThomas (C + 1) a (γ / 2) κ
    (by positivity) ha (by positivity) hκ.le
  refine ⟨ε, _, 2 * (γ / 2)⁻¹, hε, hb, by positivity, ?_⟩
  intro X _ _ _ A B _ hcoer hA hrow hAB
  have hrow1 : ∀ x : X, ∑ y, Real.exp (-a * dist x y) ≤ κ := fun x =>
    (Finset.sum_le_sum fun y _ => Real.exp_le_exp.2 (by
      nlinarith [mul_nonneg ha.le (dist_nonneg (x := x) (y := y))])).trans (hrow x)
  have hεκ : ε * κ ≤ γ / 2 := by
    calc
      _ ≤ γ / (2 * κ) * κ := mul_le_mul_of_nonneg_right (min_le_right _ _) hκ.le
      _ = _ := by field_simp
  have hbudget : ObsWindow.MatrixBudget (fun x y : X => dist x y) 0 (B - A) (γ / 2) := by
    constructor
    · intro x
      simp only [zero_mul, Real.exp_zero, one_mul, Matrix.sub_apply]
      calc
        _ ≤ ∑ y, ε * Real.exp (-a * dist x y) :=
          Finset.sum_le_sum fun y _ => hAB x y
        _ ≤ ε * κ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hrow1 x) hε.le
        _ ≤ _ := hεκ
    · intro x
      simp only [zero_mul, Real.exp_zero, one_mul, Matrix.transpose_apply, Matrix.sub_apply]
      calc
        _ ≤ ∑ y, ε * Real.exp (-a * dist x y) :=
          Finset.sum_le_sum fun y _ => by rw [dist_comm x y]; exact hAB y x
        _ ≤ ε * κ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hrow1 x) hε.le
        _ ≤ _ := hεκ
  refine h X B (fun x y => ?_) hrow (fun f => ?_)
  · have h1 := hA x y
    have h2 := (hAB x y).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_nonneg _))
    calc
      |B x y| = |A x y + (B x y - A x y)| := by ring_nf
      _ ≤ |A x y| + |B x y - A x y| := abs_add_le _ _
      _ ≤ _ := by linarith
  · have hq (D : Matrix X X ℝ) :
        f ⬝ᵥ (D *ᵥ f) = Compact.quadratic D f := by
      simp only [Compact.quadratic, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    have h0 := hcoer f
    change γ * (∑ x, f x ^ 2) ≤ f ⬝ᵥ (A *ᵥ f) at h0
    rw [hq] at h0
    have hd := ObsWindow.abs_quad_le hbudget le_rfl (fun _ _ => dist_nonneg) f
    rw [hq] at hd
    have he : Compact.quadratic (B - A) f =
        Compact.quadratic B f - Compact.quadratic A f := by
      simp only [Compact.quadratic, Matrix.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [he] at hd
    linarith [(abs_le.1 hd).1]

end SigmaModel
