module

public import SigmaModel.Proofs.Spin.Divergence.ChartField
public import SigmaModel.Proofs.Spin.Divergence.SpatialEnvelope

/-!
# From the inverse site envelope to the sphere field

L3312, L3358–L3360. Injectivity of the label map removes the sum in the
returned field, and its readout derivative supplies one noise factor.
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.SpinDivergence.ChartTransfer

open Bg LiftFlatScore

theorem field_site_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X G : Type} [Fintype X] [DecidableEq X]
      (D : ChartTransfer X G n) (u : (X × Fin n → ℝ) → X × Fin n → ℝ)
      (q : Config G n) (x : X),
      ‖D.field u (ambientConfig q) (D.label x)‖ ≤
        C * D.noise * ‖siteVector x (u (D.coords (ambientConfig q)))‖ := by
  obtain ⟨C,hC,h⟩ := chart_site_derivative_bound n
  refine ⟨C,hC,?_⟩
  intro X G _ _ D u q x
  classical
  let z := D.coords (ambientConfig q)
  have hz : 0 < D.σ := by linarith [D.sigma_ge]
  have hg := D.small
  rw [← abs_of_pos D.noise_pos] at hg
  rw [D.field_on_sphere]
  by_cases hp : ∀ y, 0 < inner ℝ (D.pole : Amb n) (q (D.label y) : Amb n)
  · rw [ite_eq_left hp, Finset.sum_eq_single x]
    · rw [norm_smul, Real.norm_of_nonneg (D.cutoff_nonneg _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (D.cutoff_le_one _)).trans ?_
      exact (h D.pole D.noise D.σ hz hg z (u z) x).2.trans_eq (by rw [abs_of_pos D.noise_pos])
    · intro y hy hne
      exact (hne (D.label.injective (Finset.mem_filter.mp hy).2)).elim
    · simp
  · rw [ite_eq_right hp, norm_zero]
    exact mul_nonneg (mul_nonneg hC D.noise_pos.le) (norm_nonneg _)

end SigmaModel.SpinDivergence.ChartTransfer
