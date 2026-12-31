module

public import SigmaModel.Proofs.Del.RefinementEstimates.GradientStep
public import SigmaModel.Proofs.Del.RefinementEstimates.DerivativeTotals
public import SigmaModel.Proofs.Del.RefinementEstimates.TowerGeometry

/-!
# DelRefinementEstimates: continuum estimates for a sequence of actual meshes
P2:L4461–4466, with the derivative estimates summed directly on physical disks.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact Del MeasureTheory

/-- The side, lifted origin, and spin values of each sampled mesh. -/
structure MeshSequence where
  side : ℕ → ℕ
  side_pos : ∀ j, NeZero (side j)
  origin : ∀ j, Site (side j) (side j)
  spin : ∀ j, Config (Site (side j) (side j)) 3

attribute [instance] MeshSequence.side_pos

/-- The actual piecewise affine field of a sample at the indicated depth. -/
@[expose] noncomputable def MeshSequence.field (Q : MeshSequence) (L j : ℕ) : JoinContField :=
  affineField (meshSpacing L j) (Q.origin j) (Q.spin j)

/-- The next square of lattice cells about a physical point. -/
@[expose] noncomputable def MeshSequence.centre (Q : MeshSequence) (L j : ℕ) (z : E2) :=
  meshSite (Q.origin j) (meshIndex (meshSpacing L j) z)

/-- The counting norm of the sample's second differences on that square. -/
@[expose] noncomputable def MeshSequence.curvature (Q : MeshSequence) (L j : ℕ) (z : E2) (p : ℕ) :=
  secondDifferenceSq (Q.centre L j z) p (Q.spin j)

/-- Coefficient of the per-direction gradient increment at radius d. -/
@[expose] noncomputable def gradientConstant (L : ℕ) (d C₀ C₁ : ℝ) : ℝ :=
  3*(9216*((L : ℝ)^2+1)*C₀+Real.pi*d^2*(4*C₁^2))

/-- Apply the common quotient estimate to two successive fields in a sequence. -/
theorem MeshSequence.gradient_step (Q : MeshSequence) {L j : ℕ} (hL : 1 ≤ L)
    {d C₀ C₁ : ℝ} (hd : 0 ≤ d) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (z : E2)
    (hside : ∀ l ∈ ({j,j+1} : Finset ℕ), 2*Nat.ceil ((d+6)/meshSpacing L l) < Q.side l)
    (hcurv : ∀ l ∈ ({j,j+1} : Finset ℕ), Q.curvature L l z
      (Nat.ceil ((d+6)/meshSpacing L l)) ≤ C₀*meshSpacing L l^(4/5 : ℝ))
    (hval : ∀ w ∈ Metric.closedBall z (d+2),
      ‖Q.field L (j+1) w-Q.field L j w‖ ≤ C₁*meshSpacing L j^(9/10 : ℝ)) (i : Fin 2) :
    let e := fun w => ‖(fderiv ℝ (Q.field L (j+1)) w-fderiv ℝ (Q.field L j) w)
      (EuclideanSpace.single i 1)‖^2
    IntegrableOn e (Metric.closedBall z d) ∧
      (∫ w in Metric.closedBall z d, e w) ≤
        gradientConstant L d C₀ C₁*meshSpacing L j^(3/10 : ℝ) := by
  have h₀ : j ∈ ({j,j+1} : Finset ℕ) := Finset.mem_insert_self ..
  have h₁ : j+1 ∈ ({j,j+1} : Finset ℕ) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have H := adjacent_gradient_bound hL (meshSpacing_pos (by omega : 0 < L) j)
    (meshSpacing_le_one hL j) hd hC₀ hC₁ z (Q.origin (j+1)) (Q.centre L (j+1) z)
    (Q.origin j) (Q.centre L j z) (Q.spin (j+1)) (Q.spin j)
  have he := meshSpacing_succ L j
  have hc₀ := hcurv j h₀
  have hc₁ := hcurv (j+1) h₁
  have hs₁ := hside (j+1) h₁
  unfold MeshSequence.curvature at hc₀ hc₁
  unfold MeshSequence.centre at hc₀ hc₁ H
  unfold MeshSequence.field at hval ⊢
  rw [he] at hc₁ hs₁ hval H ⊢
  exact H rfl rfl hs₁ (hside j h₀) hc₁ hc₀ hval i

end SigmaModel.DelRefinementEstimates
