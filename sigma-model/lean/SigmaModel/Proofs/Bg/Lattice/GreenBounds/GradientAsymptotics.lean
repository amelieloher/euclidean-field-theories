module

public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.PlaneGradient
public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.TorusGradient

/-!
# Green gradient asymptotics

`GreenGradientAsymptotics.Stmt` records the plane leading term and the
square-torus quadratic correction at L2593–L2598.
-/

public section

namespace SigmaModel.Bg

theorem GreenGradientAsymptotics.proof : GreenGradientAsymptotics.Stmt := by
  obtain ⟨A, hA, hplane⟩ := GreenBounds.plane_gradient_asymptotic
  obtain ⟨B, hB, htorus⟩ := GreenBounds.torus_gradient_asymptotic
  refine ⟨A + B, by positivity, fun u x hx => ?_⟩
  intro R q
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hx
  refine ⟨(hplane u x hx).trans (div_le_div_of_nonneg_right (by linarith) (by positivity)), ?_⟩
  intro s _ hs hxs gs
  have hs₀ : 0 < (s : ℝ) := by exact_mod_cast NeZero.pos s
  refine (htorus u x s hs hxs).trans ?_
  have h := GreenBounds.latticeRadius_nonneg x
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (show B ≤ A + B by linarith) (sq_nonneg _)

end SigmaModel.Bg
