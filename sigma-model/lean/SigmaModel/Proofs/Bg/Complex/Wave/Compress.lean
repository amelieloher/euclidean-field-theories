module

public import SigmaModel.Statements.Bg.Complex.Wave

/-!
# Wave compression

`SigmaModel.Bg.WaveCompress.proof` formalizes the projected equation at L5983.

-/

public section

open scoped InnerProductSpace

namespace SigmaModel.Bg

theorem WaveCompress.proof : WaveCompress.Stmt := by
  intro 𝕜 E K E' K' _ _ _ _ _ _ _ _ _ _ _ G G' J C hJ x v F Z hZ
  refine ⟨J.adjoint.continuous.comp hZ.cont, ?_⟩
  intro f h d hf hd
  obtain ⟨d', hJf, hJd⟩ := hJ f h d hf hd
  obtain ⟨p, pDeriv, pSecond, pPosition, pVelocity⟩ := hZ.weak _ _ d' hJf hJd
  simp only [ContinuousLinearMap.adjoint_inner_right, inner_sub_right]
  exact ⟨p, pDeriv, fun t => (pSecond t).congr_deriv (by rw [inner_add_left]; ring),
    pPosition, pVelocity⟩

end SigmaModel.Bg
