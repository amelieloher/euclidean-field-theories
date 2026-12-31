module

public import SigmaModel.Defs.FormCalc.Hodge
import Mathlib.Tactic.Linarith

/-! Graph projection residual estimates for the variational identity and
contraction in L6373–L6379. -/

public section

open scoped InnerProductSpace

namespace SigmaModel.MassPairingProof

open FormCalc

/-- The first component of a graph projection residual has norm at most the input norm. -/
theorem norm_graph_residual_le {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (G : Submodule 𝕜 (WithLp 2 (E × F))) [G.HasOrthogonalProjection] (f : E) :
    ‖f - (minPair G f).fst‖ ≤ ‖f‖ := by
  let x : WithLp 2 (E × F) := WithLp.toLp 2 (f, 0)
  have h := WithLp.norm_fst_le E (x - G.starProjection x)
  change ‖f - (minPair G f).fst‖ ≤ ‖x - G.starProjection x‖ at h
  rw [← Submodule.starProjection_orthogonal_val] at h
  exact h.trans (by simpa [x] using Gᗮ.norm_starProjection_apply_le x)

/-- The squared norm of the graph projection residual is the lost squared projection norm. -/
theorem graph_residual_sq {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (G : Submodule 𝕜 (WithLp 2 (E × F))) [G.HasOrthogonalProjection] (f : E) :
    ‖f - (minPair G f).fst‖ ^ 2 + ‖(minPair G f).snd‖ ^ 2 =
      ‖f‖ ^ 2 - ‖minPair G f‖ ^ 2 := by
  let x : WithLp 2 (E × F) := WithLp.toLp 2 (f, 0)
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection x G
  rw [Submodule.starProjection_orthogonal_val, WithLp.prod_norm_sq_eq_of_L2 x,
    WithLp.prod_norm_sq_eq_of_L2 (x - G.starProjection x)] at h
  change ‖f‖ ^ 2 + ‖(0 : F)‖ ^ 2 =
    ‖minPair G f‖ ^ 2 + (‖f - (minPair G f).fst‖ ^ 2 +
      ‖0 - (minPair G f).snd‖ ^ 2) at h
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, zero_sub, norm_neg] at h
  linarith

end SigmaModel.MassPairingProof
