module

public import SigmaModel.Defs.FormCalc.Hodge
import SigmaModel.Proofs.Bg.Forms.HilbertMiddle.HodgeResolventParts
import SigmaModel.Proofs.FormCalc.Response.Graph

/-! The Hodge projection on exact data, L420, L4725–L4729, L6272–L6279.
The proof generalizes the complex identity in FormCalc/Response/Response.lean. -/

public section

namespace SigmaModel.ModelForms

open FormCalc Bg

variable {𝕜 E F H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- On an exact field, the joint projection norm is given by the incoming graph projection. -/
theorem exact_minPair_norm
    (G₀ : Submodule 𝕜 (WithLp 2 (E × F))) (G₁ : Submodule 𝕜 (WithLp 2 (F × H)))
    [G₀.HasOrthogonalProjection] [(jointGraph 𝕜 G₀ G₁).HasOrthogonalProjection]
    (hcomplex : ∀ u v, WithLp.toLp 2 (u, v) ∈ G₀ → WithLp.toLp 2 (v, (0 : H)) ∈ G₁)
    {u : E} {v : F} (huv : WithLp.toLp 2 (u, v) ∈ G₀) :
    ‖minPair (F := WithLp 2 (E × H)) (jointGraph 𝕜 G₀ G₁) v‖ ^ 2 =
      ‖(minPair G₀ u).snd‖ ^ 2 + ‖u - (minPair G₀ u).fst‖ ^ 2 := by
  let G := jointGraph 𝕜 G₀ G₁
  let m := minPair G₀ u
  let P : WithLp 2 (F × WithLp 2 (E × H)) :=
    WithLp.toLp 2 (m.snd, WithLp.toLp 2 (u - m.fst, 0))
  have hlift : SolvesGraphForm (E := F) (F := WithLp 2 (E × H)) G 1 v P :=
    HilbertMiddle.lift_unit_solution hcomplex huv (HilbertMiddle.minPair_solves G₀ u)
  have he : minPair (E := F) (F := WithLp 2 (E × H)) G v = P := by
    apply FormCalc.Response.minPair_unique G v P hlift.1
    intro w hw
    have h := hlift.2 w hw
    rw [RCLike.ofReal_one, one_mul] at h
    rw [inner_sub_left, sub_eq_iff_eq_add', ← h, add_comm]
  calc
    _ = ‖P‖ ^ 2 := congrArg (fun W : WithLp 2 (F × WithLp 2 (E × H)) => ‖W‖ ^ 2) he
    _ = ‖m.snd‖ ^ 2 + ‖WithLp.toLp 2 (u - m.fst, (0 : H))‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 P
    _ = _ := by rw [WithLp.norm_toLp_fst]

end SigmaModel.ModelForms
