module

public import SigmaModel.Defs.FormCalc.Hodge
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Linarith

/-!
# Gradient solution in the presence of a gap

The zero-mass inversion on the span of gradients in L6277–L6281.
-/

public section

open scoped InnerProductSpace NNReal

namespace SigmaModel.FormCalc.Mass

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- A closed gradient graph with a gap on the orthogonal complement of a unit
kernel vector admits a gradient solution to the centred adjoint equation. -/
theorem gradientSolution (G : Submodule 𝕜 (WithLp 2 (E × F)))
    (hG : IsClosed (G : Set (WithLp 2 (E × F)))) (e f : E)
    (he : ⟪e, e⟫_𝕜 = 1) (heG : WithLp.toLp 2 (e, (0 : F)) ∈ G)
    (C : ℝ≥0) (hgap : ∀ u d, WithLp.toLp 2 (u, d) ∈ G →
      ⟪e, u⟫_𝕜 = 0 → ‖u‖ ≤ C * ‖d‖) :
    ∃ u W, WithLp.toLp 2 (u, W) ∈ G ∧
      Bg.GraphAdjoint G W (f - ⟪e, f⟫_𝕜 • e) := by
  let J := (innerSL 𝕜 e).comp (WithLp.fstL 2 𝕜 E F)
  let K := G ⊓ J.toLinearMap.ker
  have hK : IsClosed (K : Set (WithLp 2 (E × F))) := hG.inter J.isClosed_ker
  let : CompleteSpace K := hK.completeSpace_coe
  let A := (WithLp.sndL 2 𝕜 E F).comp K.subtypeL
  let B := (WithLp.fstL 2 𝕜 E F).comp K.subtypeL
  have hbound (x : K) : ‖B x‖ ≤ C * ‖A x‖ := hgap _ _ x.property.1 x.property.2
  have hA : AntilipschitzWith (C + 1) A := by
    apply A.antilipschitz_of_bound
    intro x
    have h := hbound x
    change ‖(x : WithLp 2 (E × F))‖ ≤ (↑C + 1) * ‖A x‖
    have hsq := WithLp.prod_norm_sq_eq_of_L2 (x : WithLp 2 (E × F))
    change ‖(x : WithLp 2 (E × F))‖ ^ 2 = ‖B x‖ ^ 2 + ‖A x‖ ^ 2 at hsq
    nlinarith [norm_nonneg (A x), norm_nonneg (B x), C.coe_nonneg,
      mul_nonneg C.coe_nonneg (sq_nonneg ‖A x‖),
      mul_nonneg (sub_nonneg.mpr h) (add_nonneg (mul_nonneg C.coe_nonneg
        (norm_nonneg (A x))) (norm_nonneg (B x)))]
  let R := A.toLinearMap.range
  have hR : IsClosed (R : Set F) := (hA.isClosedEmbedding A.uniformContinuous).isClosed_range
  let : CompleteSpace R := hR.completeSpace_coe
  let S : K ≃L[𝕜] R := ContinuousLinearEquiv.ofBijective A.rangeRestrict
    (LinearMap.ker_eq_bot.mpr (fun x y h => hA.injective (congrArg Subtype.val h)))
    (LinearMap.range_eq_top.mpr fun ⟨y, x, hx⟩ => ⟨x, Subtype.ext hx⟩)
  let L := B.comp S.symm.toContinuousLinearMap
  let W : R := L.adjoint (f - ⟪e, f⟫_𝕜 • e)
  let x := S.symm W
  have hx : A x = W.val := congrArg Subtype.val (S.apply_symm_apply W)
  refine ⟨B x, W.val, ?_, ?_⟩
  · rw [← hx]
    exact x.property.1
  · intro w hw
    have hy : WithLp.toLp 2 (w.fst - ⟪e, w.fst⟫_𝕜 • e, w.snd) ∈ K := by
      refine ⟨?_, ?_⟩
      · have hv := G.sub_mem hw (G.smul_mem ⟪e, w.fst⟫_𝕜 heG)
        change WithLp.toLp 2 (w.fst - ⟪e, w.fst⟫_𝕜 • e, w.snd - ⟪e, w.fst⟫_𝕜 • 0) ∈ G at hv
        change WithLp.toLp 2 (w.fst - ⟪e, w.fst⟫_𝕜 • e, w.snd) ∈ G
        simpa only [smul_zero, sub_zero] using hv
      · change ⟪e, w.fst - ⟪e, w.fst⟫_𝕜 • e⟫_𝕜 = 0
        rw [inner_sub_right, inner_smul_right, he, mul_one, sub_self]
    let y : K := ⟨_, hy⟩
    have h := L.adjoint_inner_left (S y) (f - ⟪e, f⟫_𝕜 • e)
    change ⟪W, S y⟫_𝕜 = ⟪f - ⟪e, f⟫_𝕜 • e, L (S y)⟫_𝕜 at h
    have hL : L (S y) = w.fst - ⟪e, w.fst⟫_𝕜 • e := by
      change B (S.symm (S y)) = _
      rw [S.symm_apply_apply]
      rfl
    rw [hL, inner_sub_right, inner_smul_right] at h
    have horth : ⟪f - ⟪e, f⟫_𝕜 • e, e⟫_𝕜 = 0 := by
      rw [← inner_conj_symm, inner_sub_right, inner_smul_right, he, mul_one, sub_self,
        map_zero]
    rw [horth, mul_zero, sub_zero] at h
    exact h.symm

end SigmaModel.FormCalc.Mass
