module

public import SigmaModel.Defs.Mob.Waves
public import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphComplex
public import SigmaModel.Proofs.Bg.Forms.Penalty.ConstantSpeed

/-!
# Projection of a one-form onto gradients (L5541–L5545)

The gradient range is contained in the kernel of the exterior derivative.
Its projection is therefore bounded by the finite-radius cost.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.MobTrialDifference

open FormCalc

/-- If a subspace embeds in the first coordinate of a closed graph, its
projection is bounded by the projection onto the graph. -/
theorem projection_le_pair {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (E : Submodule ℂ H) [E.HasOrthogonalProjection]
    (K : Submodule ℂ (WithLp 2 (H × F))) [K.HasOrthogonalProjection]
    (hE : ∀ V ∈ E, WithLp.toLp 2 (V, (0 : F)) ∈ K) (U : H) :
    ‖E.starProjection U‖ ≤ ‖minPair K U‖ := by
  let P := minPair K U
  have heq : E.starProjection U = E.starProjection P.fst := by
    rw [← sub_eq_zero, ← map_sub, Submodule.starProjection_apply_eq_zero_iff]
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro V hV
    have h := K.starProjection_inner_eq_zero (WithLp.toLp 2 (U, 0))
      (WithLp.toLp 2 (V, 0)) (hE V hV)
    change ⟪WithLp.toLp 2 (U, 0) - P, WithLp.toLp 2 (V, 0)⟫_ℂ = 0 at h
    rw [WithLp.prod_inner_apply] at h
    simpa using h
  rw [heq]
  exact (E.norm_starProjection_apply_le _).trans (WithLp.norm_fst_le _ _)

/-- The gradient projection has norm at most that of the cost pair at any
nonzero constant speed, for every finite spin law. -/
theorem gradient_projection_le_pair {ι : Type} [Fintype ι] {n : ℕ}
    (ν : Measure (Config ι n)) [IsFiniteMeasure ν] (c : ℝ) (hc : c ≠ 0)
    (U : FormSp ℂ ν 1) :
    ‖mobProjectGradient ν U‖ ≤ ‖minPair (extGraph ℂ ν (fun _ => c) 1) U‖ := by
  let G := extGraph ℂ ν (fun _ => 1) 0
  let E := (G.map (WithLp.sndL 2 ℂ _ _).toLinearMap).topologicalClosure
  let K := extGraph ℂ ν (fun _ => c) 1
  let J := (WithLp.prodContinuousLinearEquiv 2 ℂ (FormSp ℂ ν 1)
    (FormSp ℂ ν 2)).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℂ _).prod 0)
  have hJ (V : FormSp ℂ ν 1) : J V = WithLp.toLp 2 (V, 0) := rfl
  have hE : E ≤ K.comap J.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · rintro V ⟨W, hW, rfl⟩
      change J W.snd ∈ K
      rw [hJ]
      have h := (Bg.ExtGraphComplex.proof ℂ ι n 0 ν (fun _ => 1)).1 W.fst W.snd hW
      have h' := (Bg.Penalty.constSpeed_mem_iff c hc W.snd (0 : FormSp ℂ ν 2)).mp h
      simpa only [smul_zero] using h'
    · exact (Submodule.isClosed_topologicalClosure _).preimage J.continuous
  let : CompleteSpace E := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  change ‖E.starProjection U‖ ≤ ‖minPair K U‖
  exact projection_le_pair E K (fun V hV => hJ V ▸ hE hV) U

end SigmaModel.MobTrialDifference
