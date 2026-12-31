module

public import SigmaModel.Defs.Lift.Products
public import SigmaModel.Proofs.Loc.FreeMoment.Stein

/-! Horizontal generator algebra at L3997–L3998 and L4009–L4014. -/

public section

namespace SigmaModel.LiftOneProof

open Bg

theorem generator_proj {n : ℕ} (e : Sph n) (u : Amb n) :
    inner ℝ (e : Amb n) (spinProj e u) = 0 ∧
      spinGenerator e (spinProj e u) = spinGenerator e u := by
  have he : ‖(e : Amb n)‖ = 1 := LocFreeMoment.spin_norm e
  refine ⟨?_, ?_⟩
  · simp [spinProj, inner_sub_right, real_inner_smul_right, he]
  · apply ContinuousLinearMap.ext
    intro v
    simp only [LocFreeMoment.spinGenerator_apply, spinProj, inner_sub_left,
      real_inner_smul_left, smul_sub, sub_smul, smul_smul]
    module

private theorem coord_linear {n : ℕ} (e : Amb n) (τ : RotPlane n) :
    ∃ f : Amb n →ₗ[ℝ] ℝ, ∀ u, f u = liftPlaneCoord τ (spinGenerator e u) := by
  let j := EuclideanSpace.single τ.val.1 (1 : ℝ)
  let g (u : Amb n) := inner ℝ e j * u τ.val.2 - inner ℝ u j * e τ.val.2
  refine ⟨{ toFun := g, map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro u v
    simp [g, inner_add_left]
    ring
  · intro c u
    simp [g, real_inner_smul_left]
    ring
  · intro u
    simp [g, j, liftPlaneCoord, spinMatrix, LocFreeMoment.spinGenerator_apply]

/-- A finite linear combination of horizontal generators at one spin stays horizontal. -/
theorem horizontal_combination {n : ℕ} {I : Type*} [Fintype I] (e : Sph n)
    (u : I → Amb n) (a : I → ℝ) :
    ∃ w : Amb n, inner ℝ (e : Amb n) w = 0 ∧ ∀ τ,
      ∑ j, a j * liftPlaneCoord τ (spinGenerator e (u j)) =
        liftPlaneCoord τ (spinGenerator e w) := by
  let v := ∑ j, a j • u j
  obtain ⟨ht, he⟩ := generator_proj e v
  refine ⟨spinProj e v, ht, fun τ => ?_⟩
  rw [he]
  obtain ⟨f, hf⟩ := coord_linear (e : Amb n) τ
  simp_rw [← hf]
  simp [v, map_sum, map_smul]

end SigmaModel.LiftOneProof
