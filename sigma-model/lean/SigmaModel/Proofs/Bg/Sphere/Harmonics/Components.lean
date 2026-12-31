module

public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Defs

/-!
# HarmonicComponents

The symmetric traceless coefficient of a real component, as used at L7811.
-/

public section

namespace SigmaModel.Bg

theorem HarmonicComponents.proof : HarmonicComponents.Stmt := by
  intro n l P c h i
  classical
  let e : SpinTensor n l := EuclideanSpace.single i 1
  let S := symTraceless n l
  let T : SpinTensor n l := c • S.starProjection e
  refine ⟨T, Harmonics.isSymmetricTraceless_iff_mem T |>.2
    (S.smul_mem c (S.orthogonalProjectionOnto e).property), fun v => ?_⟩
  rw [spinHarmonic, (HarmonicDefs.proof n l P c h).1]
  change c * (S.starProjection (spinPower l v)) i = inner ℝ (c • S.starProjection e) _
  rw [inner_smul_left, RCLike.conj_to_real, S.inner_starProjection_left_eq_right]
  simp [e, EuclideanSpace.inner_single_left]

end SigmaModel.Bg
