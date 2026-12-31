module

public import SigmaModel.Defs.Loc.History
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform

/-!
# Rotating the observation for SpinCentredContraction

The kernels in the realized prediction of L3297–L3302 are invariant
under a common orthogonal rotation of input and output.
-/

public section

namespace SigmaModel.SpinContraction

open MeasureTheory

private theorem rotated_normalizer {n : ℕ} (R : Amb n ≃ₗᵢ[ℝ] Amb n) (b : ℝ) (u : Amb n) :
    (∫ q : Sph n, Real.exp (-b * ‖(q : Amb n) - R u‖ ^ 2 / 2) ∂sphUnif n) =
      ∫ q : Sph n, Real.exp (-b * ‖(q : Amb n) - u‖ ^ 2 / 2) ∂sphUnif n := by
  let f := fun q : Sph n => Real.exp (-b * ‖(q : Amb n) - R u‖ ^ 2 / 2)
  have hf : Measurable f := by dsimp only [f]; fun_prop
  have h := Bg.SphereUniform.proof n R
  change (∫ q, f q ∂sphUnif n) = _
  calc
    _ = ∫ q, f q ∂(sphUnif n).map (rotSpin R) := by rw [h.map_eq]
    _ = _ := by
      rw [integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]
      simp only [f, rotSpin, ← map_sub R, R.norm_map]

private theorem rotated_kernel {n : ℕ} (g : StepGrid) (b : ℝ)
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (s : Lattice → Amb n) (v : Amb n) :
    g.blockKernel b (fun k => R (s k)) (R v) = g.blockKernel b s v := by
  have hm : g.mean (fun k => R (s k)) = R (g.mean s) := by
    rw [StepGrid.mean, StepGrid.mean, map_sum]
    simp only [map_smul]
  unfold StepGrid.blockKernel
  simp only [hm, R.norm_map, ← R.map_smul, ← map_sub R, rotated_normalizer]

/-- Rotate both ends of the finite observation transition. -/
theorem transition_rotate {n : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ) (i : ℕ)
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :
    X.locTransition g b i (rotConfig R q) (rotConfig R V) = X.locTransition g b i q V := by
  unfold TorusChain.locTransition
  refine Finset.prod_congr rfl fun y _ => ?_
  exact rotated_kernel (g i) (b i) R _ _

end SigmaModel.SpinContraction
