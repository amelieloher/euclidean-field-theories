module

public import SigmaModel.Proofs.Step.Orbit.ChartEven
public import SigmaModel.Defs.Observations

/-! The affine normalization at a single frame implies vanishing at every
aligned configuration by orthogonal invariance (L1859). -/

public section

namespace SigmaModel.Orbit

theorem aligned_test_zero {n r : ℕ} {𝕜 : Type} [RCLike 𝕜] (hn : 2 ≤ n)
    (x : Lattice) (Q : Finset Lattice) (E : Finset (EdgeOf Lattice))
    (f : Config Lattice n → 𝕜) (u N : ℝ) (hf : Periods.plane.IsTermAt r u x Q E f N)
    (htest : ∀ (e v : Amb n) (h : IsFrame e v), f (fun _ => tilt h 0) = 0)
    (e : Sph n) : f (fun _ => e) = 0 := by
  let a : Amb n := EuclideanSpace.single ⟨0, by omega⟩ 1
  let b : Amb n := EuclideanSpace.single ⟨1, by omega⟩ 1
  have hf₀ : IsFrame a b := isFrame_basis hn
  let R : Amb n ≃ₗᵢ[ℝ] Amb n := (ℝ ∙ (a - (e : Amb n)))ᗮ.reflection
  have hR : R a = (e : Amb n) :=
    Submodule.reflection_sub (hf₀.norm_e.trans (by simp : ‖(e : Amb n)‖ = 1).symm)
  have hq : rotConfig R (fun _ : Lattice => tilt hf₀ 0) = fun _ => e := by
    funext y
    apply Subtype.ext
    change R (tilt hf₀ 0 : Amb n) = e
    simpa [tilt] using hR
  rw [← hq, hf.invariant]
  exact htest _ _ hf₀

end SigmaModel.Orbit
