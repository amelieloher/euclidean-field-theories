module

public import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation
public import SigmaModel.Defs.Obs.Class

/-! Relative orientation at the sampled anchor (L1826–L1831).
The construction uses the certified shortest rotation, as in Spin/Output/MovingPole.lean. -/

public section

namespace SigmaModel.Orbit

open Bg

/-- Realize the shortest rotation as a linear isometry on its literal domain. -/
noncomputable def poleRotation {n : ℕ} (a e : Sph n) : Amb n ≃ₗᵢ[ℝ] Amb n :=
  if h : -1 < inner ℝ (a : Amb n) (e : Amb n) then
    let R : Amb n →L[ℝ] Amb n := shortestRotation a e
    let L : Amb n →ₗᵢ[ℝ] Amb n := ⟨R.toLinearMap, (ShortestRotation.proof n a e h).1⟩
    LinearIsometryEquiv.ofSurjective L (LinearMap.injective_iff_surjective.mp L.injective)
  else LinearIsometryEquiv.refl ℝ (Amb n)

theorem poleRotation_apply {n : ℕ} (a e : Sph n)
    (h : -1 < inner ℝ (a : Amb n) (e : Amb n)) (v : Amb n) :
    poleRotation a e v = shortestRotation a e v := by
  rw [poleRotation, dite_eq_left h]
  rfl

theorem poleRotation_sends {n : ℕ} (a e : Sph n)
    (h : -1 < inner ℝ (a : Amb n) (e : Amb n)) : rotSpin (poleRotation a e) a = e := by
  apply Subtype.ext
  change poleRotation a e (a : Amb n) = (e : Amb n)
  rw [poleRotation_apply a e h]
  exact (ShortestRotation.proof n a e h).2.1

end SigmaModel.Orbit
