module

public import SigmaModel.Defs.Mass.Tests
public import SigmaModel.Proofs.FormCalc.Cost.PlaneNorm
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow
public import SigmaModel.Proofs.Loc.FreeMoment.Stein

/-! Rotation identities used at L6349–L6353. -/

public section

namespace SigmaModel.MassNondegenerate

open Bg FormCalc
open scoped InnerProductSpace

noncomputable section

/-- The coordinate plane matrix, considered as a continuous linear map. -/
def generator {n : ℕ} (a : Fin n × Fin n) : Amb n →L[ℝ] Amb n :=
  (Matrix.toEuclideanLin (planeGen a.1 a.2)).toContinuousLinearMap

theorem generator_eq {n : ℕ} (a : Bg.RotPlane n) :
    generator a.val = -planeGenerator a := by
  ext1 v
  exact FormCalc.Cost.planeGen_eq_neg a v

theorem generator_skew {n : ℕ} {a : Fin n × Fin n} (ha : a ∈ planes n) :
    SpinSkew (generator a) := by
  let p : RotPlane n := ⟨a, by simpa [planes] using ha⟩
  rw [generator_eq p]
  intro u v
  simp only [neg_apply, inner_neg_left, inner_neg_right]
  rw [Harmonics.plane_skew p u v, neg_neg]

theorem generator_bound {n : ℕ} {a : Fin n × Fin n} (ha : a ∈ planes n) :
    ‖generator a‖ ≤ 2 := by
  let p : RotPlane n := ⟨a, by simpa [planes] using ha⟩
  rw [generator_eq p, norm_neg]
  simpa [planeGenerator, PiLp.norm_single] using
    LocFreeMoment.spinGenerator_norm (EuclideanSpace.single a.1 (1 : ℝ))
      (EuclideanSpace.single a.2 (1 : ℝ))

theorem generator_squares {n : ℕ} (u : Amb n) :
    ∑ a ∈ planes n, generator a (generator a u) = -((n : ℝ) - 1) • u := by
  rw [Finset.sum_subtype (p := fun a : Fin n × Fin n => a.1 < a.2)
    (F := inferInstanceAs (Fintype (RotPlane n))) (planes n) (by intro a; simp [planes])]
  simpa only [generator_eq, neg_apply, map_neg, neg_neg]
    using Harmonics.sum_plane_squares u

/-- Differentiating global orthogonal equivariance along a skew flow. -/
theorem equivariant_derivative {ι : Type*} [Fintype ι] {n : ℕ}
    (y : (ι → Amb n) → Amb n) (hy : Differentiable ℝ y)
    (he : ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) q,
      y (ambient (rotConfig g q)) = g (y (ambient q)))
    (B : Amb n →L[ℝ] Amb n) (hB : SpinSkew B) (q : Config ι n) :
    fderiv ℝ y (ambient q) (fun x => B (ambient q x)) = B (y (ambient q)) := by
  let c : ℝ → ι → Amb n := fun t => ambient (rotConfig (rotationExpIso B hB t) q)
  have hc : c 0 = ambient q := by
    funext x
    change NormedSpace.exp ((0 : ℝ) • B) (ambient q x) = _
    rw [rotationExp_zero]
    rfl
  have hd : HasDerivAt c (fun x => B (ambient q x)) 0 := by
    apply hasDerivAt_pi.mpr
    intro x
    have h := hasDerivAt_rotationExp_apply B 0 (ambient q x)
    rw [rotationExp_zero] at h
    exact h
  have h₁ := (hy (c 0)).hasFDerivAt.comp_hasDerivAt 0 hd
  have h₂ := hasDerivAt_rotationExp_apply B 0 (y (ambient q))
  rw [rotationExp_zero] at h₂
  have heq : y ∘ c = fun t => NormedSpace.exp (t • B) (y (ambient q)) :=
    funext fun t => he (rotationExpIso B hB t) q
  rw [heq] at h₁
  rw [hc] at h₁
  exact h₁.unique h₂

end

end SigmaModel.MassNondegenerate
