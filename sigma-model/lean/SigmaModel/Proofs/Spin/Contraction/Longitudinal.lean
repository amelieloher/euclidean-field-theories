module

public import SigmaModel.Defs.Spin.Harmonic
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Existence
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Algebra
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow

/-!
# The common rotation leaves the longitudinal derivative unchanged

L3465. The paired rotation of a test and the harmonic at its centre
preserves their inner product.
-/

public section

namespace SigmaModel.SpinContraction

open Bg NormedSpace

private theorem tensor_rotation_add {n l : ℕ} (R : Amb n ≃ₗᵢ[ℝ] Amb n)
    (u v : Tensor n l) : tensorRot R (u + v) = tensorRot R u + tensorRot R v := by
  ext i
  change (∑ j, (u j + v j) * (∏ k, R (EuclideanSpace.single (j k) 1) (i k))) =
    (∑ j, u j * (∏ k, R (EuclideanSpace.single (j k) 1) (i k))) +
      ∑ j, v j * (∏ k, R (EuclideanSpace.single (j k) 1) (i k))
  simp only [add_mul, Finset.sum_add_distrib]

private theorem tensor_rotation_inner {n l : ℕ} (R : Amb n ≃ₗᵢ[ℝ] Amb n)
    (u v : Tensor n l) : inner ℝ (tensorRot R u) (tensorRot R v) = inner ℝ u v := by
  have h := norm_add_sq_real (tensorRot R u) (tensorRot R v)
  rw [← tensor_rotation_add, Harmonics.tensorRot_norm,
    Harmonics.tensorRot_norm, Harmonics.tensorRot_norm, norm_add_sq_real] at h
  linarith only [h]

private theorem harmonic_rotation {n l : ℕ} (hn : 2 ≤ n) (R : Amb n ≃ₗᵢ[ℝ] Amb n)
    (q : Sph n) : harmonic l (rotSpin R q) = tensorRot R (harmonic l q) := by
  obtain ⟨P, c, hP⟩ := Harmonics.proof n l hn
  rw [← (HarmonicDefs.proof n l P c hP).2 (rotSpin R q),
    ← (HarmonicDefs.proof n l P c hP).2 q]
  exact Harmonics.harmonic_rotate P c hP R q

theorem longitudinal_invariant {S : Finset Lattice} {n l : ℕ} (hn : 2 ≤ n)
    (o : S) {F : (S → Amb n) → Tensor n l} (hF : SpinTensorEquivariant F)
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config S n) :
    spinParallel o F (ambientConfig (rotConfig R q)) = spinParallel o F (ambientConfig q) := by
  unfold spinParallel
  rw [hF R q]
  change inner ℝ (tensorRot R (F (ambientConfig q))) (harmonic l (rotSpin R (q o))) = _
  rw [harmonic_rotation hn, tensor_rotation_inner, ambientConfig]

theorem longitudinal_common_rotation_zero {S : Finset Lattice} {n l : ℕ} (hn : 2 ≤ n)
    (o : S) {F : (S → Amb n) → Tensor n l} {q : Config S n}
    (hF : SpinTensorEquivariant F)
    (hd : DifferentiableAt ℝ (spinParallel o F) (ambientConfig q))
    (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) :
    fderiv ℝ (spinParallel o F) (ambientConfig q) (fun y => A (q y)) = 0 := by
  let c (t : ℝ) := fun y : S => rotationExpIso A hA t (q y)
  have hc₀ : c 0 = ambientConfig q := by
    funext y
    change (exp ((0 : ℝ) • A)) (q y) = q y
    rw [rotationExp_zero]
    rfl
  have hc : HasDerivAt c (fun y => A (q y)) 0 := by
    apply hasDerivAt_pi.mpr
    intro y
    have h := hasDerivAt_rotationExp_apply A 0 (q y)
    rw [rotationExp_zero] at h
    exact h
  have hd' : HasFDerivAt (spinParallel o F) (fderiv ℝ (spinParallel o F) (ambientConfig q))
      (c 0) := hc₀.symm ▸ hd.hasFDerivAt
  have he : (spinParallel o F) ∘ c = fun _ => spinParallel o F (ambientConfig q) :=
    funext fun t => longitudinal_invariant hn o hF (rotationExpIso A hA t) q
  have hr := hd'.comp_hasDerivAt 0 hc
  rw [he] at hr
  exact (hasDerivAt_const 0 (spinParallel o F (ambientConfig q))).unique hr |>.symm

end SigmaModel.SpinContraction
