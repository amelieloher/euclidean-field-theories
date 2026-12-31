module

public import SigmaModel.Statements.Bg.Sphere.Bridges
public import SigmaModel.Proofs.Bg.Sphere.Calculus.SphereCalculus

/-!
# GradientRotation

The projected gradients of L213–L215 are evaluated along the rotation fields
used at L5385–L5405.

-/

public section

namespace SigmaModel.Bg
namespace GradientRotation

/-- GradBridge, finite sites, real: the tangential gradient of Defs/Forms read by rotations. -/
private theorem gradRot {ι : Type*} [Fintype ι] [inst : DecidableEq ι] {n : ℕ}
    (g : SmoothFun ι n) (q : Config ι n) (x : ι) (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) :
    inner ℝ (g.grad q x) (A (q x : Amb n)) = rotDeriv x A g.toFun (ambientConfig q) := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  have h0 : inner ℝ (q x : Amb n) (A (q x : Amb n)) = 0 := by
    have := hA (q x : Amb n) (q x : Amb n)
    have h9 := real_inner_comm (q x : Amb n) (A (q x : Amb n))
    linarith
  have h1 (v : Amb n) :
      inner ℝ (WithLp.toLp 2 fun i => fderiv ℝ g.toFun (ambient q) (Pi.single x (basisVec i))) v =
        fderiv ℝ g.toFun (ambient q) (Pi.single x v) := by
    have hv : v = ∑ i, v i • basisVec i := by
      ext j; simp [basisVec, Pi.single_apply]
    have hs : (Pi.single x v : ι → Amb n) = ∑ i, v i • Pi.single x (basisVec i) := by
      conv_lhs => rw [hv]
      funext y
      by_cases hy : y = x
      · subst hy; simp
      · simp [hy]
    rw [hs, map_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [SmoothFun.grad]
  simp only [tang, inner_sub_left, inner_smul_left]
  rw [h0, mul_zero, sub_zero]
  have h2 := h1 (A (q x : Amb n))
  simp only [rotDeriv, siteGenerator]
  rw [h2]
  rfl

/-- The energy identity in the two notations, from `SphereCalculus.Stmt`. -/
private theorem gradEnergy (hS : SphereCalculus.Stmt.{0})
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (g : SmoothFun ι n) (q : Config ι n) (x : ι) :
    ‖g.grad q x‖ ^ 2 =
      ∑ a : RotPlane n, rotDeriv x (planeGenerator a) g.toFun (ambientConfig q) ^ 2 := by
  have h3 := (hS n (q x)).1 (g.grad q x)
  have h0 : inner ℝ (q x : Amb n) (g.grad q x) = 0 := by
    simp [SmoothFun.grad, tang, inner_sub_right, inner_smul_right]
  rw [spinProj, h0, zero_smul, sub_zero] at h3
  have h4 : ‖g.grad q x‖ ^ 2 = inner ℝ (g.grad q x) (g.grad q x) :=
    (real_inner_self_eq_norm_sq _).symm
  rw [h4]
  nth_rewrite 2 [← h3]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hA : SpinSkew (planeGenerator a) := by
    intro u v
    simp [planeGenerator, spinGenerator, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, real_inner_comm]
    ring
  rw [inner_smul_right, ← gradRot g q x _ hA, real_inner_comm, sq]

private theorem coordSum {n : ℕ} (v : Amb n) :
    v = ∑ i, v i • (EuclideanSpace.single i 1 : Amb n) := by
  ext j; simp [Pi.single_apply]

/-- complex local functions, on any set of sites -/
private theorem gradLocal (hS : SphereCalculus.Stmt.{0}) {ι : Type*} [inst : DecidableEq ι]
    (n : ℕ) (F : LocalFun ι n) (q : Config ι n) (x : F.sites) :
    (∀ A : Amb n →L[ℝ] Amb n, SpinSkew A →
      ∑ i, ((A (q x : Amb n) i : ℝ) : ℂ) * F.grad q x i =
        rotDeriv x A F.toFun (fun y => (q y : Amb n))) ∧
    ‖F.grad q x‖ ^ 2 =
      ∑ a : RotPlane n, ‖rotDeriv x (planeGenerator a) F.toFun (fun y => (q y : Amb n))‖ ^ 2 := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  let D : Amb n →L[ℝ] ℂ := (fderiv ℝ F.toFun (fun y => (q y : Amb n))).comp
    (ContinuousLinearMap.single ℝ (fun _ : F.sites => Amb n) x)
  have hr (A : Amb n →L[ℝ] Amb n) :
      rotDeriv x A F.toFun (fun y => (q y : Amb n)) = D (A (q x : Amb n)) := rfl
  have ha : ∀ i, F.ambGrad q x i = D (EuclideanSpace.single i 1) := by
    intro i
    simp only [LocalFun.ambGrad, x.2, dite_true]
    rfl
  have hDs : ∀ v : Amb n, D v = ∑ i, ((v i : ℝ) : ℂ) * F.ambGrad q x i := by
    intro v
    conv_lhs => rw [coordSum v]
    simp [map_sum, ha]
  have hg : ∀ i, F.grad q x i = D (spinProj (q x) (EuclideanSpace.single i 1)) := by
    intro i
    have : F.grad q x i =
        F.ambGrad q x i - ((q x : Amb n) i : ℂ) *
          ∑ j, ((q x : Amb n) j : ℂ) * F.ambGrad q x j := rfl
    rw [this, ← hDs, ha, spinProj, map_sub, map_smul]
    simp [EuclideanSpace.inner_single_right]
  constructor
  · intro A hA
    have h0 : inner ℝ (q x : Amb n) (A (q x : Amb n)) = 0 := by
      have := hA (q x : Amb n) (q x : Amb n)
      have h9 := real_inner_comm (q x : Amb n) (A (q x : Amb n))
      linarith
    rw [hr]
    have h1 : spinProj (q x) (A (q x : Amb n)) = A (q x : Amb n) := by
      rw [spinProj, h0, zero_smul, sub_zero]
    have h2 : D (A (q x : Amb n)) =
        ∑ i, ((A (q x : Amb n) i : ℝ) : ℂ) * D (spinProj (q x) (EuclideanSpace.single i 1)) := by
      let L : Amb n →ₗ[ℝ] ℂ := D.toLinearMap ∘ₗ
        (LinearMap.id - (LinearMap.toSpanSingleton ℝ (Amb n) (q x : Amb n)) ∘ₗ
          (innerSL ℝ (q x : Amb n)).toLinearMap)
      have hL : ∀ v, L v = D (spinProj (q x) v) := fun v => by simp [L, spinProj]
      rw [← h1, ← hL]
      conv_lhs => rw [coordSum (A (q x : Amb n))]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hL, Complex.real_smul, h1]
    rw [h2]
    exact Finset.sum_congr rfl fun i _ => by rw [hg]
  · rw [EuclideanSpace.norm_sq_eq]
    simp_rw [hr, hg]
    exact ((hS n (q x)).2 D).symm

end GradientRotation

theorem GradientRotation.proof : GradientRotation.Stmt := by
  constructor
  · intro ι _ _ n g q x
    exact ⟨gradRot g q x, gradEnergy SphereCalculus.proof g q x⟩
  · intro ι _ n F q x
    exact gradLocal SphereCalculus.proof n F q x

end SigmaModel.Bg
