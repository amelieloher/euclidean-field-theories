module

public import SigmaModel.Statements.Prob.Sphere

/-!
# Extended ambient linear maps for sphere Jacobians (P2:L1839–1845)
-/

public section

namespace SigmaModel.ProbJacobian

variable {I : Type*} [Fintype I] {n : ℕ}

@[expose] noncomputable def extendedMap (q r : I → Amb n)
    (L : (I → Amb n) →L[ℝ] (I → Amb n)) : (I → Amb n) →ₗ[ℝ] (I → Amb n) where
  toFun v := L (fun i => Bg.spinProj (q i) (v i)) + fun i => inner ℝ (q i) (v i) • r i
  map_add' v w := by
    have hP : (fun i => Bg.spinProj (q i) ((v + w) i)) =
        (fun i => Bg.spinProj (q i) (v i)) + (fun i => Bg.spinProj (q i) (w i)) := by
      ext i j
      simp [Bg.spinProj, inner_add_right, add_smul]
      ring
    rw [hP, map_add]
    ext i j
    simp [inner_add_right, add_smul]
    ring
  map_smul' c v := by
    have hP : (fun i => Bg.spinProj (q i) ((c • v) i)) =
        c • (fun i => Bg.spinProj (q i) (v i)) := by
      ext i j
      simp [Bg.spinProj, inner_smul_right, smul_sub, smul_smul, mul_comm]
    rw [hP, map_smul]
    ext i j
    simp [inner_smul_right, smul_smul, mul_comm, smul_add]

omit [Fintype I] in
theorem extendedMap_apply (q r : I → Amb n)
    (L : (I → Amb n) →L[ℝ] (I → Amb n)) (v : I → Amb n) :
    extendedMap q r L v =
      L (fun i => Bg.spinProj (q i) (v i)) + fun i => inner ℝ (q i) (v i) • r i := rfl

theorem extendedJacobian_eq (q r : I → Amb n)
    (L : (I → Amb n) →L[ℝ] (I → Amb n)) :
    probExtendedJacobian q r L = |LinearMap.det (extendedMap q r L)| := by
  unfold probExtendedJacobian
  apply congrArg abs
  apply congrArg LinearMap.det
  apply LinearMap.ext
  intro v
  rw [extendedMap_apply]
  rfl

theorem sphereJacobian_eq (T : Config I n → Config I n) (F : (I → Amb n) → I → Amb n)
    (q : Config I n) :
    probSphereJacobian T F q =
      |LinearMap.det
        (extendedMap (Bg.ambientConfig q) (Bg.ambientConfig (T q))
          (fderiv ℝ F (Bg.ambientConfig q)))| := by
  exact extendedJacobian_eq _ _ _

open Bg

theorem inner_proj (e : Sph n) (v : Amb n) :
    inner ℝ (e : Amb n) (spinProj e v) = 0 := by
  simp [spinProj, inner_sub_right, inner_smul_right]

theorem proj_add_normal (e : Sph n) (v : Amb n) (h : inner ℝ (e : Amb n) v = 0)
    (c : ℝ) : spinProj e (v + c • (e : Amb n)) = v := by
  simp [spinProj, inner_add_right, inner_smul_right, h]

theorem inner_add_normal (e : Sph n) (v : Amb n) (h : inner ℝ (e : Amb n) v = 0)
    (c : ℝ) : inner ℝ (e : Amb n) (v + c • (e : Amb n)) = c := by
  simp [inner_add_right, inner_smul_right, h]

omit [Fintype I] in
theorem extendedMap_comp (q r s : Config I n)
    (L M : (I → Amb n) →L[ℝ] (I → Amb n))
    (hM : ∀ v : I → Amb n, (∀ i, inner ℝ (q i : Amb n) (v i) = 0) →
      ∀ i, inner ℝ (r i : Amb n) (M v i) = 0) :
    extendedMap (ambientConfig q) (ambientConfig s) (L.comp M) =
      (extendedMap (ambientConfig r) (ambientConfig s) L).comp
        (extendedMap (ambientConfig q) (ambientConfig r) M) := by
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, extendedMap_apply, ContinuousLinearMap.comp_apply]
  let w : I → Amb n := fun i => spinProj (q i) (v i)
  have hw : ∀ i, inner ℝ (r i : Amb n) (M w i) = 0 :=
    hM w fun i => inner_proj (q i) (v i)
  have hP : (fun i => spinProj (r i : Amb n)
      (M w i + inner ℝ (q i : Amb n) (v i) • (r i : Amb n))) = M w := by
    funext i
    exact proj_add_normal (r i) _ (hw i) _
  have hN : (fun i => inner ℝ (r i : Amb n)
      (M w i + inner ℝ (q i : Amb n) (v i) • (r i : Amb n)) • (s i : Amb n)) =
        fun i => inner ℝ (q i : Amb n) (v i) • (s i : Amb n) := by
    funext i
    rw [inner_add_normal (r i) _ (hw i)]
  change L (M w) + (fun i => inner ℝ (q i : Amb n) (v i) • (s i : Amb n)) =
    L (fun i => spinProj (r i : Amb n)
      (M w i + inner ℝ (q i : Amb n) (v i) • (r i : Amb n))) +
      (fun i => inner ℝ (r i : Amb n)
        (M w i + inner ℝ (q i : Amb n) (v i) • (r i : Amb n)) • (s i : Amb n))
  rw [hP, hN]

end SigmaModel.ProbJacobian

