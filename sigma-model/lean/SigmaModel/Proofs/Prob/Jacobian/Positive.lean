module

public import SigmaModel.Proofs.Prob.Jacobian.Chain

/-!
# ProbSphereJacobianPositive (P2:L1840–1845)
-/

public section

namespace SigmaModel.ProbJacobian

open Bg

variable {I : Type*} [Fintype I] {n : ℕ}

theorem extendedMap_of_identity (F : (I → Amb n) → I → Amb n) (q : Config I n)
    (hd : DifferentiableAt ℝ F (ambientConfig q))
    (he : ∀ p : Config I n, F (ambientConfig p) = ambientConfig p) :
    extendedMap (ambientConfig q) (ambientConfig q) (fderiv ℝ F (ambientConfig q)) =
      LinearMap.id := by
  apply LinearMap.ext
  intro v
  let w : I → Amb n := fun i => spinProj (q i) (v i)
  obtain ⟨c, hc0, hc⟩ := exists_tangent_curve q w fun i => inner_proj (q i) (v i)
  have hp : (ambientConfig ∘ c) 0 = ambientConfig q := by simp [hc0]
  have h := hd.hasFDerivAt
  rw [← hp] at h
  have h' := h.comp_hasDerivAt 0 hc
  rw [hp] at h'
  have hh : F ∘ (ambientConfig ∘ c) = ambientConfig ∘ c := funext fun t => he (c t)
  rw [hh] at h'
  have hw := h'.unique hc
  rw [extendedMap_apply]
  change fderiv ℝ F (ambientConfig q) w + _ = v
  rw [hw]
  funext i
  simp [w, spinProj, ambientConfig]

theorem sphereJacobian_of_identity (T : Config I n → Config I n)
    (F : (I → Amb n) → I → Amb n) (q : Config I n)
    (hd : DifferentiableAt ℝ F (ambientConfig q))
    (hT : ∀ p, T p = p) (he : ∀ p, F (ambientConfig p) = ambientConfig p) :
    probSphereJacobian T F q = 1 := by
  rw [sphereJacobian_eq, hT q, extendedMap_of_identity F q hd he, LinearMap.det_id, abs_one]

end SigmaModel.ProbJacobian

namespace SigmaModel

open Bg ProbJacobian

theorem ProbSphereJacobianPositive.proof : ProbSphereJacobianPositive.Stmt := by
  intro I _ n hn T S F G hd he hl hr q
  have hpos (T S : Config I n → Config I n) (F G : (I → Amb n) → I → Amb n)
      (hd : ∀ p, ContDiffAt ℝ 1 F (ambientConfig p) ∧ ContDiffAt ℝ 1 G (ambientConfig p))
      (he : ∀ p, F (ambientConfig p) = ambientConfig (T p) ∧
        G (ambientConfig p) = ambientConfig (S p))
      (hl : Function.LeftInverse S T) (q : Config I n) :
      0 < probSphereJacobian T F q := by
    have hc : ∀ p, (G ∘ F) (ambientConfig p) = ambientConfig p := by
      intro p
      simp [Function.comp_apply, (he p).1, (he (T p)).2, hl p]
    have hG : DifferentiableAt ℝ G (F (ambientConfig q)) := by
      rw [(he q).1]
      exact (hd (T q)).2.differentiableAt (by simp)
    have hdGF := hG.comp _ ((hd q).1.differentiableAt (by simp))
    have h1 := sphereJacobian_of_identity (S ∘ T) (G ∘ F) q hdGF hl hc
    have h2 := ProbSphereJacobianChain.proof I n hn S T G F
      (fun p => (hd p).symm) (fun p => (he p).symm) q
    rw [h1] at h2
    have hn : 0 ≤ probSphereJacobian T F q := by rw [sphereJacobian_eq]; exact abs_nonneg _
    by_contra! h
    rw [le_antisymm h hn, mul_zero] at h2
    norm_num at h2
  exact ⟨hpos T S F G hd he hl q,
    hpos S T G F (fun p => (hd p).symm) (fun p => (he p).symm) hr q⟩

end SigmaModel
