module

public import SigmaModel.Proofs.Prob.Jacobian.Extended
public import SigmaModel.Proofs.Prob.Jacobian.BlockDet
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# ProbSphereJacobianTriangular (P2:L1845)
-/

public section

namespace SigmaModel

open Bg ProbJacobian

private theorem triangular_jacobian {I J : Type*} [Fintype I] [Fintype J] {n : ℕ}
    (T : Config I n → Config I n) (S : Config I n → Config J n → Config J n)
    (F : (I → Amb n) → I → Amb n)
    (G : (I → Amb n) × (J → Amb n) → J → Amb n)
    (q : Config I n) (r : Config J n)
    (hF : DifferentiableAt ℝ F (ambientConfig q))
    (hG : DifferentiableAt ℝ G (ambientConfig q, ambientConfig r)) :
    probSphereJacobian
      (fun v => Sum.elim (T (v ∘ Sum.inl)) (S (v ∘ Sum.inl) (v ∘ Sum.inr)))
      (fun v => Sum.elim (F (v ∘ Sum.inl)) (G (v ∘ Sum.inl,v ∘ Sum.inr)))
      (Sum.elim q r) =
    probSphereJacobian T F q *
      probSphereJacobian (S q) (fun v => G (ambientConfig q,v)) r := by
  let E := I → Amb n
  let H := J → Amb n
  let K := (I ⊕ J) → Amb n
  let W : K ≃L[ℝ] E × H :=
    ContinuousLinearEquiv.sumPiEquivProdPi ℝ I J (fun _ => Amb n)
  have hW (v : K) : W v = (v ∘ Sum.inl, v ∘ Sum.inr) := rfl
  have hWs (p : E × H) : W.symm p = Sum.elim p.1 p.2 := rfl
  let x := ambientConfig q
  let y := ambientConfig r
  let z := ambientConfig (Sum.elim q r)
  have hz : W z = (x,y) := rfl
  let f : K → K := fun v => Sum.elim (F (v ∘ Sum.inl)) (G (v ∘ Sum.inl,v ∘ Sum.inr))
  let D : E × H →L[ℝ] E × H :=
    ((fderiv ℝ F x).comp (ContinuousLinearMap.fst ℝ E H)).prod (fderiv ℝ G (x,y))
  have hD : HasFDerivAt (fun p : E × H => (F p.1, G p)) D (W z) := by
    rw [hz]
    have hF' : HasFDerivAt F (fderiv ℝ F x) x := hF.hasFDerivAt
    exact (hF'.comp (x,y) (ContinuousLinearMap.fst ℝ E H).hasFDerivAt).prodMk
      hG.hasFDerivAt
  have hf : f = W.symm ∘ (fun p : E × H => (F p.1,G p)) ∘ W := by
    funext v
    simp [f, Function.comp_def, hW, hWs]
  have hdf : fderiv ℝ f z =
      (W.symm : E × H →L[ℝ] K).comp (D.comp (W : K →L[ℝ] E × H)) := by
    rw [hf]
    exact (W.symm.hasFDerivAt.comp _ (hD.comp _ W.hasFDerivAt)).fderiv
  have hpart : fderiv ℝ (fun v : H => G (x,v)) y =
      (fderiv ℝ G (x,y)).comp (ContinuousLinearMap.inr ℝ E H) :=
    (hG.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)).fderiv
  let A := extendedMap x (ambientConfig (T q)) (fderiv ℝ F x)
  let B := extendedMap y (ambientConfig (S q r)) (fderiv ℝ (fun v : H => G (x,v)) y)
  let L := extendedMap z (ambientConfig (Sum.elim (T q) (S q r))) (fderiv ℝ f z)
  let M : E × H →ₗ[ℝ] E × H :=
    W.toLinearEquiv.toLinearMap.comp (L.comp W.symm.toLinearEquiv.toLinearMap)
  have hM (p : E × H) : M p = W (L (W.symm p)) := rfl
  have hp (p : E × H) :
      W (fun i => spinProj (z i) (W.symm p i)) =
        (fun i => spinProj (x i) (p.1 i), fun i => spinProj (y i) (p.2 i)) := by
    rw [hW]
    rfl
  have hN (p : E × H) :
      W (fun i => inner ℝ (z i) (W.symm p i) •
          ambientConfig (Sum.elim (T q) (S q r)) i) =
        (fun i => inner ℝ (x i) (p.1 i) • ambientConfig (T q) i,
          fun i => inner ℝ (y i) (p.2 i) • ambientConfig (S q r) i) := by
    rw [hW]
    rfl
  have hM' (p : E × H) : M p =
      D (fun i => spinProj (x i) (p.1 i), fun i => spinProj (y i) (p.2 i)) +
        (fun i => inner ℝ (x i) (p.1 i) • ambientConfig (T q) i,
          fun i => inner ℝ (y i) (p.2 i) • ambientConfig (S q r) i) := by
    rw [hM]
    dsimp only [L]
    rw [extendedMap_apply, map_add, hdf, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_coe, W.apply_symm_apply, hp, hN]
  have hA (p : E × H) : (M p).1 = A p.1 := by
    rw [hM']
    dsimp only [A]
    rw [extendedMap_apply]; rfl
  have hB (v : H) : (M (0,v)).2 = B v := by
    rw [hM']
    dsimp only [B]
    rw [extendedMap_apply, hpart]
    simp [D, spinProj]
    apply congrArg (fderiv ℝ G (x,y))
    rw [ContinuousLinearMap.inr_apply]
    apply Prod.ext
    · funext i
      change (0 : Amb n) - inner ℝ (x i) 0 • x i = 0
      simp
    · rfl
  have hdet : LinearMap.det M = LinearMap.det L := by
    exact LinearMap.det_conj L W.toLinearEquiv
  have htri := det_lower_block M A B hA hB
  rw [hdet] at htri
  rw [sphereJacobian_eq, sphereJacobian_eq, sphereJacobian_eq]
  change |LinearMap.det L| = |LinearMap.det A| * |LinearMap.det B|
  rw [htri, abs_mul]

theorem ProbSphereJacobianTriangular.proof : ProbSphereJacobianTriangular.Stmt := by
  intro I J _ _ n hn T S F G hdF hdG heF heG q r
  exact triangular_jacobian T S F G q r
    ((hdF q).differentiableAt (by simp)) ((hdG q r).differentiableAt (by simp))

end SigmaModel

