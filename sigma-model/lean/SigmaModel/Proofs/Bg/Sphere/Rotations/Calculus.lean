module

public import SigmaModel.Statements.Bg.Sphere.Rotations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# RotationCalculus and RotationCovariance

The bracket sign at L4337 and covariance at L3010 and L4355.

-/

public section

namespace SigmaModel.Bg

theorem RotationCovariance.proof : RotationCovariance.Stmt := by
  intro ι E _ _ _ _ n g x A F hF q
  let G : (ι → Amb n) →L[ℝ] (ι → Amb n) :=
    ContinuousLinearMap.pi fun y =>
      (g y).toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.proj y)
  have h := ((hF.differentiable (by norm_num) (G q)).hasFDerivAt.comp q G.hasFDerivAt).fderiv
  unfold rotDeriv
  change fderiv ℝ (F ∘ G) q _ = _
  rw [h]
  change fderiv ℝ F (G q) (G (siteGenerator x A q)) = fderiv ℝ F (G q) _
  congr 1
  ext y i
  by_cases hy : y = x
  · subst y
    simp [siteGenerator, G]
  · simp [siteGenerator, G, hy]

private theorem siteGeneratorComp {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (x y : ι) (A B : Amb n →L[ℝ] Amb n) :
    (siteGenerator y B).comp (siteGenerator x A) =
      if x = y then siteGenerator x (B * A) else 0 := by
  by_cases h : x = y
  · subst y
    ext q z i
    simp [siteGenerator]
  · ext q z i
    simp [siteGenerator, h, Pi.single_apply, Ne.symm h]

theorem RotationCalculus.proof : RotationCalculus.Stmt := by
  intro ι E _ _ _ _ n x y A B F hF q
  have hd (z : ι) (C : Amb n →L[ℝ] Amb n) v :
      fderiv ℝ (rotDeriv z C F) q v =
        fderiv ℝ (fderiv ℝ F) q v (siteGenerator z C q) +
          fderiv ℝ F q (siteGenerator z C v) := by
    have h := (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) q
    unfold rotDeriv
    rw [(h.hasFDerivAt.clm_apply (siteGenerator z C).hasFDerivAt).fderiv]
    simp [add_comm]
  have hs := (hF.contDiffAt (x := q)).isSymmSndFDerivAt (by simp)
    (siteGenerator x A q) (siteGenerator y B q)
  change fderiv ℝ (rotDeriv y B F) q _ - fderiv ℝ (rotDeriv x A F) q _ = _
  rw [hd, hd, hs]
  have h₁ := DFunLike.congr_fun (siteGeneratorComp x y A B) q
  have h₂ := DFunLike.congr_fun (siteGeneratorComp y x B A) q
  simp only [ContinuousLinearMap.comp_apply] at h₁ h₂
  rw [h₁, h₂]
  by_cases h : x = y
  · subst y
    have ht : siteGenerator x (B * A - A * B) q =
        siteGenerator x (B * A) q - siteGenerator x (A * B) q := by
      ext z i
      simp [siteGenerator, Pi.single_apply]
    simp only [ite_true, rotDeriv, ht, map_sub]
    abel
  · simp [h, Ne.symm h]

end SigmaModel.Bg
