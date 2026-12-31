module

public import SigmaModel.Proofs.Prob.Jacobian.Extended
public import SigmaModel.Proofs.Prob.Jacobian.MeasurabilityTools
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# ProbSphereJacobianMeasurable (P2:L1840–1845)
-/

public section

namespace SigmaModel

open MeasureTheory Bg ProbJacobian

theorem ProbSphereJacobianMeasurable.proof : ProbSphereJacobianMeasurable.Stmt := by
  intro I A _ _ n T F hT hF hd
  have hq : Measurable (ambientConfig : Config I n → I → Amb n) := by
    exact measurable_pi_iff.mpr fun i => measurable_subtype_coe.comp (measurable_pi_apply i)
  have hx : Measurable (fun p : A × Config I n => ambientConfig p.2) :=
    hq.comp measurable_snd
  have hy : Measurable (fun p : A × Config I n => ambientConfig (T p.1 p.2)) :=
    hq.comp hT
  let L (p : A × Config I n) := extendedMap (ambientConfig p.2)
    (ambientConfig (T p.1 p.2)) (fderiv ℝ (F p.1) (ambientConfig p.2))
  have hL (v : I → Amb n) : Measurable (fun p => L p v) := by
    let w (p : A × Config I n) := fun i => spinProj (ambientConfig p.2 i) (v i)
    have hw : Measurable w := by
      apply measurable_pi_iff.mpr
      intro i
      have hxi := (measurable_pi_apply i).comp hx
      have hi : Measurable (fun p : A × Config I n =>
          inner ℝ (ambientConfig p.2 i) (v i)) :=
        hxi.inner (𝕜 := ℝ) (measurable_const (a := v i))
      exact measurable_const.sub (hi.smul hxi)
    have hD := measurable_directional_fderiv F Prod.fst
      (fun p : A × Config I n => ambientConfig p.2) w hF measurable_fst hx hw
      (fun p => (hd p.1 p.2).differentiableAt (by simp))
    have hN : Measurable (fun p : A × Config I n =>
        fun i => inner ℝ (ambientConfig p.2 i) (v i) • ambientConfig (T p.1 p.2) i) := by
      apply measurable_pi_iff.mpr
      intro i
      have hi : Measurable (fun p : A × Config I n =>
          inner ℝ (ambientConfig p.2 i) (v i)) :=
        ((measurable_pi_apply i).comp hx).inner (𝕜 := ℝ) (measurable_const (a := v i))
      exact hi.smul ((measurable_pi_apply i).comp hy)
    have hEq : (fun p => L p v) =
        (fun p => fderiv ℝ (F p.1) (ambientConfig p.2) (w p)) +
          (fun p i => inner ℝ (ambientConfig p.2 i) (v i) • ambientConfig (T p.1 p.2) i) := by
      funext p
      simp only [L, extendedMap_apply, w, Pi.add_apply]
    rw [hEq]
    exact hD.add hN
  simpa only [sphereJacobian_eq, L, Function.comp_def] using
    (continuous_abs.measurable.comp (measurable_det_of_apply L hL))

end SigmaModel

