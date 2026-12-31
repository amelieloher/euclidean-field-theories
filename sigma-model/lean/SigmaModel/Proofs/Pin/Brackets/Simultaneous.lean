module

public import SigmaModel.Proofs.Pin.Brackets.Derivatives
public import SigmaModel.Proofs.Lift.UncutEquivariance.Plane

/-! Simultaneous rotation curves and locally differentiable traces, for
PinBracketConstants at L4350–L4355. -/

public section

open scoped Matrix Topology
open Classical

namespace SigmaModel.PinBrackets

open Bg Filter LocFreeMoment

noncomputable section

variable {n : ℕ}

@[expose] def constantGenerator (a : Bg.RotPlane n → ℝ) : Amb n →L[ℝ] Amb n :=
  ∑ τ, a τ • planeGenerator τ

theorem liftGenerator_constant {G : Type*} (a : Bg.RotPlane n → ℝ) (x : G) :
    liftGenerator (fun y : LiftLabel G n => a y.2) x = constantGenerator a := rfl

theorem constantGenerator_skew (a : Bg.RotPlane n → ℝ) : SpinSkew (constantGenerator a) :=
  LiftUncut.generator_skew (fun y : LiftLabel Unit n => a y.2) ()

@[expose] def constantRotationFlow (a : Bg.RotPlane n → ℝ) (t : ℝ) : Amb n ≃ₗᵢ[ℝ] Amb n :=
  rotationExpIso (constantGenerator a) (constantGenerator_skew a) t

theorem constantRotationFlow_zero_apply (a : Bg.RotPlane n → ℝ) (u : Amb n) :
    constantRotationFlow a 0 u = u := by
  simp [constantRotationFlow, rotationExpIso_apply, rotationExp_zero]

theorem constantRotationFlow_config_zero {G : Type*} (a : Bg.RotPlane n → ℝ) (p : Config G n) :
    rotConfig (constantRotationFlow a 0) p = p := by
  funext x
  apply Subtype.ext
  exact constantRotationFlow_zero_apply a (p x)

theorem constantRotationFlow_config_deriv {G : Type*} [Fintype G]
    (a : Bg.RotPlane n → ℝ) (p : Config G n) :
    HasDerivAt (fun t => ambientConfig (rotConfig (constantRotationFlow a t) p))
      (fun x => constantGenerator a (p x)) 0 := by
  apply hasDerivAt_pi.mpr
  intro x
  simpa only [ambientConfig, rotConfig, rotSpin, constantRotationFlow, rotationExpIso_apply,
    rotationExp_zero, one_apply_eq_self] using
    hasDerivAt_rotationExp_apply (constantGenerator a) 0 (p x)

theorem constantRotationFlow_config_tendsto {G : Type*} [Fintype G]
    (a : Bg.RotPlane n → ℝ) (p : Config G n) :
    Tendsto (fun t => rotConfig (constantRotationFlow a t) p) (𝓝 0) (𝓝 p) := by
  have h : ContinuousAt (fun t => rotConfig (constantRotationFlow a t) p) 0 := by
    apply continuousAt_pi.mpr
    intro x
    exact tendsto_subtype_rng.mpr
      ((continuous_apply x).continuousAt.comp (constantRotationFlow_config_deriv a p).continuousAt)
  simpa only [ContinuousAt, constantRotationFlow_config_zero] using h

theorem sum_constantSiteVelocity {G : Type*} [Fintype G]
    (a : Bg.RotPlane n → ℝ) (p : Config G n) :
    (∑ b : LiftLabel G n, a b.2 • siteGenerator b.1 (planeGenerator b.2)
      (ambientConfig p)) = fun x => constantGenerator a (p x) := by
  funext x
  rw [Fintype.sum_prod_type, Finset.sum_apply]
  rw [Finset.sum_eq_single x]
  · simp [Finset.sum_apply, siteGenerator, constantGenerator, ambientConfig]
  · intro y _ hy
    simp [Finset.sum_apply, siteGenerator, Ne.symm hy]
  · simp

theorem constantRotationFlow_trace_deriv {G : Type*} [Fintype G]
    (a : Bg.RotPlane n → ℝ) (p : Config G n) (f : Config G n → ℝ)
    (F : (G → Amb n) → ℝ) (hF : DifferentiableAt ℝ F (ambientConfig p))
    (he : ∀ᶠ v in 𝓝 p, F (ambientConfig v) = f v) :
    HasDerivAt (fun t => f (rotConfig (constantRotationFlow a t) p))
      (∑ b : LiftLabel G n, a b.2 * liftBasisDeriv b f p) 0 := by
  have hbase (b : LiftLabel G n) :
      liftBasisDeriv b f p =
        fderiv ℝ F (ambientConfig p) (siteGenerator b.1 (planeGenerator b.2)
          (ambientConfig p)) := by
    have hd := basisCurve_deriv b p
    have hF' : DifferentiableAt ℝ F (ambientConfig (basisCurve b p 0)) := by
      simpa only [basisCurve_zero] using hF
    have h := hF'.hasFDerivAt.comp_hasDerivAt 0 hd
    rw [basisCurve_zero] at h
    have hev : (fun t => f (basisCurve b p t)) =ᶠ[𝓝 0]
        (F ∘ fun t => ambientConfig (basisCurve b p t)) := by
      have hc := basisCurve_continuousAt b p
      rw [ContinuousAt, basisCurve_zero] at hc
      exact (hc.eventually he).mono fun t ht => ht.symm
    exact basisDeriv_of_curve b p f (h.congr_of_eventuallyEq hev)
  have hF' : DifferentiableAt ℝ F (ambientConfig (rotConfig (constantRotationFlow a 0) p)) := by
    simpa only [constantRotationFlow_config_zero] using hF
  have h := hF'.hasFDerivAt.comp_hasDerivAt 0 (constantRotationFlow_config_deriv a p)
  rw [constantRotationFlow_config_zero] at h
  have hev : (fun t => f (rotConfig (constantRotationFlow a t) p)) =ᶠ[𝓝 0]
      (F ∘ fun t => ambientConfig (rotConfig (constantRotationFlow a t) p)) :=
    ((constantRotationFlow_config_tendsto a p).eventually he).mono fun t ht => ht.symm
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [← sum_constantSiteVelocity a p, map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul, hbase]

end
end SigmaModel.PinBrackets
