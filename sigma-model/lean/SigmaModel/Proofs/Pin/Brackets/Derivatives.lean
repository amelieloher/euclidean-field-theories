module

public import SigmaModel.Defs.Pin.History
public import SigmaModel.Proofs.Tools.History.RotationDerivative

/-! Rotation derivatives of locally smooth traces, for L4350–L4361. -/

public section

namespace SigmaModel.PinBrackets

open Bg LocFreeMoment
open Classical

noncomputable section

/-- Rotation curve of a single labelled coordinate plane. -/
@[expose] def basisCurve {G : Type*} {n : ℕ} (a : LiftLabel G n)
    (q : Config G n) (t : ℝ) : Config G n :=
  rotateSite a.1 (planeGenerator a.2) (spinGenerator_skew _ _) t q

@[simp] theorem basisCurve_zero {G : Type*} {n : ℕ} (a : LiftLabel G n)
    (q : Config G n) : basisCurve a q 0 = q := rotateSite_zero _ _ _ _

theorem basisCurve_apply {G : Type*} {n : ℕ} (a : LiftLabel G n)
    (q : Config G n) (t : ℝ) :
    (basisCurve a q t a.1 : Amb n) =
      NormedSpace.exp (t • planeGenerator a.2) (q a.1) :=
  rotateSite_apply _ _ _ _ _

theorem basisCurve_of_ne {G : Type*} {n : ℕ} (a : LiftLabel G n)
    (q : Config G n) (t : ℝ) {x : G} (hx : x ≠ a.1) :
    basisCurve a q t x = q x :=
  rotateSite_of_ne _ _ _ _ hx

/-- Recover the rotation derivative from the derivative of its rotation curve. -/
theorem basisDeriv_of_curve {G : Type*} {n : ℕ} (a : LiftLabel G n)
    (q : Config G n) (f : Config G n → ℝ) {d : ℝ}
    (h : HasDerivAt (fun t => f (basisCurve a q t)) d 0) :
    liftBasisDeriv a f q = d :=
  locWordDeriv_eq_of_hasDeriv _ _ _ _ _ _ h

/-- The rotation curve has the usual infinitesimal site velocity. -/
theorem basisCurve_deriv {G : Type*} [Fintype G] {n : ℕ} (a : LiftLabel G n)
    (q : Config G n) :
    HasDerivAt (fun t => ambientConfig (basisCurve a q t))
      (siteGenerator a.1 (planeGenerator a.2) (ambientConfig q)) 0 := by
  have h := hasDerivAt_ambientRotate a.1 (planeGenerator a.2)
    (spinGenerator_skew _ _) q
  have he : siteGenerator a.1 (planeGenerator a.2) (ambientConfig q) =
      Function.update (fun _ => 0) a.1 (planeGenerator a.2 (q a.1)) := by
    funext x
    by_cases hx : x = a.1 <;> simp [siteGenerator, ambientConfig, hx]
  rw [he]
  exact h

theorem basisCurve_continuousAt {G : Type*} [Fintype G] {n : ℕ}
    (a : LiftLabel G n) (q : Config G n) : ContinuousAt (basisCurve a q) 0 := by
  apply continuousAt_pi.mpr
  intro x
  exact tendsto_subtype_rng.mpr
    ((continuous_apply x).continuousAt.comp (basisCurve_deriv a q).continuousAt)

/-- Only the trace in a neighbourhood of the evaluation point is needed. -/
theorem basisCurve_hasDerivAt {G : Type*} [Fintype G] {n : ℕ}
    (a : LiftLabel G n) (q : Config G n) {f : Config G n → ℝ}
    {F : (G → Amb n) → ℝ} (hF : DifferentiableAt ℝ F (ambientConfig q))
    (he : ∀ᶠ v in nhds q, F (ambientConfig v) = f v) :
    HasDerivAt (fun t => f (basisCurve a q t))
      (liftBasisDeriv a f q) 0 := by
  have hd := basisCurve_deriv a q
  have hc := basisCurve_continuousAt a q
  rw [ContinuousAt, basisCurve_zero] at hc
  have hev : (fun t => F (ambientConfig (basisCurve a q t))) =ᶠ[nhds 0]
      (fun t => f (basisCurve a q t)) := hc.eventually he
  have hF' : DifferentiableAt ℝ F (ambientConfig (basisCurve a q 0)) := by
    rwa [basisCurve_zero]
  have h := hF'.hasFDerivAt.comp_hasDerivAt 0 hd
  have h' := h.congr_of_eventuallyEq hev.symm
  rw [basisDeriv_of_curve a q f h']
  exact h'

theorem smooth_basisCurve {G : Type*} [Fintype G] {n : ℕ}
    (a : LiftLabel G n) (q : Config G n) {f : Config G n → ℝ}
    (hf : PinSmooth f) :
    HasDerivAt (fun t => f (basisCurve a q t)) (liftBasisDeriv a f q) 0 := by
  obtain ⟨F, hF, he⟩ := hf
  exact basisCurve_hasDerivAt a q (hF.differentiable (by simp) _)
    (Filter.Eventually.of_forall he)

end
end SigmaModel.PinBrackets
