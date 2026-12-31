module

public import SigmaModel.Defs.Pin.History
public import SigmaModel.Proofs.Tools.History.RotationDerivative

/-! Rotation product rules for the history wedge identity (L4334–L4368). -/

@[expose] public section

namespace SigmaModel.PinHistoryWedge

open Bg LocFreeMoment
open scoped BigOperators

noncomputable section

variable {G : Type*} {n : ℕ}

def basisFlow (a : LiftLabel G n) (q : Config G n) (t : ℝ) : Config G n :=
  rotateSite a.1 (planeGenerator a.2) (spinGenerator_skew _ _) t q

theorem basisFlow_apply (a : LiftLabel G n) (q : Config G n) (t : ℝ) :
    (basisFlow a q t a.1 : Amb n) =
      NormedSpace.exp (t • planeGenerator a.2) (q a.1 : Amb n) :=
  rotateSite_apply _ _ _ _ _

theorem basisFlow_ne (a : LiftLabel G n) (q : Config G n) (t : ℝ)
    (x : G) (h : x ≠ a.1) : basisFlow a q t x = q x :=
  rotateSite_of_ne _ _ _ _ h

theorem basisFlow_zero (a : LiftLabel G n) (q : Config G n) :
    basisFlow a q 0 = q := rotateSite_zero _ _ _ _

theorem basisDeriv_of_hasDeriv (a : LiftLabel G n) (q : Config G n)
    (f : Config G n → ℝ) (d : ℝ)
    (h : HasDerivAt (fun t => f (basisFlow a q t)) d 0) :
    liftBasisDeriv a f q = d :=
  locWordDeriv_eq_of_hasDeriv _ _ _ _ _ _ h

variable [Fintype G]

theorem smooth_hasDeriv (a : LiftLabel G n) (q : Config G n)
    {f : Config G n → ℝ} (hf : PinSmooth f) :
    HasDerivAt (fun t => f (basisFlow a q t)) (liftBasisDeriv a f q) 0 := by
  obtain ⟨F, hF, he⟩ := hf
  have h := (hF.differentiable (by simp)
    (ambientConfig (basisFlow a q 0))).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_ambientRotate a.1 (planeGenerator a.2) (spinGenerator_skew _ _) q)
  change HasDerivAt (fun t => F (ambientConfig (basisFlow a q t))) _ 0 at h
  simp_rw [he] at h
  rw [basisDeriv_of_hasDeriv a q f _ h]
  exact h

theorem smooth_mul {f g : Config G n → ℝ} (hf : PinSmooth f) (hg : PinSmooth g) :
    PinSmooth (fun q => f q * g q) := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G', hG, eG⟩ := hg
  exact ⟨fun x => F x * G' x, hF.mul hG, fun q => by simp only [eF, eG]⟩

theorem smooth_sum {I : Type*} [Fintype I] {f : I → Config G n → ℝ}
    (h : ∀ i, PinSmooth (f i)) : PinSmooth (fun q => ∑ i, f i q) := by
  classical
  choose F hF eF using h
  exact ⟨fun x => ∑ i, F i x, ContDiff.sum (fun i _ => hF i),
    fun q => by simp_rw [eF]⟩

theorem smooth_const (c : ℝ) : PinSmooth (fun _ : Config G n => c) :=
  ⟨fun _ => c, contDiff_const, fun _ => rfl⟩

theorem basisDeriv_mul (a : LiftLabel G n) (q : Config G n)
    {f g : Config G n → ℝ} (hf : PinSmooth f) (hg : PinSmooth g) :
    liftBasisDeriv a (fun r => f r * g r) q =
      liftBasisDeriv a f q * g q + f q * liftBasisDeriv a g q := by
  apply basisDeriv_of_hasDeriv
  simpa only [basisFlow_zero] using (smooth_hasDeriv a q hf).fun_mul
    (smooth_hasDeriv a q hg)

theorem basisDeriv_sum {I : Type*} [Fintype I] (a : LiftLabel G n) (q : Config G n)
    {f : I → Config G n → ℝ} (hf : ∀ i, PinSmooth (f i)) :
    liftBasisDeriv a (fun r => ∑ i, f i r) q = ∑ i, liftBasisDeriv a (f i) q := by
  apply basisDeriv_of_hasDeriv
  exact HasDerivAt.fun_sum (fun i _ => smooth_hasDeriv a q (hf i))

omit [Fintype G] in
theorem basisDeriv_const (a : LiftLabel G n) (q : Config G n) (c : ℝ) :
    liftBasisDeriv a (fun _ => c) q = 0 :=
  basisDeriv_of_hasDeriv a q _ _ (hasDerivAt_const _ _)

end

end SigmaModel.PinHistoryWedge
