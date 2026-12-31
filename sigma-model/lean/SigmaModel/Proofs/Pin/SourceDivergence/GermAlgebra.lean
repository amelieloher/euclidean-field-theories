module

public import SigmaModel.Proofs.Pin.SourceDivergence.Germs
public import SigmaModel.Defs.Pin.History

/-! PinSourceDivergence, L4436–L4453. The divergence and bracket only use
the joint germ of their coefficient functions. -/

public section

namespace SigmaModel.PinSourceDivergenceProof

open Filter Bg
open scoped Topology Matrix

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

theorem jointDiv_germ {D D' : Config X n → Config Y n → ℝ}
    {U U' : LiftKernel X Y n} {p : Config X n × Config Y n}
    (hd : Function.uncurry D =ᶠ[𝓝 p] Function.uncurry D')
    (hu : Function.uncurry U =ᶠ[𝓝 p] Function.uncurry U')
    (A : LiftLabel Y n → ℝ) :
    Function.uncurry (liftJointDiv D U A) =ᶠ[𝓝 p]
      Function.uncurry (liftJointDiv D' U' A) := by
  have hcoeff (a : LiftLabel X n) :
      Function.uncurry (fun q V => (U q V *ᵥ A) a) =ᶠ[𝓝 p]
      Function.uncurry (fun q V => (U' q V *ᵥ A) a) := hu.mono fun v hv => by
      dsimp [Function.uncurry] at hv ⊢
      rw [hv]
  filter_upwards [hu, Filter.eventually_all.mpr (fun a => leftDerivative_eventuallyEq a hd),
    Filter.eventually_all.mpr (fun a => rightDerivative_eventuallyEq a hd),
    Filter.eventually_all.mpr (fun a => leftDerivative_eventuallyEq a (hcoeff a))]
    with v huv hdl hdr hdu
  unfold Function.uncurry liftJointDiv liftDiv
  dsimp only
  rw [show U v.1 v.2 = U' v.1 v.2 from huv]
  simp only [hdl, hdr, hdu]

theorem along_germ {D D' : Config X n → Config Y n → ℝ}
    {U U' : LiftKernel X Y n} {p : Config X n × Config Y n}
    (hd : Function.uncurry D =ᶠ[𝓝 p] Function.uncurry D')
    (hu : Function.uncurry U =ᶠ[𝓝 p] Function.uncurry U')
    (A : LiftLabel Y n → ℝ) :
    Function.uncurry (liftAlong U A D) =ᶠ[𝓝 p]
      Function.uncurry (liftAlong U' A D') := by
  filter_upwards [hu, Filter.eventually_all.mpr (fun a => leftDerivative_eventuallyEq a hd),
    Filter.eventually_all.mpr (fun a => rightDerivative_eventuallyEq a hd)] with v huv hdl hdr
  unfold Function.uncurry liftAlong
  rw [show U v.1 v.2 = U' v.1 v.2 from huv]
  simp only [hdl, hdr]

theorem bracket_germ {U U' : LiftKernel X Y n} {p : Config X n × Config Y n}
    (hu : Function.uncurry U =ᶠ[𝓝 p] Function.uncurry U')
    (A B : LiftLabel Y n → ℝ) :
    Function.uncurry (pinBracket U A B) =ᶠ[𝓝 p]
      Function.uncurry (pinBracket U' A B) := by
  have h (C : LiftLabel Y n → ℝ) (a : LiftLabel X n) :
      Function.uncurry (fun q V => (U q V *ᵥ C) a) =ᶠ[𝓝 p]
      Function.uncurry (fun q V => (U' q V *ᵥ C) a) := hu.mono fun v hv => by
      dsimp [Function.uncurry] at hv ⊢
      rw [hv]
  filter_upwards [hu, Filter.eventually_all.mpr (fun a => along_germ (h B a) hu A),
    Filter.eventually_all.mpr (fun a => along_germ (h A a) hu B)] with v huv hA hB
  funext a
  unfold Function.uncurry pinBracket
  dsimp [Function.uncurry] at hA hB
  rw [show U v.1 v.2 = U' v.1 v.2 from huv, hA a, hB a]

omit [Fintype Y] in
theorem inputDiv_germ {D D' : Config X n → Config Y n → ℝ}
    {B B' : Config X n → Config Y n → LiftLabel X n → ℝ}
    {p : Config X n × Config Y n}
    (hd : Function.uncurry D =ᶠ[𝓝 p] Function.uncurry D')
    (hb : Function.uncurry B =ᶠ[𝓝 p] Function.uncurry B') :
    (fun v : Config X n × Config Y n =>
      liftDiv (fun q => D q v.2) (fun q => B q v.2) v.1) =ᶠ[𝓝 p]
    (fun v => liftDiv (fun q => D' q v.2) (fun q => B' q v.2) v.1) := by
  have h (a : LiftLabel X n) :
      Function.uncurry (fun q V => B q V a) =ᶠ[𝓝 p]
      Function.uncurry (fun q V => B' q V a) := hb.mono fun v hv => congrFun hv a
  filter_upwards [hb, Filter.eventually_all.mpr (fun a => leftDerivative_eventuallyEq a hd),
    Filter.eventually_all.mpr (fun a => leftDerivative_eventuallyEq a (h a))]
    with v hv hdv hbv
  unfold liftDiv
  dsimp only
  rw [show B v.1 v.2 = B' v.1 v.2 from hv]
  simp only [hdv, hbv]

/-- The bracket divergence identity is local in the kernel and the action. -/
theorem bracket_divergence_congr {D D' : Config X n → Config Y n → ℝ}
    {U U' : LiftKernel X Y n} {p : Config X n × Config Y n}
    (hd : Function.uncurry D =ᶠ[𝓝 p] Function.uncurry D')
    (hu : Function.uncurry U =ᶠ[𝓝 p] Function.uncurry U')
    (A B : LiftLabel Y n → ℝ) :
    (liftDiv (fun q => D q p.2) (fun q => pinBracket U A B q p.2) p.1 =
      liftAlong U A (liftJointDiv D U B) p.1 p.2 -
      liftAlong U B (liftJointDiv D U A) p.1 p.2 +
      liftJointDiv D U (pinComm A B) p.1 p.2) ↔
    (liftDiv (fun q => D' q p.2) (fun q => pinBracket U' A B q p.2) p.1 =
      liftAlong U' A (liftJointDiv D' U' B) p.1 p.2 -
      liftAlong U' B (liftJointDiv D' U' A) p.1 p.2 +
      liftJointDiv D' U' (pinComm A B) p.1 p.2) := by
  have h₁ := (inputDiv_germ hd (bracket_germ hu A B)).eq_of_nhds
  have h₂ := (along_germ (jointDiv_germ hd hu B) hu A).eq_of_nhds
  have h₃ := (along_germ (jointDiv_germ hd hu A) hu B).eq_of_nhds
  have h₄ := (jointDiv_germ hd hu (pinComm A B)).eq_of_nhds
  dsimp [Function.uncurry] at h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]

end

end SigmaModel.PinSourceDivergenceProof

