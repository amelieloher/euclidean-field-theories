module

public import Phi44.Proofs.S12.EChain.Kernel
public import Phi44.Proofs.S12.EChain.Potentials
import Phi44.Proofs.S7b.Gibbs.Moments

/-! The two one-step cases of (e.chain), paper lines 3859–3864. -/

open MeasureTheory
open scoped ENNReal ContDiff Matrix

namespace Phi44.Proofs.EChain

/-- The spin step uses the posterior potential from line 3861. -/
public theorem spinStep (hHS : HelfferSjostrand.Covariance.Stmt)
    (hReg : SpinPotential.Regular.Stmt) {L : ℕ} [NeZero L]
    {mass g : ℝ} (hg : 0 < g) (hmass : 0 < 64 + mass)
    {ν : Measure (TorusField L)} {H : TorusField L → ℝ}
    (hH : Continuous H) (hdH : HasGibbsDensity H)
    (hκ : Measurable (spinConditionalLaw L mass g))
    (hm : (gibbsLaw H).bind (spinConditionalLaw L mass g) = ν)
    (hdom : ∀ s, ∃ K : ℝ≥0∞, K < ⊤ ∧ spinConditionalLaw L mass g s ≤ K • ν)
    {J : TorusField L → TorusField L → Matrix (TorusSite L) (TorusSite L) ℝ}
    (hJ : IsSpinLink L mass g J) {F : TorusField L → ℂ}
    {G : TorusField L → TorusSite L → ℂ} (hFG : IsWeakGrad ν F G) :
    let T := spinCondExp L mass g F
    let U (s : TorusField L) (y : TorusSite L) :=
      ∫ z, ∑ x, (J s z x y : ℂ) * G z x ∂spinConditionalLaw L mass g s
    Differentiable ℝ T ∧ IsWeakGrad (gibbsLaw H) T U ∧ ∀ s y, classicalGrad T s y = U s y := by
  let W := spinPotential L mass g
  have hr (s : TorusField L) := hReg L mass g hg s
  have he (s : TorusField L) := Phi44.Proofs.gibbsLawExpMoments (TorusSite L) (W s) (64 + mass) hmass
    ((hr s).1.contDiff.of_le (by simp)) (hr s).2
  have hd (s : TorusField L) : HasGibbsDensity (W s) := (he s).1
  refine weakPosteriorStep (W := W) (J := J) hH hdH (fun s => (hr s).1.contDiff) hd
    (spinTilt L) (spinLaw_tilt (hd 0)) (fun s => (he s).2.2)
    hκ hm hdom (K := 64 / (64 + mass))
    (fun s x y => (hJ s).contDiff x y) (spinLink_bound hReg hg hmass hJ) ?_ hFG
  intro a ha hc s y
  exact ((spinGradientReal hHS hReg hg hmass hJ (testExpGradient ha hc)).2.2 s y).2

/-- A block step uses (e.gradient), transporting the preceding field and site
along equality of the two presentations of the fine torus. -/
public theorem blockStep (hGrad : ConditionalExpectation.Gradient.Stmt)
    {b N P : ℕ} [NeZero b] [NeZero N] [NeZero P] (hside : P = b * N)
    {V : TorusField (b * N) → ℝ} (hV : HasBoundedHigherDerivs V) {c : ℝ} (hc : 0 < c)
    (hConv : ∀ s, HessianGE c (conditionalPotential b V s))
    {ν : Measure (TorusField P)} {H : TorusField N → ℝ}
    (hH : Continuous H) (hdH : HasGibbsDensity H)
    {J : TorusField N → TorusField P → Matrix (TorusSite P) (TorusSite N) ℝ}
    (hJ : IsLink b V (fun s z => Matrix.of fun x y => J s (castField hside.symm z) (castSite hside.symm x) y))
    {K : ℝ} (hB : ∀ s z x y, |J s z x y| ≤ K)
    {F : TorusField P → ℂ} {G : TorusField P → TorusSite P → ℂ} (hFG : IsWeakGrad ν F G) :
    let κ (s : TorusField N) := (conditionalLaw b V s).map (castField hside.symm)
    Measurable κ → (gibbsLaw H).bind κ = ν →
    (∀ s, ∃ C : ℝ≥0∞, C < ⊤ ∧ κ s ≤ C • ν) →
    let T (s : TorusField N) := ∫ z, F z ∂κ s
    let U (s : TorusField N) (y : TorusSite N) := ∫ z, ∑ x, (J s z x y : ℂ) * G z x ∂κ s
    Differentiable ℝ T ∧ IsWeakGrad (gibbsLaw H) T U ∧ ∀ s y, classicalGrad T s y = U s y := by
  subst P
  change IsLink b V J at hJ
  intro κ hκ hm hdom T U
  have hk (s : TorusField N) : κ s = conditionalLaw b V s := by
    change (conditionalLaw b V s).map id = _
    exact Measure.map_id
  let W := conditionalPotential b V
  have hk' : κ = (fun s => gibbsLaw (W s)) := funext hk
  have hs (s : TorusField N) : ContDiff ℝ ∞ (W s) := blockPotential_smooth hV s
  have he (s : TorusField N) := Phi44.Proofs.gibbsLawExpMoments (TorusSite (b * N)) (W s) c hc
    ((hs s).of_le (by simp)) (hConv s)
  have hd (s : TorusField N) : HasGibbsDensity (W s) := (he s).1
  have hJs (s : TorusField N) (x : TorusSite (b * N)) (y : TorusSite N) :
      ContDiff ℝ ∞ (fun z => J s z x y) := (hJ s).contDiff x y
  have hClass (a : TorusField (b * N) → ℝ) (ha : ContDiff ℝ ∞ a) (ha' : HasCompactSupport a)
      (s : TorusField N) (y : TorusSite N) :
      partialAt (fun t => ∫ z, a z ∂gibbsLaw (W t)) y s =
        ∫ z, ∑ x, J s z x y * partialAt a x z ∂gibbsLaw (W s) :=
    ((hGrad b N V c hc hV hConv J hJ a (testExpGradient ha ha')).2.2.2 s y).2
  have h := weakPosteriorStep (W := W) (J := J) hH hdH hs hd (blockTilt b N)
    (blockLaw_tilt V hd) (fun s => (he s).2.2) (hk' ▸ hκ) (hk' ▸ hm)
    (fun s => congrFun hk' s ▸ hdom s) hJs hB hClass hFG
  simpa only [T, U, hk, conditionalLaw, W] using h

end Phi44.Proofs.EChain
