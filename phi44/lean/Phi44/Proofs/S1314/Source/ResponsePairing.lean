module

public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Proofs.S12.Testing.Transfer
import Phi44.Proofs.S12.Testing.PairedLift
import Phi44.Proofs.S12.Testing.Calculus

/-! The weak pairing form of the remainder identity in Lemma 13.4,
paper lines 4574–4582. -/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Source

open S12Testing

/-- Pair the response generator against a lifted test, then transfer its
gradient back to the observation. The constant wave gradient contributes
the coarse wave generator with coefficient given by the block symbol. -/
public theorem response_remainder_pairing (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hLift : LiftGradient.Weak.Stmt) (hIdent : ResponseIdentities.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (ho : Odd b)
    (j : ℕ) (hj : j ≤ M) :
    let Ch := depthChain b Q M mass g
    let μ := torusGibbs (Ch.side 0) mass g
    let ν := gibbsLaw (Ch.H j)
    let ell := (b : ℝ) ^ j
    ∀ (k : TorusSite (Ch.side 0)) {A : ℝ → ℝ} {Z : ℝ → TorusField (Ch.side 0) → ℂ}
      {G : ℝ → TorusField (Ch.side 0) → TorusSite (Ch.side 0) → ℂ},
    let X := wave k
    let q : TorusSite (Ch.side j) := foldMomentum k
    let LY := generator (Ch.H j) (wave q)
    IsResponseFamily μ X (waveCoeff k) A Z G →
    MemLp X 2 μ →
    IsWeakGenerator ν (wave q) (fun _ => waveCoeff q) LY →
    ∀ R > 0, ∀ {f : TorusField (Ch.side j) → ℂ}
      {v : TorusField (Ch.side j) → TorusSite (Ch.side j) → ℂ}, IsWeakGrad ν f v →
    let W := nonlinearResponse μ X (Z R)
    let n : ℂ := (((sqNorm μ X).toReal)⁻¹ : ℝ)
    let s : ℂ := ((R ^ 2)⁻¹ : ℝ)
    let Gdiff := pushedGradient Ch j hj (fun φ x => G R φ x - waveCoeff k x)
    s * l2Inner ν f (Ch.spinsTo j hj W) =
      n * l2Inner ν f (Ch.spinsTo j hj X) -
        (ell : ℂ)⁻¹ * (l2InnerField ν v Gdiff -
          (blockSymbol ell k : ℂ) * l2Inner ν f LY) := by
  intro Ch μ ν ell k A Z G X q LY hFamily hX hY R hR f v hf W n s Gdiff
  let d := forwardFromLevel Ch j hj f
  let t := (((ell⁻¹ : ℝ) : ℂ)) • liftVector Ch j hj v
  let vX (_ : TorusField (Ch.side 0)) := waveCoeff k
  let ΔG := fun φ x => G R φ x - vX φ x
  let B : ℂ := blockSymbol ell k
  have ht : IsWeakGrad μ d t := forward_weakGrad hLift hg j hj hf
  have hZgen : IsWeakGenerator μ (Z R) (G R) (- (n • X - s • W)) := by
    change IsWeakGenerator μ (Z R) (G R) (fun φ => -(n * X φ - s * W φ))
    simpa only [n, s, Complex.ofReal_inv, Complex.ofReal_pow] using (hIdent (Ch.side 0) mass g hg k A Z G hFamily R hR).2.2.2.2.2
  have hW : MemLp W 2 μ := by
    change MemLp (Z R - (responseCoeff μ X (Z R) : ℂ) • X) 2 μ
    exact hZgen.1.1.sub (hX.const_smul _)
  have hXg (x : TorusSite (Ch.side 0)) : MemLp (fun φ => vX φ x) 2 μ := by
    let : IsProbabilityMeasure μ := (hD b Q M mass g hg).1.isProbabilityMeasure
    exact memLp_const _
  have hΔ (x : TorusSite (Ch.side 0)) : MemLp (fun φ => ΔG φ x) 2 μ :=
    (hZgen.1.2.1 x).sub (hXg x)
  have hPair {F : TorusField (Ch.side 0) → ℂ} (hF : MemLp F 2 μ) :
      l2Inner ν f (Ch.spinsTo j hj F) = l2Inner μ d F :=
    spinsTo_pairing hD hCons hg j hj hF hf.1
  have hDiff := lift_pair hD hCons hg j hj hΔ hf.2.1
  have hLinear := lift_pair hD hCons hg j hj hXg hf.2.1
  have hLP : l2InnerField ν v (pushedGradient Ch j hj vX) = - (B * l2Inner ν f LY) := by
    let vY (_ : TorusField (Ch.side j)) := waveCoeff q
    have hh : pushedGradient Ch j hj vX = B • vY := pushed_wave hD hg ho j hj k
    rw [hh, field_scale, hY.2.2 f v hf, mul_neg]
  have hw := hZgen.2.2 d t ht
  have hNeg : - (n • X - s • W) = s • W - n • X := by abel
  rw [hNeg, scalar_sub ht.1 (hW.const_smul s) (hX.const_smul n), scalar_scale, scalar_scale,
    ← hPair hW, ← hPair hX] at hw
  have hSub : l2InnerField μ t ΔG = l2InnerField μ t (G R) - l2InnerField μ t vX :=
    field_sub ht.2.1 hZgen.1.2.1 hXg
  change l2InnerField ν v Gdiff = (ell : ℂ) * l2InnerField μ t ΔG at hDiff
  change l2InnerField ν v (pushedGradient Ch j hj vX) =
    (ell : ℂ) * l2InnerField μ t vX at hLinear
  rw [hLP] at hLinear
  have he : (ell : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne b)))
  field_simp [he]
  linear_combination (ell : ℂ) * hw + hDiff + (ell : ℂ) * hSub + hLinear

end Phi44.Proofs.Source
