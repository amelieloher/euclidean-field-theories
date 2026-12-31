module

public import Phi44.Proofs.S1314.Source.ProjectedResponse
import Phi44.Proofs.S1314.Source.TestNorms
import Phi44.Proofs.S1314.Source.RemainderRates

/-! The projected response paired with a test at a single observation,
in the form used for the telescope of lines 4596–4602. -/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Source

open S12Testing

/-- The conditioned nonlinear remainder can be tested using the
unprojected test's scalar norm and gradient norm. -/
public theorem remainder_level (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hLift : LiftGradient.Weak.Stmt) (hIdent : ResponseIdentities.Stmt) (hSpins : SpinsToDomain.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (ho : Odd b)
    (n : ℕ) (hn : n ≤ M) :
    let Ch := depthChain b Q M mass g
    let μ : Measure (TorusField (Ch.side 0)) := Ch.extLaw 0
    let ν : Measure (TorusField (Ch.side n)) := Ch.extLaw (n + 1)
    let ℓ := (b : ℝ) ^ n
    ∀ (k : TorusSite (Ch.side 0)) {A : ℝ → ℝ} {Z : ℝ → TorusField (Ch.side 0) → ℂ}
      {G : ℝ → TorusField (Ch.side 0) → TorusSite (Ch.side 0) → ℂ},
    let X := wave k
    let q : TorusSite (Ch.side n) := foldMomentum k
    let Y := wave q
    let LY := generator (Ch.H n) Y
    IsResponseFamily μ X (waveCoeff k) A Z G →
    MemLp X 2 μ → 0 < (sqNorm μ X).toReal → 0 < (sqNorm ν Y).toReal →
    (∀ x : TorusSite (Ch.side 0), MemLp (fun φ => (φ x : ℂ)) 2 μ) →
    IsWeakGenerator ν Y (fun _ => waveCoeff q) LY →
    ∀ (R : ℝ), 0 < R →
    let W := nonlinearResponse μ X (Z R)
    let x := Real.sqrt (sqNorm μ X).toReal
    let Gdiff := pushedGradient Ch n hn (fun φ i => G R φ i - waveCoeff k i)
    ∀ {κ d gi C B : ℝ}, 1 ≤ (b : ℝ) → 0 ≤ κ → 0 ≤ d → 0 ≤ gi → 0 ≤ C → 0 ≤ B →
      (Real.sqrt (sqNorm ν Y).toReal)⁻¹ ≤ B →
      x / ℓ ≤ C * (b : ℝ) ^ (-d) →
      Real.sqrt (sqNorm ν (perpPart ν Y (Ch.spinsTo n hn X))).toReal ≤
        C * gi * (b : ℝ) ^ (-(1 - κ) * d) * x →
      Real.sqrt (sqNormField ν Gdiff).toReal ≤ C * gi * (b : ℝ) ^ (-(4 * κ * d)) →
      |blockSymbol ℓ k| ≤ C * (b : ℝ) ^ (-d) →
      Real.sqrt (sqNorm ν (perpPart ν Y LY)).toReal ≤ C * gi →
      ∀ {f : TorusField (Ch.side n) → ℂ} {v : TorusField (Ch.side n) → TorusSite (Ch.side n) → ℂ},
        IsWeakGrad ν f v →
        ((R ^ 2)⁻¹ * x) * ‖l2Inner ν f (Ch.spinsTo n hn W)‖ ≤
          (C + C ^ 3 + 2 * C ^ 2 * (1 + B)) * gi *
            ((b : ℝ) ^ (-(1 + 4 * κ) * d) * Real.sqrt (sqNormField ν v).toReal +
              (b : ℝ) ^ (-(1 - κ) * d) * Real.sqrt (sqNorm ν f).toReal) := by
  intro Ch μ ν ℓ k A Z G X q Y LY hFam hX hXpos hYpos hs hY R hR W x Gdiff
    κ d gi C B hb hκ hd hgi hC hB hYinv hRatio hPred hAvg hSym hForce f v hf
  let : IsProbabilityMeasure ν := ((hD b Q M mass g hg).2.2.1 n hn).isProbabilityMeasure
  let P := perpPart ν Y f
  let V (φ : TorusField (Ch.side n)) (i : TorusSite (Ch.side n)) :=
    v φ i - (l2Inner ν Y f / ((sqNorm ν Y).toReal : ℂ)) * waveCoeff q i
  have hProj : Real.sqrt (sqNormField ν V).toReal ≤
      2 * (Real.sqrt (sqNormField ν v).toReal + Real.sqrt (sqNorm ν f).toReal * (Real.sqrt (sqNorm ν Y).toReal)⁻¹) :=
    projected_gradient_norm_le q hf hY.1 hYpos
  have hMul : Real.sqrt (sqNorm ν f).toReal * (Real.sqrt (sqNorm ν Y).toReal)⁻¹ ≤
      B * Real.sqrt (sqNorm ν f).toReal := by
    rw [mul_comm (Real.sqrt (sqNorm ν f).toReal)]
    exact mul_le_mul_of_nonneg_right hYinv (Real.sqrt_nonneg _)
  have hVp : Real.sqrt (sqNormField ν V).toReal ≤
      2 * (Real.sqrt (sqNormField ν v).toReal + B * Real.sqrt (sqNorm ν f).toReal) :=
    hProj.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hMul) (by norm_num))
  have h := projected_response_bound hD hCons hLift hIdent hSpins hg ho n hn k hFam hX hXpos hYpos hs hY R hR hf
  have h' := remainder_level_rates hb hκ hd hgi hC hB (Real.sqrt_pos.mpr hXpos)
    (pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _) (Real.sqrt_nonneg (sqNorm ν f).toReal)
    (Real.sqrt_nonneg (sqNormField ν v).toReal) (Real.sqrt_nonneg (sqNorm ν P).toReal)
    (Real.sqrt_nonneg (sqNormField ν V).toReal) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (abs_nonneg _) (Real.sqrt_nonneg _) (projected_norm_le hY.1.1 hf.1 hYpos) hVp
    hRatio hPred hAvg hSym hForce
  exact h.trans h'

end Phi44.Proofs.Source
