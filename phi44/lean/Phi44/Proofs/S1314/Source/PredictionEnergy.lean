module

public import Phi44.Proofs.S1314.Source.ResponsePairing
public import Phi44.Statements.S1314.Source
import Phi44.Proofs.S1314.Source.Projection
import Phi44.Proofs.S8b.Exports.ProjectionBounds
import Phi44.Proofs.S1314.TwoGrad.FieldPairing
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S12.Testing.Calculus

/-! Testing the response identity against the perpendicular
prediction, paper lines 4619–4622. -/

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Phi44.Proofs.Source

open TwoGrad S12Testing

private theorem pairing_norm_bound {ι : Type*} {μ : Measure (ι → ℝ)}
    {u v : (ι → ℝ) → ℂ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ‖l2Inner μ u v‖ ≤ Real.sqrt (sqNorm μ u).toReal * Real.sqrt (sqNorm μ v).toReal := by
  rw [scalar_pairing_eq hu hv, scalar_norm_eq hu, scalar_norm_eq hv]
  exact norm_inner_le_norm _ _

private theorem projected_prediction_pairing {N : ℕ} [NeZero N] {ν : Measure (TorusField N)}
    {U Y Xj : TorusField N → ℂ} (hY : MemLp Y 2 ν) (hXj : MemLp Xj 2 ν)
    (hU : MemLp U 2 ν) (hYY : 0 < sqNorm ν Y) (hAE : U =ᵐ[ν] perpPart ν Y Xj) :
    l2Inner ν U Xj = ((sqNorm ν U).toReal : ℂ) ∧
      ∀ f, MemLp f 2 ν → l2Inner ν U f = l2Inner ν U (perpPart ν Y f) := by
  let V := perpPart ν Y Xj
  have hV : MemLp V 2 ν := exports_memLp_perpPart hY hXj
  have hUV : U =ᵐ[ν] V := hAE
  have hp (f : TorusField N → ℂ) : l2Inner ν U f = l2Inner ν V f :=
    integral_congr_ae (hUV.mono fun x h => congrArg (fun z : ℂ => star z * f x) h)
  have hU₀ : l2Inner ν U Xj = ((sqNorm ν U).toReal : ℂ) := by
    have hV₀ : l2Inner ν V Xj = l2Inner ν V V := perpPart_pairing hY hXj hXj hYY
    calc
      _ = l2Inner ν V Xj := hp Xj
      _ = l2Inner ν V V := hV₀
      _ = l2Inner ν U V := (hp V).symm
      _ = _ := by
        rw [scalar_pairing_eq hU hV, ← MemLp.toLp_congr hU hV hUV,
          inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
        exact congrArg RCLike.ofReal (scalar_sqNorm_eq hU).symm
  exact ⟨hU₀, fun f hf => (hp f).trans ((perpPart_pairing hY hXj hf hYY).trans (hp _).symm)⟩

/-- The squared relative prediction norm is controlled by the averaged
gradient, coarse projected force, and the remaining spin pairing. -/
public theorem prediction_energy_bound (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hLift : LiftGradient.Weak.Stmt) (hIdent : ResponseIdentities.Stmt) (hSpins : SpinsToDomain.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (ho : Odd b)
    (j : ℕ) (hj : j ≤ M) :
    let Ch := depthChain b Q M mass g
    let μ : Measure (TorusField (Ch.side 0)) := Ch.extLaw 0
    let ν : Measure (TorusField (Ch.side j)) := Ch.extLaw (j + 1)
    let ℓ := (b : ℝ) ^ j
    ∀ (k : TorusSite (Ch.side 0)) {A : ℝ → ℝ} {Z : ℝ → TorusField (Ch.side 0) → ℂ}
      {G : ℝ → TorusField (Ch.side 0) → TorusSite (Ch.side 0) → ℂ},
    let X := wave k
    let q : TorusSite (Ch.side j) := foldMomentum k
    let Y := wave q
    let LY := generator (Ch.H j) Y
    IsResponseFamily μ X (waveCoeff k) A Z G →
    MemLp X 2 μ → 0 < (sqNorm μ X).toReal → 0 < (sqNorm ν Y).toReal →
    IsWeakGenerator ν Y (fun _ => waveCoeff q) LY →
    ∀ R > 0, ∀ {U : TorusField (Ch.side j) → ℂ} {v : TorusField (Ch.side j) → TorusSite (Ch.side j) → ℂ},
    IsWeakGrad ν U v →
    U =ᵐ[ν] perpPart ν Y (Ch.spinsTo j (show j ≤ Ch.M from hj) X) →
    let W := nonlinearResponse μ X (Z R)
    let F := forwardFromLevel Ch j hj U
    let Gdiff := pushedGradient Ch j hj (fun φ i => G R φ i - waveCoeff k i)
    (sqNorm ν U).toReal / (sqNorm μ X).toReal ≤
      ℓ⁻¹ * (Real.sqrt (sqNormField ν v).toReal * Real.sqrt (sqNormField ν Gdiff).toReal +
        |blockSymbol ℓ k| * Real.sqrt (sqNorm ν U).toReal *
          Real.sqrt (sqNorm ν (perpPart ν Y LY)).toReal) +
      (R ^ 2)⁻¹ * ‖l2Inner μ F W‖ := by
  intro Ch μ ν ℓ k A Z G X q Y LY hFam hX hXpos hYpos hY R hR U v hU hAE W F Gdiff
  have hYY : 0 < sqNorm ν Y := pos_iff_ne_zero.mpr fun h => by
    rw [h, ENNReal.toReal_zero] at hYpos
    exact (lt_irrefl _ hYpos)
  have hXj := (hSpins b Q M mass g hg X hX j hj).1
  let Xj : TorusField (Ch.side j) → ℂ := Ch.spinsTo j (show j ≤ Ch.M from hj) X
  have hMem : MemLp U 2 ν := hU.1
  obtain ⟨hU₀, hUproj⟩ := projected_prediction_pairing hY.1.1 hXj hMem hYY hAE
  have hU₁ := hUproj LY hY.2.1
  have hZ := (hFam R hR).2.1
  have hW : MemLp W 2 μ := by
    change MemLp (Z R - (responseCoeff μ X (Z R) : ℂ) • X) 2 μ
    exact hZ.1.sub (hX.const_smul _)
  have hPair : l2Inner ν U (Ch.spinsTo j (show j ≤ Ch.M from hj) W) = l2Inner μ F W :=
    spinsTo_pairing hD hCons hg j hj hW hU.1
  have hDiff (i : TorusSite (Ch.side j)) : MemLp (fun φ => Gdiff φ i) 2 ν := by
    let : IsProbabilityMeasure μ := (hD b Q M mass g hg).1.isProbabilityMeasure
    exact pushed_memLp hD hCons hg j hj (fun x => (hZ.2.1 x).sub (memLp_const (waveCoeff k x))) i
  let z := l2InnerField ν v Gdiff - (blockSymbol ℓ k : ℂ) * l2Inner ν U (perpPart ν Y LY)
  have hRearrange : (((sqNorm ν U).toReal / (sqNorm μ X).toReal : ℝ) : ℂ) =
      (ℓ : ℂ)⁻¹ * z + (((R ^ 2)⁻¹ : ℝ) : ℂ) * l2Inner μ F W := by
    as_aux_lemma =>
      have hEq := response_remainder_pairing hD hCons hLift hIdent hg ho j hj k hFam hX hY R hR hU
      change (((R ^ 2)⁻¹ : ℝ) : ℂ) * l2Inner ν U (Ch.spinsTo j (show j ≤ Ch.M from hj) W) =
        (((sqNorm μ X).toReal⁻¹ : ℝ) : ℂ) * l2Inner ν U Xj -
          (ℓ : ℂ)⁻¹ * (l2InnerField ν v Gdiff - (blockSymbol ℓ k : ℂ) * l2Inner ν U LY) at hEq
      rw [hPair, hU₀, hU₁] at hEq
      rw [Complex.ofReal_div, div_eq_inv_mul, ← Complex.ofReal_inv]
      linear_combination -hEq
  have hℓ : 0 < ℓ := pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _
  have h := (congrArg norm hRearrange).trans_le (norm_add_le ..)
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hℓ.le, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
  have hforce : ‖(blockSymbol ℓ k : ℂ) * l2Inner ν U (perpPart ν Y LY)‖ ≤
      |blockSymbol ℓ k| * Real.sqrt (sqNorm ν U).toReal * Real.sqrt (sqNorm ν (perpPart ν Y LY)).toReal := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (pairing_norm_bound hU.1 (exports_memLp_perpPart hY.1.1 hY.2.1))
      (abs_nonneg _)
  have hz : ‖z‖ ≤ Real.sqrt (sqNormField ν v).toReal * Real.sqrt (sqNormField ν Gdiff).toReal +
      |blockSymbol ℓ k| * Real.sqrt (sqNorm ν U).toReal * Real.sqrt (sqNorm ν (perpPart ν Y LY)).toReal :=
    (norm_sub_le ..).trans (add_le_add (norm_l2InnerField_le hU.2.1 hDiff) hforce)
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hℓ.le)) _)

end Phi44.Proofs.Source
