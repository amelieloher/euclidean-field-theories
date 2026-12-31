module

public import Phi44.Statements.S1314.Source
public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Proofs.S12.Testing.Transfer
import Phi44.Proofs.S1314.Source.Projection
import Phi44.Proofs.S8b.Exports.ProjectionBounds
import Phi44.Proofs.S1314.Source.ResponsePairing
import Phi44.Proofs.S12.Testing.Pairing
import Phi44.Proofs.S12.Testing.Calculus
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S1314.TwoGrad.FieldPairing

/-! Testing the remainder against the perpendicular component of a
level observable, as in lines 4596–4602. -/

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Phi44.Proofs.Source

open S12Testing

private theorem norm_pairing {ι : Type*} {μ : Measure (ι → ℝ)}
    {u v : (ι → ℝ) → ℂ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ‖l2Inner μ u v‖ ≤ Real.sqrt (sqNorm μ u).toReal * Real.sqrt (sqNorm μ v).toReal := by
  rw [TwoGrad.scalar_pairing_eq hu hv, TwoGrad.scalar_norm_eq hu, TwoGrad.scalar_norm_eq hv]
  exact norm_inner_le_norm _ _

/-- The conditioned nonlinear response, tested against an arbitrary
form-domain function, has only the projected force, prediction and
averaged gradient contributions. -/
public theorem projected_response_bound (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hLift : LiftGradient.Weak.Stmt) (hIdent : ResponseIdentities.Stmt) (hSpins : SpinsToDomain.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (ho : Odd b)
    (j : ℕ) (hj : j ≤ M) :
    let Ch := depthChain b Q M mass g
    let μ := spinLaw b Q M mass g
    let ν := levelLaw b Q M mass g j
    let ℓ := (b : ℝ) ^ j
    ∀ (k : TorusSite (Ch.side 0)) {A : ℝ → ℝ} {Z : ℝ → TorusField (Ch.side 0) → ℂ}
      {G : ℝ → TorusField (Ch.side 0) → TorusSite (Ch.side 0) → ℂ},
    let X := wave k
    let q : TorusSite (Ch.side j) := foldMomentum k
    let Y := wave q
    let LY := generator (Ch.H j) Y
    IsResponseFamily μ X (waveCoeff k) A Z G →
    MemLp X 2 μ → 0 < (sqNorm μ X).toReal → 0 < (sqNorm ν Y).toReal →
    (∀ x : TorusSite (Ch.side 0), MemLp (fun φ => (φ x : ℂ)) 2 μ) →
    IsWeakGenerator ν Y (fun _ => waveCoeff q) LY →
    ∀ R > 0, ∀ {f : TorusField (Ch.side j) → ℂ}
      {v : TorusField (Ch.side j) → TorusSite (Ch.side j) → ℂ}, IsWeakGrad ν f v →
    let W := nonlinearResponse μ X (Z R)
    let x := Real.sqrt (sqNorm μ X).toReal
    let P := perpPart ν Y f
    let V := fun φ i => v φ i - (l2Inner ν Y f / ((sqNorm ν Y).toReal : ℂ)) * waveCoeff q i
    let Gdiff := pushedGradient Ch j hj (fun φ i => G R φ i - waveCoeff k i)
    ((R ^ 2)⁻¹ * x) * ‖l2Inner ν f (Ch.spinsTo j hj W)‖ ≤
      x⁻¹ * Real.sqrt (sqNorm ν P).toReal *
        Real.sqrt (sqNorm ν (perpPart ν Y (Ch.spinsTo j hj X))).toReal +
      (x / ℓ) * (Real.sqrt (sqNormField ν V).toReal * Real.sqrt (sqNormField ν Gdiff).toReal +
        |blockSymbol ℓ k| * Real.sqrt (sqNorm ν P).toReal *
          Real.sqrt (sqNorm ν (perpPart ν Y LY)).toReal) := by
  intro Ch μ ν ℓ k A Z G X q Y LY hFam hX hXpos hYpos hs hY R hR f v hf W x P V Gdiff
  have hx : 0 < x := Real.sqrt_pos.mpr hXpos
  have hxsq : x ^ 2 = (sqNorm μ X).toReal := Real.sq_sqrt hXpos.le
  have hℓ : 0 < ℓ := pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _
  have hYY : 0 < sqNorm ν Y := pos_iff_ne_zero.mpr fun h => by
    rw [h, ENNReal.toReal_zero] at hYpos
    exact (lt_irrefl _ hYpos)
  have hZ := (hFam R hR).2.1
  have hW : MemLp W 2 μ := by
    change MemLp (Z R - (responseCoeff μ X (Z R) : ℂ) • X) 2 μ
    exact hZ.1.sub (hX.const_smul _)
  have hWₙ := (hSpins b Q M mass g hg W hW j hj).1
  have hXₙ := (hSpins b Q M mass g hg X hX j hj).1
  have hOrth := (hIdent (Ch.side 0) mass g hg k A Z G hFam R hR).2.1
  have hWperp : l2Inner ν Y (Ch.spinsTo j hj W) = 0 :=
    spinsTo_orthogonal_wave hD hCons hg j hj q hY.1.1 hW hs hOrth
  have hPf : IsWeakGrad ν P V := (perpPart_weakGrad_bound hf hY.1 hYpos).1
  have hEq := response_remainder_pairing hD hCons hLift hIdent hg ho j hj k hFam hX hY R hR hPf
  change (((R ^ 2)⁻¹ : ℝ) : ℂ) * l2Inner ν P (Ch.spinsTo j hj W) =
    (((((sqNorm μ X).toReal)⁻¹ : ℝ)) : ℂ) * l2Inner ν P (Ch.spinsTo j hj X) -
    (ℓ : ℂ)⁻¹ * (l2InnerField ν V Gdiff - (blockSymbol ℓ k : ℂ) * l2Inner ν P LY) at hEq
  have hwPair : l2Inner ν P (Ch.spinsTo j hj W) = l2Inner ν f (Ch.spinsTo j hj W) :=
    (pairing_perpPart_of_orthogonal hY.1.1 hf.1 hWₙ hWperp).symm
  have hxPair : l2Inner ν P (Ch.spinsTo j hj X) = l2Inner ν P (perpPart ν Y (Ch.spinsTo j hj X)) :=
    perpPart_pairing hY.1.1 hf.1 hXₙ hYY
  have hlPair : l2Inner ν P LY = l2Inner ν P (perpPart ν Y LY) :=
    perpPart_pairing hY.1.1 hf.1 hY.2.1 hYY
  rw [hwPair, hxPair, hlPair] at hEq
  have hG₀ (s : TorusSite (Ch.side 0)) : MemLp (fun φ => waveCoeff k s) 2 μ := by
    let : IsProbabilityMeasure μ := (hD b Q M mass g hg).1.isProbabilityMeasure
    exact memLp_const _
  have hG : ∀ s, MemLp (fun φ => Gdiff φ s) 2 ν := fun s =>
    pushed_memLp hD hCons hg j hj (fun u => (hZ.2.1 u).sub (hG₀ u)) s
  have hMain := (congrArg norm hEq).trans_le (norm_sub_le _ _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (R ^ 2)⁻¹),
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (sqNorm μ X).toReal⁻¹),
    norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hℓ] at hMain
  have hForce : ‖(blockSymbol ℓ k : ℂ) * l2Inner ν P (perpPart ν Y LY)‖ ≤
      |blockSymbol ℓ k| * (Real.sqrt (sqNorm ν P).toReal *
        Real.sqrt (sqNorm ν (perpPart ν Y LY)).toReal) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (norm_pairing hPf.1 (exports_memLp_perpPart hY.1.1 hY.2.1)) (abs_nonneg _)
  have hUpper := hMain.trans (add_le_add
    (mul_le_mul_of_nonneg_left (norm_pairing hPf.1 (exports_memLp_perpPart hY.1.1 hXₙ)) (by positivity))
    (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
      (TwoGrad.norm_l2InnerField_le hPf.2.1 hG) hForce)) (by positivity)))
  have ht := mul_le_mul_of_nonneg_left hUpper hx.le
  rw [← hxsq] at ht
  have hmul : x * (x ^ 2)⁻¹ = x⁻¹ := by field_simp [hx.ne']
  have hLeft : x * ((R ^ 2)⁻¹ * ‖l2Inner ν f (Ch.spinsTo j hj W)‖) =
      ((R ^ 2)⁻¹ * x) * ‖l2Inner ν f (Ch.spinsTo j hj W)‖ := by ring
  rw [hLeft, mul_add, ← mul_assoc, hmul, ← mul_assoc x ℓ⁻¹, ← div_eq_mul_inv] at ht
  convert ht using 1
  ring

end Phi44.Proofs.Source
