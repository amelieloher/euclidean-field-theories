module

public import YMFlow.M2.Proofs.ScalingAll.Four.Core
import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Series.Series03
import YMFlow.Lib.Series.Series07

/-!
# Kernels on `ℓ¹` fields and the Fourier form of the pairing `⟨u, k u'⟩`

`ColB` and its lemmas are copied from M1 `Lift/L1`, `piOf_conjTranspose` from M1 `Lift/Step`.
For a translation invariant `k` with summable rows and columns whose symbol is transverse
(`k̂ = Πk̂Π` where `h ≠ 0`), and `ℓ¹` fields `u, u'` with `Πû = L`, `Πû' = L'` a.e.:
`⟨u, k u'⟩ = (2π)⁻⁴ ∫ L* k̂ L'`.
-/

public section

noncomputable section

open MeasureTheory Complex Matrix

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

/-- The Fourier form of `⟨u, k u'⟩`. -/
theorem pair_fourier {k : Kern} (hTI : k.TransInv) {R : ℝ} (hk : Lib.Series.ColB k R)
    (hrow : ∀ e, Summable fun e' => |k e e'|)
    (hproj : ∀ q, hvec q ≠ 0 → k.symbolK q = piK q * k.symbolK q * piK q)
    {u u' : Field ℤ ℝ} (hu : Summable fun e => |u e|) (hu' : Summable fun e => |u' e|)
    {L L' : (Dir → ℝ) → Dir → ℂ} (hL : ∀ᵐ q ∂μk, piK q *ᵥ fourierField u q = L q)
    (hL' : ∀ᵐ q ∂μk, piK q *ᵥ fourierField u' q = L' q) :
    ((∑' e, u e * k.act u' e : ℝ) : ℂ) = (((2 * Real.pi) ^ 4 : ℝ) : ℂ)⁻¹ *
      ∫ q in kbox, star (L q) ⬝ᵥ (k.symbolK q *ᵥ L' q) := by
  rw [l1_parseval u (k.act u') hu (hk.act_norm u' hu').1]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hL, hL', ae_hvec_ne'] with q h1 h2 h3
  rw [Lib.Series.l1_conv u' hu' k hTI hrow q, ← h1, ← h2, star_mulVec, Lib.Misc.piK_herm, ← dotProduct_mulVec]
  conv_lhs => rw [hproj q h3, ← mulVec_mulVec, ← mulVec_mulVec]

end YMFlow.M2.Proofs.ScalingAll
