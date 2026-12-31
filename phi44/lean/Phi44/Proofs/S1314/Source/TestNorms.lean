module

public import Phi44.Proofs.S1314.Source.Projection
import Phi44.Proofs.S8b.Exports.ProjectionBounds
import Phi44.Proofs.S1314.TwoGrad.FieldPairing
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S1314.TwoGrad.TransferNorms

/-! Norms of the projected tests in the remainder telescope,
including the scalar cost of removing a coarse wave. -/

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Phi44.Proofs.Source

open TwoGrad

/-- Perpendicular projection contracts the scalar norm. -/
public theorem projected_norm_le {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {Y f : TorusField N → ℂ} (hY : MemLp Y 2 μ) (hf : MemLp f 2 μ)
    (hpos : 0 < (sqNorm μ Y).toReal) :
    Real.sqrt (sqNorm μ (perpPart μ Y f)).toReal ≤ Real.sqrt (sqNorm μ f).toReal := by
  have hYY : 0 < sqNorm μ Y := pos_iff_ne_zero.mpr fun h => by
    rw [h, ENNReal.toReal_zero] at hpos
    exact (lt_irrefl (0 : ℝ)) hpos
  have hp := exports_perpPart_lpNorm_le_sub hY hf hYY 0
  rw [scalar_norm_eq (exports_memLp_perpPart hY hf), scalar_norm_eq hf,
    Lp.norm_toLp, Lp.norm_toLp, ← toReal_eLpNorm, ← toReal_eLpNorm,
    ← lpNorm, ← lpNorm, zero_smul, sub_zero] at *
  exact hp

/-- A coarse wave has deterministic gradient of square norm one. -/
public theorem wave_gradient_sq {N : ℕ} [NeZero N] (μ : Measure (TorusField N))
    [IsProbabilityMeasure μ] (q : TorusSite N) :
    (sqNormField μ (fun _ => waveCoeff q)).toReal = 1 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hL (i : TorusSite N) : MemLp (fun _ : TorusField N => waveCoeff q i) 2 μ := memLp_const _
  rw [field_norm_sum hL]
  have he (x : TorusSite N) : (sqNorm μ (fun _ => waveCoeff q x)).toReal = ((N : ℝ) ^ 2)⁻¹ ^ 2 := by
    rw [sqNorm, lintegral_const, measure_univ, mul_one, ENNReal.toReal_pow, toReal_enorm]
    unfold waveCoeff
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, Complex.norm_exp_ofReal_mul_I, mul_one]
  simp only [he, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, TorusSite, Fintype.card_pi, ZMod.card,
    Finset.prod_const, Fintype.card_fin, Nat.cast_pow]
  field_simp [hN]

/-- Passing to the perpendicular gradient costs at most twice the
unprojected gradient norm plus twice the test norm times the inverse
wave norm. -/
public theorem projected_gradient_norm_le {N : ℕ} [NeZero N] {μ : Measure (TorusField N)} [IsProbabilityMeasure μ]
    {f : TorusField N → ℂ} {v : TorusField N → TorusSite N → ℂ} (q : TorusSite N)
    (hf : IsWeakGrad μ f v) (hY : IsWeakGrad μ (wave q) (fun _ => waveCoeff q))
    (hpos : 0 < (sqNorm μ (wave q)).toReal) :
    let V := fun φ x => v φ x - (l2Inner μ (wave q) f / ((sqNorm μ (wave q)).toReal : ℂ)) * waveCoeff q x
    Real.sqrt (sqNormField μ V).toReal ≤
      2 * (Real.sqrt (sqNormField μ v).toReal +
        Real.sqrt (sqNorm μ f).toReal * (Real.sqrt (sqNorm μ (wave q)).toReal)⁻¹) := by
  intro V
  have h := (perpPart_weakGrad_bound hf hY hpos).2
  rw [wave_gradient_sq μ q, mul_one] at h
  let a := Real.sqrt (sqNormField μ v).toReal
  let b := Real.sqrt (sqNorm μ f).toReal * (Real.sqrt (sqNorm μ (wave q)).toReal)⁻¹
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hsq : (sqNormField μ V).toReal ≤ (2 * (a + b)) ^ 2 := by
    refine h.trans ?_
    have he : a ^ 2 = (sqNormField μ v).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    change 2 * (sqNormField μ v).toReal + 2 * b ^ 2 ≤ _
    rw [← he]
    nlinarith only [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

end Phi44.Proofs.Source
