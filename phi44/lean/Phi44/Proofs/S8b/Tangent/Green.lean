module

public import Phi44.Statements.Foundations.P1.LatticeGreen
public import Phi44.Defs.S8a.Symbols
import Phi44.Proofs.Foundations.S7.RefZ4.Integrability
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp

/-! The Fourier calculation of the level-zero diagonal in paper line 2393. -/

namespace Phi44.Proofs

open MeasureTheory

private theorem tangent_aliasFactor_one (v : ℝ) : aliasFactor 1 v = 1 := by
  unfold aliasFactor
  simp only [Nat.cast_one, one_mul]
  split_ifs with h
  · have hs := Real.sin_sq_add_cos_sq (v / 2)
    rw [h] at hs
    exact div_self (by intro he; rw [he] at hs; norm_num at hs)
  · exact div_self h

private theorem tangent_refSymbol_zero (b : ℕ) [NeZero b] (q : Fin 4 → ℝ) :
    refSymbol b 0 1 0 q = (omegaSymbol q / (1 - omegaSymbol q / 64))⁻¹ := by
  have hm (k : Fin 4 → Fin 1) : aliasMomentum 1 q k = q := by
    funext j
    simp [aliasMomentum]
  have hF (k : Fin 4 → Fin 1) : aliasF 1 q k = 1 := by
    simp [aliasF, tangent_aliasFactor_one]
  simp [refSymbol, tau, aliasA, hF, hm, one_div]
  change ((Fintype.card (Fin 4 → Fin 1) : ℕ) : ℝ) * _ = _
  simp

/-- At the origin, the massless reference covariance at level zero is
the Green function minus the diagonal contribution of the smoothing. -/
public theorem tangent_refCovZ4_zero (h : LatticeGreenFunction.Stmt)
    (b : ℕ) [NeZero b] :
    refCovZ4 b 0 1 0 = latticeGreen 0 - 1 / 64 := by
  have hbox : momentumBox = brillouinZone := by
    rw [momentumBox, brillouinZone, Set.pi_univ_Icc]
  have he : (fun q => refSymbol b 0 1 0 q) =ᵐ[volume.restrict momentumBox]
      (fun q => (latticeSymbol q)⁻¹ - 1 / 64) := by
    filter_upwards [ae_restrict_mem ((isCompact_univ_pi fun _ => isCompact_Icc).measurableSet),
      Measure.ae_ne (volume.restrict momentumBox) (0 : Fin 4 → ℝ)] with q hq hq0
    have hne := referenceChain_refSymbolAlias_ne_zero (b := b) (s := 1) 0
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (t := 0) le_rfl hq hq0 0
    have hm : aliasMomentum 1 q (0 : Fin 4 → Fin 1) = q := by
      funext j
      simp [aliasMomentum]
    rw [hm, tangent_refSymbol_zero] at hne
    have hw : omegaSymbol q ≠ 0 := by intro hh; simp [hh] at hne
    have hd : 1 - omegaSymbol q / 64 ≠ 0 := by intro hh; simp [hh] at hne
    have hs : latticeSymbol q = omegaSymbol q := by
      simp only [latticeSymbol, omegaSymbol, Finset.mul_sum]
    rw [tangent_refSymbol_zero, hs]
    field_simp
  have hvol : volume.real brillouinZone = (2 * Real.pi) ^ 4 := by
    unfold brillouinZone Measure.real
    rw [Real.volume_Icc_pi_toReal (fun _ => neg_le_self Real.pi_pos.le)]
    simp only [sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin, two_mul]
  have hconst : IntegrableOn (fun _ : Fin 4 → ℝ => (1 / 64 : ℝ)) brillouinZone :=
    integrableOn_const (by unfold brillouinZone; exact isCompact_Icc.measure_lt_top.ne)
  unfold refCovZ4 latticeGreen
  simp only [momentumDot, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero,
    Real.cos_zero, mul_one, one_div]
  rw [integral_congr_ae he, hbox, integral_sub h.1 hconst, mul_sub, setIntegral_const,
    smul_eq_mul, hvol, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by positivity)]
  norm_num

end Phi44.Proofs
