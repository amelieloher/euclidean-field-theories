module

public import Phi44.Statements.Foundations.P1.LatticeGreen
public import Phi44.Defs.S8a.StepObjectsZ4
import Phi44.Proofs.Foundations.S7.RefZ4.FourierRows
import Phi44.Proofs.Foundations.S7.RefZ4.Integrability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The level-zero covariance at zero mass

The initial covariance in paper line 2170 is the inverse Laplacian minus the
diagonal correction from the smoothing (B = 1 + \Delta/64).
-/

open Complex MeasureTheory

namespace Phi44.Proofs

private theorem boxes_eq : momentumBox = brillouinZone := by
  rw [momentumBox, brillouinZone, Set.pi_univ_Icc]

private theorem coef_cos_integral (z : Site) :
    (2 * Real.pi)⁻¹ ^ 4 * (∫ q in momentumBox, Real.cos (momentumDot q z)) =
      if z = 0 then 1 else 0 := by
  classical
  let K (w : Site) : ℂ := if w = 0 then 1 else 0
  have hK : Summable (fun w => ‖K w‖) := by
    simpa [K, apply_ite] using (hasSum_ite_eq (0 : Site) (1 : ℝ)).summable
  have hF : ∀ᵐ q ∂volume.restrict brillouinZone,
      HasSum (fun w : Site => K w * exp (momentumDot q w * I)) 1 := by
    exact Filter.Eventually.of_forall fun q => (hasSum_ite_eq (0 : Site) (1 : ℂ)).congr_fun fun w => by
      by_cases hw : w = 0 <;> simp [K, hw, momentumDot]
  have h := referenceChain_readRowCoeff K (fun _ => 1) hK hF (-z)
  rw [neg_neg] at h
  have hi : IntegrableOn (fun q => exp (momentumDot q z * I)) momentumBox := by
    rw [boxes_eq]
    exact ContinuousOn.integrableOn_compact isCompact_Icc (by unfold momentumDot; fun_prop)
  have he := congrArg Complex.re h
  rw [fourierCoeff4, ← boxes_eq] at he
  simp only [one_mul, re_ofReal_mul] at he
  change (2 * Real.pi)⁻¹ ^ 4 * RCLike.re
    (∫ q in momentumBox, exp (momentumDot q z * I)) = (K (-z)).re at he
  rw [← integral_re hi] at he
  have hw (q : Fin 4 → ℝ) :
      RCLike.re (exp (momentumDot q z * I)) = Real.cos (momentumDot q z) := exp_ofReal_mul_I_re _
  simpa only [hw, K, neg_eq_zero, apply_ite, one_re, zero_re] using he

private theorem aliasFactor_one (v : ℝ) : aliasFactor 1 v = 1 := by
  unfold aliasFactor
  simp only [Nat.cast_one, one_mul]
  split_ifs with h
  · have hs := Real.sin_sq_add_cos_sq (v / 2)
    rw [h] at hs
    exact div_self (by intro he; rw [he] at hs; norm_num at hs)
  · exact div_self h

private theorem coef_aliasMomentum_one (q : Fin 4 → ℝ) (k : Fin 4 → Fin 1) :
    aliasMomentum 1 q k = q := by
  funext j
  simp [aliasMomentum]

private theorem coef_refSymbol_base (b : ℕ) [NeZero b] (ν t : ℝ) (q : Fin 4 → ℝ) :
    refSymbol b 0 ν t q = (ν * omegaSymbol q / (1 - omegaSymbol q / 64) + t)⁻¹ := by
  have hF (k : Fin 4 → Fin 1) : aliasF 1 q k = 1 := by simp [aliasF, aliasFactor_one]
  simp [refSymbol, tau, aliasA, hF, coef_aliasMomentum_one, one_div]
  change ((Fintype.card (Fin 4 → Fin 1) : ℕ) : ℝ) * _ = _
  simp

private theorem coef_symbol_base_ne (b : ℕ) [NeZero b] {ν : ℝ} (hν : 1 / 2 ≤ ν)
    {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) (hq0 : q ≠ 0) : refSymbol b 0 ν 0 q ≠ 0 := by
  have h := referenceChain_refSymbolAlias_ne_zero (b := b) (s := 1) 0 hν
    (t := 0) le_rfl hq hq0 0
  simpa only [coef_aliasMomentum_one] using h

private theorem coef_condMeanZ4_base (b : ℕ) [NeZero b] {ν : ℝ} (hν : 1 / 2 ≤ ν) (x y : Site) :
    condMeanZ4 b 0 0 ν 0 x y = if x = y then 1 else 0 := by
  classical
  unfold condMeanZ4
  simp only [Nat.sub_zero, pow_zero, Nat.cast_one, one_pow, inv_one, mul_one]
  have he : (∫ q in momentumBox, ∑ k : Fin 4 → Fin 1,
      condMeanSymbol b 0 0 ν 0 q k *
        Real.cos (∑ j, aliasMomentum 1 q k j * ((x j : ℝ) - 1 * (y j : ℝ)))) =
      ∫ q in momentumBox, Real.cos (momentumDot q (x - y)) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem ((isCompact_univ_pi fun _ => isCompact_Icc).measurableSet),
      Measure.ae_ne (volume.restrict momentumBox) (0 : Fin 4 → ℝ)] with q hq hq0
    have hne := coef_symbol_base_ne b hν hq hq0
    simp [condMeanSymbol, aliasF, aliasFactor_one, coef_aliasMomentum_one, div_self hne, momentumDot,
      Pi.sub_apply, Int.cast_sub]
  calc
    _ = (2 * Real.pi)⁻¹ ^ 4 * (∫ q in momentumBox, Real.cos (momentumDot q (x - y))) :=
      congrArg ((2 * Real.pi)⁻¹ ^ 4 * ·) he
    _ = _ := by simp only [coef_cos_integral, sub_eq_zero]

/-- At mass zero the lattice covariance at level zero is `ν⁻¹(G₀ − δ₀/64)`,
with the normalization of the pinned paper at line 2170. -/
public theorem coef_levelZeroCovZ4_base (h : LatticeGreenFunction.Stmt)
    (b : ℕ) [NeZero b] {ν : ℝ} (hν : 1 / 2 ≤ ν) (x y : Site) :
    levelZeroCovZ4 b 0 ν 0 x y =
      ν⁻¹ * (latticeGreen (y - x) - (if x = y then 1 else 0) / 64) := by
  classical
  have hv : 0 < ν := by linarith
  have hs : levelZeroCovZ4 b 0 ν 0 x y = refCovKernelZ4 b 0 ν 0 (y - x) := by
    unfold levelZeroCovZ4
    have he (uv : Site × Site) :
        condMeanZ4 b 0 0 ν 0 x uv.1 * refCovKernelZ4 b 0 ν 0 (uv.2 - uv.1) *
          condMeanZ4 b 0 0 ν 0 y uv.2 =
        if uv = (x, y) then refCovKernelZ4 b 0 ν 0 (y - x) else 0 := by
      rw [coef_condMeanZ4_base b hν, coef_condMeanZ4_base b hν]
      rcases uv with ⟨u, v⟩
      by_cases hu : x = u <;> by_cases hw : y = v <;> simp [hu, hw, eq_comm]
    simp only [he, tsum_ite_eq]
  rw [hs]
  let z := y - x
  have hν' : ν ≠ 0 := hv.ne'
  have hf : (fun q : Fin 4 → ℝ => refSymbol b 0 ν 0 q * Real.cos (momentumDot q z)) =ᵐ[
      volume.restrict momentumBox]
      (fun q => ν⁻¹ * (Real.cos (momentumDot q z) / latticeSymbol q -
        Real.cos (momentumDot q z) / 64)) := by
    filter_upwards [ae_restrict_mem ((isCompact_univ_pi fun _ => isCompact_Icc).measurableSet),
      Measure.ae_ne (volume.restrict momentumBox) (0 : Fin 4 → ℝ)] with q hq hq0
    have hne := coef_symbol_base_ne b hν hq hq0
    rw [coef_refSymbol_base, add_zero] at hne
    have hw : omegaSymbol q ≠ 0 := by intro hh; simp [hh] at hne
    have hb : 1 - omegaSymbol q / 64 ≠ 0 := by intro hh; simp [hh] at hne
    have hs : latticeSymbol q = omegaSymbol q := by simp only [latticeSymbol, omegaSymbol, Finset.mul_sum]
    rw [coef_refSymbol_base, add_zero, hs]
    field_simp
  change _ * (∫ q in momentumBox, refSymbol b 0 ν 0 q * Real.cos (momentumDot q z)) = _
  rw [integral_congr_ae hf, integral_const_mul, mul_left_comm, latticeGreen, ← boxes_eq]
  have hcos : IntegrableOn (fun q => Real.cos (momentumDot q z)) momentumBox := by
    rw [boxes_eq]
    exact ContinuousOn.integrableOn_compact isCompact_Icc (by unfold momentumDot; fun_prop)
  have hg : IntegrableOn (fun q => Real.cos (momentumDot q z) / latticeSymbol q) momentumBox := by
    rw [boxes_eq]
    simp_rw [div_eq_mul_inv, mul_comm (Real.cos _)]
    exact h.1.mul_bdd (c := 1) (Measurable.aestronglyMeasurable (by unfold momentumDot; fun_prop))
      (Filter.Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  rw [integral_sub hg (hcos.div_const 64), mul_sub, integral_div, ← mul_div_assoc, coef_cos_integral]
  have hz : z = 0 ↔ x = y := by dsimp [z]; rw [sub_eq_zero, eq_comm]
  simp only [hz]
  rfl

end Phi44.Proofs
