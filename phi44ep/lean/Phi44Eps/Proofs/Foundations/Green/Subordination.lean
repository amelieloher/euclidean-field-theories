module

public import Phi44Eps.Statements.Foundations.FndA.HeatKernel
import Phi44Eps.Proofs.Foundations.Fourier.BrillouinTorus
import Phi44Eps.Proofs.Foundations.Fourier.Coefficients
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.HeatLine.Basic
import Phi44Eps.Proofs.Foundations.HeatLine.Bounds
import Phi44Eps.Proofs.Foundations.HeatLine.Product
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Green function as an integral over heat times

The target is `greenSubordination` (`paper/phi44eps.tex`, lines 150 and 972): `A⁻¹(x) = Γ(α/2)⁻¹ ∫₀^∞ t^{α/2-1} p_t(x) dt`. Since `p_t(0) ≤ 1` and `p_t(0) ≤ C t^{-3/2}`
for `t ≥ 1`, the function `t^{α/2-1} e^{-tω₀(p)}` is integrable on `(0,∞) × [-π,π]³` (Tonelli). Fubini gives the formula, and also the integrability of the
symbol `1/ω` over the Brillouin zone (`integrableOn_inv_latticeSymbol`).
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs

namespace Green

/-- The symbol of `-Δ` vanishes in the Brillouin zone only at the origin. -/
theorem lapSymbol_pos {p : Space} (hp : p ∈ brillouinZone) (h0 : p ≠ 0) : 0 < lapSymbol p := by
  refine (Fourier.lapSymbol_nonneg p).lt_of_ne fun h => h0 ?_
  have hs : ∑ k, (1 - Real.cos (p k)) = 0 := by
    unfold lapSymbol at h
    linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ => sub_nonneg.mpr (Real.cos_le_one _)] at hs
  ext k
  have hpi := Real.pi_pos
  have hk := hp k
  exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hk.1]) (by linarith [hk.2])).mp (by linarith [hs k (Finset.mem_univ k)])

theorem ae_lapSymbol_pos : ∀ᵐ p ∂((volume : Measure Space).restrict brillouinZone), 0 < lapSymbol p := by
  have h0 : ∀ᵐ p ∂((volume : Measure Space).restrict brillouinZone), p ≠ 0 := ae_restrict_of_ae (Measure.ae_ne volume 0)
  filter_upwards [ae_restrict_mem Fourier.measurableSet_brillouinZone, h0] with p hp hp0 using lapSymbol_pos hp hp0

/-- The decay of the heat kernel at the origin. -/
private theorem exists_heatKernel_zero_le : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → heatKernel t 0 ≤ C * t ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C, hC⟩ := lineHeatKernelBounds.1 0 1 one_pos
  refine ⟨C ^ 3, fun t ht => ?_⟩
  have ht0 : 0 < t := one_pos.trans_le ht
  have h := hC t ht 0
  simp only [Function.iterate_zero, id_eq, Int.cast_zero, abs_zero, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one,
    Nat.cast_zero, add_zero] at h
  have hp : (t ^ (-(1 / 2) : ℝ)) ^ 3 = t ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    norm_num
  rw [heatKernelProduct t 0, ← hp, ← mul_pow]
  simp only [Pi.zero_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (HeatLine.lineHeatKernel_nonneg ht0.le 0) ((le_abs_self _).trans h) 3

/-- The time integral at the origin converges. -/
private theorem integrableOn_rpow_mul_heatKernel_zero {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    IntegrableOn (fun t : ℝ => t ^ (β - 1) * heatKernel t 0) (Ioi 0) := by
  obtain ⟨C, hC⟩ := exists_heatKernel_zero_le
  have hmeas : Measurable fun t : ℝ => t ^ (β - 1) * heatKernel t 0 :=
    (measurable_id.pow_const _).mul (Kernels.continuous_heatKernel 0).measurable
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have h : IntegrableOn (fun t : ℝ => t ^ (β - 1)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine Integrable.mono' h hmeas.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht => ?_))
    have hp : 0 ≤ t ^ (β - 1) := Real.rpow_nonneg ht.1.le _
    rw [Real.norm_of_nonneg (mul_nonneg hp (Kernels.heatKernel_nonneg ht.1.le 0))]
    exact mul_le_of_le_one_right hp (Kernels.heatKernel_le_one ht.1.le 0)
  · have h : IntegrableOn (fun t : ℝ => C * t ^ (β - 1 + -(3 / 2))) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul C
    refine Integrable.mono' h hmeas.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => ?_))
    have ht0 : 0 < t := one_pos.trans ht
    have hp : 0 ≤ t ^ (β - 1) := Real.rpow_nonneg ht0.le _
    rw [Real.norm_of_nonneg (mul_nonneg hp (Kernels.heatKernel_nonneg ht0.le 0)), Real.rpow_add ht0, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC t (le_of_lt ht)) hp

private theorem integrableOn_exp_mul_cos (t : ℝ) (x : Site) :
    IntegrableOn (fun p => Real.exp (-t * lapSymbol p) * Real.cos (momentumDot p x)) brillouinZone :=
  ((Real.continuous_exp.comp (continuous_const.mul Fourier.continuous_lapSymbol)).mul
    (Real.continuous_cos.comp (Fourier.continuous_momentumDot x))).continuousOn.integrableOn_compact Fourier.isCompact_brillouinZone

/-- The integral over the Brillouin zone of the integrand of `integrable_joint`. -/
private theorem zone_integral (β t : ℝ) (x : Site) :
    ∫ p in brillouinZone, t ^ (β - 1) * (Real.exp (-t * lapSymbol p) * Real.cos (momentumDot p x)) =
      (2 * Real.pi) ^ 3 * (t ^ (β - 1) * heatKernel t x) := by
  have hpi := Real.pi_pos
  rw [integral_const_mul, heatKernel, laplaceKernel]
  field_simp

/-- The integrand of the formula is integrable on `(0,∞) × [-π,π]³`. -/
private theorem integrable_joint {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (x : Site) :
    Integrable (fun z : ℝ × Space => z.1 ^ (β - 1) * (Real.exp (-z.1 * lapSymbol z.2) * Real.cos (momentumDot z.2 x)))
      ((volume.restrict (Ioi 0)).prod (volume.restrict brillouinZone)) := by
  have hω : Measurable lapSymbol := Fourier.continuous_lapSymbol.measurable
  have hdot (y : Site) : Measurable fun p : Space => momentumDot p y := (Fourier.continuous_momentumDot y).measurable
  have hmeas (y : Site) : Measurable fun z : ℝ × Space =>
      z.1 ^ (β - 1) * (Real.exp (-z.1 * lapSymbol z.2) * Real.cos (momentumDot z.2 y)) := by
    have := hdot y
    fun_prop
  have hpos : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), 0 < t := ae_restrict_mem measurableSet_Ioi
  have h0 : Integrable (fun z : ℝ × Space => z.1 ^ (β - 1) * (Real.exp (-z.1 * lapSymbol z.2) * Real.cos (momentumDot z.2 0)))
      ((volume.restrict (Ioi 0)).prod (volume.restrict brillouinZone)) := by
    refine (integrable_prod_iff (hmeas 0).aestronglyMeasurable).mpr
      ⟨.of_forall fun t => (integrableOn_exp_mul_cos t 0).const_mul (t ^ (β - 1)), ?_⟩
    refine ((integrableOn_rpow_mul_heatKernel_zero hβ hβ1).const_mul ((2 * Real.pi) ^ 3)).congr (hpos.mono fun t ht => ?_)
    dsimp only
    rw [← zone_integral β t 0]
    refine integral_congr_ae (.of_forall fun p => ?_)
    dsimp only
    rw [Fourier.momentumDot_zero_right, Real.cos_zero, mul_one, Real.norm_of_nonneg (by positivity)]
  refine h0.mono (hmeas x).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Fourier.momentumDot_zero_right, Real.cos_zero, mul_one, norm_mul, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)) (norm_nonneg _)

/-- The formula for one number `s > 0`. -/
private theorem time_integral {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (c : ℝ) :
    ∫ t in Ioi (0 : ℝ), t ^ (β - 1) * (Real.exp (-t * s) * c) = Real.Gamma β * ((s ^ β)⁻¹ * c) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hβ hs
  rw [one_div, Real.inv_rpow hs.le] at h
  simp_rw [← mul_assoc]
  rw [integral_mul_const, mul_comm (Real.Gamma β), ← h]
  congr 2
  funext t
  rw [neg_mul, mul_comm t s]

private theorem half_alphaExp_mem {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) : 0 < alphaExp ε / 2 ∧ alphaExp ε / 2 < 1 := by
  unfold alphaExp
  constructor <;> linarith

/-- The symbol `1/ω` of the Green function is integrable over the Brillouin zone (line 150). -/
theorem integrableOn_inv_latticeSymbol {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) :
    IntegrableOn (fun p => (latticeSymbol ε p)⁻¹) brillouinZone := by
  obtain ⟨hβ, hβ1⟩ := half_alphaExp_mem hε hε1
  have hG : Real.Gamma (alphaExp ε / 2) ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  refine ((integrable_joint hβ hβ1 0).integral_prod_right.const_mul (Real.Gamma (alphaExp ε / 2))⁻¹).congr
    (ae_lapSymbol_pos.mono fun p hp => ?_)
  dsimp only
  rw [time_integral hβ hp, inv_mul_cancel_left₀ hG, Fourier.momentumDot_zero_right, Real.cos_zero, mul_one, latticeSymbol]

end Green

open Green

/-- **The Green function as an integral over heat times** (`Phi44Eps.GreenSubordination.Stmt`, lines 150 and 972). -/
theorem greenSubordination : Phi44Eps.GreenSubordination.Stmt := by
  intro ε hε hε1 x
  obtain ⟨hβ, hβ1⟩ := half_alphaExp_mem hε hε1
  have hG : Real.Gamma (alphaExp ε / 2) ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hpi : (2 * Real.pi) ^ 3 ≠ 0 := by have := Real.pi_pos; positivity
  have hj := integrable_joint hβ hβ1 x
  have hint : IntegrableOn (fun t : ℝ => (2 * Real.pi) ^ 3 * (t ^ (alphaExp ε / 2 - 1) * heatKernel t x)) (Ioi 0) :=
    hj.integral_prod_left.congr (.of_forall fun t => zone_integral _ t x)
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hpi) _).mp hint, ?_⟩
  have hswap := integral_integral_swap
    (f := fun (t : ℝ) (p : Space) => t ^ (alphaExp ε / 2 - 1) * (Real.exp (-t * lapSymbol p) * Real.cos (momentumDot p x))) hj
  simp_rw [zone_integral] at hswap
  rw [integral_const_mul, integral_congr_ae (ae_lapSymbol_pos.mono fun p hp => time_integral hβ hp _), integral_const_mul] at hswap
  rw [greenKernel, laplaceKernel, inv_pow, inv_mul_eq_iff_eq_mul₀ hpi, mul_left_comm, hswap, inv_mul_cancel_left₀ hG]

end Phi44Eps.Proofs
