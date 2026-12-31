module

public import Phi44.Proofs.P1.Couple.CenteredGrid
public import Phi44.Proofs.P1.Couple.SingularGrid
import Phi44.Proofs.S1011.Cov.MomentumGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! The tested Fourier weight (paper line 177) and its grid upper limit (line 3352). -/

namespace Phi44.Proofs

open Filter MeasureTheory Set
open scoped Topology ENNReal

private theorem centered_mem_zone {N : ℕ} [NeZero N] (j : TorusSite N) :
    torusMomentumBZ j ∈ brillouinZone := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hlo (i : Fin 4) : -(N : ℝ) ≤ ((j i).valMinAbs : ℝ) * 2 := by
    exact_mod_cast (j i).valMinAbs_mem_Ioc.1.le
  have hhi (i : Fin 4) : ((j i).valMinAbs : ℝ) * 2 ≤ N := by
    exact_mod_cast (j i).valMinAbs_mem_Ioc.2
  constructor
  · intro i
    change -Real.pi ≤ 2 * Real.pi * ((j i).valMinAbs : ℝ) / N
    exact (le_div_iff₀ hn).2 (by nlinarith only [mul_le_mul_of_nonneg_left (hlo i) Real.pi_pos.le])
  · intro i
    change 2 * Real.pi * ((j i).valMinAbs : ℝ) / N ≤ Real.pi
    exact (div_le_iff₀ hn).2 (by nlinarith only [mul_le_mul_of_nonneg_left (hhi i) Real.pi_pos.le])

private theorem latticeSymbol_eq_omega (p : Fin 4 → ℝ) :
    latticeSymbol p = omegaSymbol p := by
  simp only [latticeSymbol, omegaSymbol, Finset.mul_sum]

private theorem continuous_latticeFourier (v : Site →₀ ℝ) :
    Continuous (latticeFourier v) := by
  unfold latticeFourier Finsupp.sum momentumDot
  fun_prop

private theorem norm_latticeFourier_le (v : Site →₀ ℝ) (p : Fin 4 → ℝ) :
    ‖latticeFourier v p‖ ≤ v.sum (fun _ a => |a|) := by
  unfold latticeFourier Finsupp.sum
  refine (norm_sum_le _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro x _
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, zero_mul,
    mul_zero, sub_self, neg_zero, Real.exp_zero, mul_one]

/-- The nonnegative spectral weight in the coupling estimate. -/
@[expose] public noncomputable def coupling_testWeight (g : ℝ) (v : Site →₀ ℝ)
    (p : Fin 4 → ℝ) : ℝ :=
  ‖latticeFourier v p‖ ^ 2 / latticeSymbol p *
    ((g⁻¹ + Real.log (2 + (euclidNorm p)⁻¹)) ^ 2)⁻¹

private theorem weight_nonneg (g : ℝ) (v : Site →₀ ℝ) (p : Fin 4 → ℝ) :
    0 ≤ coupling_testWeight g v p := by
  have hω : 0 ≤ latticeSymbol p :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (Real.cos_le_one _))
  unfold coupling_testWeight
  positivity

private theorem weight_le {g : ℝ} (hg : 0 < g) (v : Site →₀ ℝ) (p : Fin 4 → ℝ) :
    coupling_testWeight g v p ≤ (v.sum (fun _ a => |a|) ^ 2 * g ^ 2) * (latticeSymbol p)⁻¹ := by
  have hω : 0 ≤ latticeSymbol p :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (Real.cos_le_one _))
  have hr : 0 ≤ euclidNorm p := Real.sqrt_nonneg _
  have hl : 0 ≤ Real.log (2 + (euclidNorm p)⁻¹) :=
    Real.log_nonneg (by linarith only [inv_nonneg.mpr hr])
  have hg' : 0 < g⁻¹ := inv_pos.mpr hg
  have hden := pow_le_pow_left₀ hg'.le (le_add_of_nonneg_right hl) 2
  have hinv := inv_anti₀ (sq_pos_of_pos hg') hden
  rw [inv_pow, inv_inv] at hinv
  unfold coupling_testWeight
  rw [div_eq_mul_inv]
  calc
    _ ≤ (v.sum (fun _ a => |a|) ^ 2 * (latticeSymbol p)⁻¹) * g ^ 2 :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (norm_latticeFourier_le v p) 2) (inv_nonneg.mpr hω))
        hinv (by positivity) (by positivity)
    _ = _ := by ring

/-- The coupling weight is integrable under integrability of the inverse symbol. -/
public theorem coupling_testWeight_integrable_of_inverse {g : ℝ} (hg : 0 < g) (v : Site →₀ ℝ)
    (hω : IntegrableOn (fun p => (latticeSymbol p)⁻¹) brillouinZone) :
    IntegrableOn (coupling_testWeight g v) brillouinZone := by
  have hsym : Continuous latticeSymbol := by unfold latticeSymbol; fun_prop
  have hn : Continuous euclidNorm :=
    (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).sqrt
  have hm : Measurable (coupling_testWeight g v) :=
    (((continuous_latticeFourier v).norm.measurable.pow_const 2).div hsym.measurable).mul
      ((measurable_const.add (Real.measurable_log.comp
        (measurable_const.add hn.measurable.inv))).pow_const 2).inv
  exact (hω.const_mul _).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun p => by rw [Real.norm_of_nonneg (weight_nonneg g v p)]; exact weight_le hg v p)

private theorem weight_continuousOn (g : ℝ) (hg : 0 < g) (v : Site →₀ ℝ) :
    ContinuousOn (coupling_testWeight g v) (brillouinZone \ {0}) := by
  have hsym : Continuous latticeSymbol := by unfold latticeSymbol; fun_prop
  have hn : Continuous euclidNorm :=
    (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).sqrt
  intro p hp
  have hr : 0 < euclidNorm p := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (show p ≠ 0 from hp.2)
    apply Real.sqrt_pos.mpr
    exact (sq_pos_of_ne_zero hi).trans_le
      (Finset.single_le_sum (fun k _ => sq_nonneg (p k)) (Finset.mem_univ i))
  have hω : 0 < latticeSymbol p := by
    rw [latticeSymbol_eq_omega]
    exact (show 0 < (4 / Real.pi ^ 2) * euclidNorm p ^ 2 by positivity).trans_le
      (covariance_dispersion_lower hp.1)
  have hb : 0 < 2 + (euclidNorm p)⁻¹ := by positivity
  have hl : 0 ≤ Real.log (2 + (euclidNorm p)⁻¹) :=
    Real.log_nonneg (by linarith only [inv_nonneg.mpr hr.le])
  have hden : 0 < g⁻¹ + Real.log (2 + (euclidNorm p)⁻¹) := by positivity
  unfold coupling_testWeight
  exact ((((continuous_latticeFourier v).continuousAt.norm.pow 2).div hsym.continuousAt hω.ne').mul
    ((continuousAt_const.add ((continuousAt_const.add (hn.continuousAt.inv₀ hr.ne')).log hb.ne')).pow 2
      |>.inv₀ (pow_ne_zero _ hden.ne'))).continuousWithinAt

/-- The singular Riemann sum at line 3352 has the required upper limit
for the exact Fourier weight of Theorem C. -/
public theorem coupling_testWeight_grid_upper
    {N : ℕ → ℕ} [∀ m, NeZero (N m)] (hN : Tendsto N atTop atTop)
    (he : ∀ᶠ m in atTop, Even (N m)) {g : ℝ} (hg : 0 < g) (v : Site →₀ ℝ)
    (hω : IntegrableOn (fun p => (latticeSymbol p)⁻¹) brillouinZone) :
    ∀ ε > 0, ∀ᶠ m in atTop,
      (N m : ℝ)⁻¹ ^ 4 * (∑ j : TorusSite (N m), coupling_testWeight g v (torusMomentumBZ j)) ≤
        (2 * Real.pi)⁻¹ ^ 4 * (∫ p in brillouinZone, coupling_testWeight g v p) + ε := by
  let A := v.sum (fun _ a => |a|) ^ 2 * g ^ 2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine coupling_singular_grid_upper hN (coupling_centered_grid_tendsto hN he)
    (K := A * (4 / Real.pi ^ 2)⁻¹) (by positivity)
    (weight_continuousOn g hg v) (coupling_testWeight_integrable_of_inverse hg v hω) (fun m j => ?_)
    (fun p _ => weight_nonneg g v p)
  let p := torusMomentumBZ j
  refine ⟨weight_nonneg g v p, (weight_le hg v p).trans ?_⟩
  have heq : euclidNorm p = momNorm j := rfl
  have hlo := covariance_dispersion_lower (centered_mem_zone j)
  rw [← latticeSymbol_eq_omega, heq] at hlo
  by_cases hz : momNorm j = 0
  · have hzero : latticeSymbol p = 0 := by
      have hh := covariance_dispersion_upper p
      rw [← latticeSymbol_eq_omega, heq, hz, zero_pow (by decide : 2 ≠ 0)] at hh
      exact le_antisymm hh (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (Real.cos_le_one _)))
    rw [hzero, inv_zero, mul_zero, hz, zero_pow (by decide : 2 ≠ 0), inv_zero, mul_zero]
  · have hpos : 0 < (4 / Real.pi ^ 2) * momNorm j ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_ne_zero hz)
    have h := mul_le_mul_of_nonneg_left (inv_anti₀ hpos hlo) hA
    rw [mul_inv, ← mul_assoc] at h
    exact h

end Phi44.Proofs
