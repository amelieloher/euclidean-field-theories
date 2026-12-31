module

public import SigmaModel.Defs.Compact.Tests
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# The derivative of the normalisation on the annulus 1/2 ≤ ‖v‖ ≤ 1
General facts about `Compact.hat` used for `DelSampleMollification.Stmt`.
-/

@[expose] public section

namespace SigmaModel.DelSampleMollification

open Compact
open scoped RealInnerProductSpace

variable {n : ℕ}

theorem contDiffAt_hat_of_ne {v : Amb n} (hv : v ≠ 0) {k : ℕ∞} :
    ContDiffAt ℝ k (hat : Amb n → Amb n) v :=
  ((contDiffAt_id.norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id

theorem norm_hat_of_ne {v : Amb n} (hv : v ≠ 0) : ‖hat v‖ = 1 := by
  rw [hat, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem norm_hat_sub_self {v : Amb n} (hv : v ≠ 0) (h1 : ‖v‖ ≤ 1) :
    ‖hat v - v‖ = 1 - ‖v‖ := by
  have h : v = ‖v‖ • hat v := by
    rw [hat, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  have e : hat v - v = (1-‖v‖) • hat v := by rw [sub_smul, one_smul, ← h]
  rw [e, norm_smul, norm_hat_of_ne hv, Real.norm_of_nonneg (by linarith), mul_one]

/-- The derivative of the normalisation. -/
noncomputable def hatDeriv (v : Amb n) : Amb n →L[ℝ] Amb n :=
  ‖v‖⁻¹ • (ContinuousLinearMap.id ℝ (Amb n) - (innerSL ℝ (hat v)).smulRight (hat v))

theorem hatDeriv_apply (v h : Amb n) :
    hatDeriv v h = ‖v‖⁻¹ • (h - ⟪hat v, h⟫ • hat v) := by
  simp [hatDeriv]

theorem hasFDerivAt_hat {v : Amb n} (hv : v ≠ 0) :
    HasFDerivAt (hat : Amb n → Amb n) (hatDeriv v) v := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have d1 : HasFDerivAt (fun w : Amb n => Real.sqrt (‖w‖^2))
      ((1/(2*Real.sqrt (‖v‖^2))) • (2 • innerSL ℝ v)) v :=
    (hasStrictFDerivAt_norm_sq v).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
  have d2 : HasFDerivAt (fun w : Amb n => ‖w‖) (‖v‖⁻¹ • innerSL ℝ v) v := by
    have e : (fun w : Amb n => Real.sqrt (‖w‖^2)) = fun w => ‖w‖ := by
      funext w; exact Real.sqrt_sq (norm_nonneg w)
    rw [e, Real.sqrt_sq (norm_nonneg v)] at d1
    refine d1.congr_fderiv ?_
    ext h
    simp only [smul_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    field_simp
  have d3 := ((hasDerivAt_inv hn).comp_hasFDerivAt v d2).smul (hasFDerivAt_id v)
  refine d3.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun h => ?_
  rw [hatDeriv_apply]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    Function.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, id_eq,
    hat, inner_smul_left, conj_trivial]
  module

theorem norm_hatDeriv_apply_le {v : Amb n} (hv : 1/2 ≤ ‖v‖) (h : Amb n) :
    ‖hatDeriv v h‖ ≤ 2*‖h‖ := by
  have hv0 : v ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hv)
  have hu : ‖hat v‖ = 1 := norm_hat_of_ne hv0
  have hp : ‖h - ⟪hat v, h⟫ • hat v‖ ≤ ‖h‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_sub_sq_real, norm_smul, hu, inner_smul_right, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_comm h]
    nlinarith [sq_nonneg ⟪hat v, h⟫]
  have hi : ‖v‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  rw [hatDeriv_apply, norm_smul, norm_inv, norm_norm]
  exact mul_le_mul hi hp (norm_nonneg _) zero_le_two

theorem norm_hatDeriv_apply_sub_le {v : Amb n} (hv : 1/2 ≤ ‖v‖) (h1 : ‖v‖ ≤ 1) (h : Amb n) :
    ‖hatDeriv v h - h‖ ≤ 2*(1-‖v‖)*‖h‖ + 4*|⟪v, h⟫| := by
  have hv0 : v ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hv)
  have hn : 0 < ‖v‖ := by linarith
  have hu : ‖hat v‖ = 1 := norm_hat_of_ne hv0
  have hi : ‖v‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hn two_pos]
    linarith
  have hi1 : 1 ≤ ‖v‖⁻¹ := (one_le_inv₀ hn).mpr h1
  have hi2 : ‖v‖⁻¹-1 ≤ 2*(1-‖v‖) := by
    have e : ‖v‖⁻¹-1 = ‖v‖⁻¹*(1-‖v‖) := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hi (by linarith)
  have e : hatDeriv v h - h = (‖v‖⁻¹-1) • h - (‖v‖⁻¹*(‖v‖⁻¹*⟪v, h⟫)) • hat v := by
    have ei : ⟪hat v, h⟫ = ‖v‖⁻¹*⟪v, h⟫ := by
      rw [hat, inner_smul_left, conj_trivial]
    rw [hatDeriv_apply, ei]
    module
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right hi2 (norm_nonneg _)
  · rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖v‖⁻¹), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    nlinarith [inv_nonneg.mpr hn.le]

/-- The derivative of the normalisation is Lipschitz on the annulus. -/
theorem exists_lipschitzOnWith_fderiv_hat (n : ℕ) :
    ∃ K : NNReal, LipschitzOnWith K (fderiv ℝ (hat : Amb n → Amb n))
      {v | 1/2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1} := by
  have hc : IsCompact {v : Amb n | 1/2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1} := by
    refine (isCompact_closedBall (0 : Amb n) 1).of_isClosed_subset ?_ fun v hv => ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · simpa using hv.2
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc fun v hv => ?_
  have hv0 : v ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hv.1)
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ (hat : Amb n → Amb n)) v :=
    (contDiffAt_hat_of_ne hv0 (k := 2)).fderiv_right (by norm_num)
  obtain ⟨K, t, ht, hK⟩ := h2.exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩

end SigmaModel.DelSampleMollification
