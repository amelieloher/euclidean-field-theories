module

public import SigmaModel.Statements.Drift.Microscopic
public import SigmaModel.Statements.Drift.MeanDirection
import SigmaModel.Proofs.Drift.MicroscopicDensity.Laplace
import SigmaModel.Proofs.Drift.MicroscopicDensity.Moments
import SigmaModel.Proofs.Bg.Complex.Laplace.LaplaceLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # DriftMicroscopicDensity, L2499–L2525 -/

public section

open MeasureTheory Filter Asymptotics
open scoped Topology

namespace SigmaModel

noncomputable section

open DriftMicroDensity

variable {s d : ℕ} [NeZero s]

private def localizedPartition (s d : ℕ) [NeZero s] (δ t : ℝ) : ℝ :=
  ∫ q : Config (Site s s) (d + 1), localWeight (height δ) t (fun x => (q x : Amb (d + 1)))
    ∂productUnif (Site s s) (d + 1)

private theorem localized_chart (hMean : DriftMeanDirection.Stmt) (hd : 1 ≤ d) (hs : 3 ≤ s) :
    ∃ a : ℝ, 0 < a ∧ ∀ (δ t : ℝ), δ ≤ 1 / 2 → 0 < t →
      localizedPartition s d δ t =
        a * ((Real.sqrt t) ^ Module.finrank ℝ (Free s d)) *
          fluctuation (s := s) (d := d) δ t := by
  obtain ⟨a, ha, h⟩ := hMean d s hd hs
  refine ⟨a, ha, fun δ t hδ ht => ?_⟩
  let f := localWeight (s := s) (n := d + 1) (height δ) t
  obtain ⟨_, hEq⟩ := h f (measurable_localWeight _ _) ⟨1, localWeight_bound _ ht⟩
    (fun g q => localWeight_rotate _ _ g _) (fun q hq =>
      localWeight_hemisphere (Real.sqrt_nonneg _) t _ hq)
  change localizedPartition s d δ t = a * _ at hEq
  rw [hEq]
  let g (z : Free s d) :=
    open Classical in if ∀ x, ‖driftMeanGauge z x‖ < 1 then
      f (fun x => driftChart (driftMeanGauge z x)) * driftMeanChartWeight (driftMeanGauge z)
    else 0
  have hg : (∫ z, g (Real.sqrt t • z)) = fluctuation (s := s) (d := d) δ t :=
    integral_congr_ae (ae_of_all _ (scaled_localWeight (hδ.trans_lt (by norm_num)) ht))
  rw [Measure.integral_comp_smul_of_nonneg (volume : Measure (Free s d)) g (Real.sqrt t)
    (hR := Real.sqrt_nonneg t)] at hg
  have hp : 0 < Real.sqrt t ^ Module.finrank ℝ (Free s d) :=
    pow_pos (Real.sqrt_pos.2 ht) _
  change (Real.sqrt t ^ Module.finrank ℝ (Free s d))⁻¹ * (∫ z, g z) = _ at hg
  rw [inv_mul_eq_div, div_eq_iff hp.ne'] at hg
  change a * (∫ z, g z) = _
  rw [hg]
  ring

private theorem normalized_tail {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (m : ℕ)
    {f g : ℝ → ℝ} (h : ∀ t, 0 < t → |f t - g t| ≤ Real.exp (-(ε / t))) :
    (fun t => (f t - g t) / (C * Real.sqrt t ^ m)) =O[𝓝[>] 0] fun t => t ^ 3 := by
  have htail : (fun t : ℝ => Real.exp (-(ε / t))) =O[𝓝[>] 0] fun t => t ^ (m + 3) := by
    have hE := (isLittleO_exp_neg_mul_rpow_atTop hε (-(↑(m + 3) : ℝ))).isBigO
    refine (hE.comp_tendsto tendsto_inv_nhdsGT_zero).congr' ?_ ?_
    · filter_upwards with t
      simp only [Function.comp_apply, div_eq_mul_inv, neg_mul]
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [Function.comp_apply, Real.rpow_neg (inv_nonneg.mpr ht.le),
        Real.inv_rpow ht.le, inv_inv, Real.rpow_natCast]
  obtain ⟨K, hK, htail⟩ := htail.exists_pos
  refine IsBigO.of_bound (K / C) ?_
  filter_upwards [htail.bound, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with
    t he (ht : 0 < t ∧ t < 1)
  have hp := pow_pos (Real.sqrt_pos.2 ht.1) m
  have he' : Real.exp (-(ε / t)) ≤ K * t ^ (m + 3) := by
    simpa only [Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (pow_nonneg ht.1.le _)] using he
  have hroot : t ≤ Real.sqrt t := by
    have hsqrt : Real.sqrt t ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht.2.le
    nlinarith [Real.sq_sqrt ht.1.le,
      mul_nonneg (Real.sqrt_nonneg t) (sub_nonneg.mpr hsqrt)]
  rw [norm_div, Real.norm_of_nonneg (mul_nonneg hC.le hp.le),
    Real.norm_of_nonneg (pow_nonneg ht.1.le _), Real.norm_eq_abs,
    div_le_iff₀ (mul_pos hC hp)]
  calc
    |f t - g t| ≤ K * t ^ (m + 3) := (h t ht.1).trans he'
    _ ≤ K * (Real.sqrt t ^ m * t ^ 3) := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1.le hroot m) (pow_nonneg ht.1.le 3))
        hK.le
    _ = K / C * t ^ 3 * (C * Real.sqrt t ^ m) := by field_simp

private theorem partition_expansion (hMean : DriftMeanDirection.Stmt) (hd : 1 ≤ d) (hs : 3 ≤ s) :
    ∃ c : ℝ, DriftExpansion (fun t => Real.log (partitionFn t⁻¹ s s (d + 1)))
      (d * ((s : ℝ) ^ 2 - 1) / 2) c (driftMicroA d s) (driftMicroB d s) := by
  obtain ⟨δ, hδ, hδ', hfluc⟩ := fluctuation_expansion (s := s) (d := d)
  obtain ⟨a, ha, hloc⟩ := localized_chart hMean hd hs
  let F (t : ℝ) := partitionFn t⁻¹ s s (d + 1)
  let G := localizedPartition s d δ
  let m := Module.finrank ℝ (Free s d)
  let C := a * chartMass s d 1
  let D (t : ℝ) := C * Real.sqrt t ^ m
  let A := driftMicroA d s
  let B := ∫ z, (driftMicroL₂ z + (driftMicroL₁ z) ^ 2 / 2) ∂driftMicroscopicGaussian d s
  have hC : 0 < C := mul_pos ha (chartMass_pos one_pos)
  have hD {t : ℝ} (ht : 0 < t) : 0 < D t := mul_pos hC (pow_pos (Real.sqrt_pos.2 ht) _)
  obtain ⟨ε, hε, htail⟩ := localization_error (s := s) (n := d + 1)
    (a := height δ) (by
      unfold height
      exact (Real.sqrt_lt_sqrt (y := (1 : ℝ)) (by linarith) (by linarith)).trans_eq
        Real.sqrt_one) (by omega)
  have hrem := normalized_tail hC hε m (f := F) (g := G) htail
  have hnorm : (fun t => F t / D t - (1 + t * A + t ^ 2 * B)) =O[𝓝[>] 0] fun t => t ^ 3 := by
    refine (hrem.add (hfluc.const_mul_left (chartMass s d (1 : ℝ))⁻¹)).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hm := (chartMass_pos (s := s) (d := d) one_pos).ne'
    show (F t - G t) / D t + (chartMass s d 1)⁻¹ *
      (fluctuation (s := s) (d := d) δ t - chartMass s d 1 * (1 + t * A + t ^ 2 * B)) = _
    rw [show G t = _ from hloc δ t hδ' ht]
    dsimp only [D, C, m]
    field_simp [ha.ne', hm, (Real.sqrt_pos.2 ht).ne']
    ring
  obtain ⟨hpos, hlog⟩ := Bg.LaplaceLog.proof (fun t => F t / D t) 1 A B one_pos hnorm
  refine ⟨Real.log C, ?_⟩
  unfold DriftExpansion
  refine hlog.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, hpos] with t (ht : 0 < t) hp
  have hlogF : Real.log (F t) = Real.log (D t) + Real.log (F t / D t) := by
    conv_lhs =>
      rw [show F t = D t * (F t / D t) by field_simp [(hD ht).ne']]
    rw [Real.log_mul (hD ht).ne' hp.ne']
  have hlogD : Real.log (D t) = Real.log C + (m : ℝ) * (Real.log t / 2) := by
    dsimp only [D]
    rw [Real.log_mul hC.ne' (pow_pos (Real.sqrt_pos.2 ht) _).ne', Real.log_pow,
      Real.log_sqrt ht.le]
  have hb : driftMicroB d s = B - A ^ 2 / 2 := microscopic_variance
  have hm : (m : ℝ) = d * ((s : ℝ) ^ 2 - 1) := chart_finrank
  simp only [Real.log_one, div_one, zero_add]
  rw [show partitionFn t⁻¹ s s (d + 1) = F t from rfl, hlogF, hlogD, hm, hb]
  ring

theorem DriftMicroscopicDensity.proof_of (hMean : DriftMeanDirection.Stmt) :
    DriftMicroscopicDensity.Stmt := by
  intro d s _ hd hs
  exact ⟨first_integrable, second_integrable, first_centered_integrable,
    partition_expansion hMean hd hs⟩

end

end SigmaModel
