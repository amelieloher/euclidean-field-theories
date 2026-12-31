module

import KPZ.Proofs.Sec11.LimitMaximum.Anchor
public import KPZ.Statements.Sec10.Stationary
public import KPZ.Statements.Sec11.Limit
import KPZ.Proofs.Sec11.Units.Rescale
import KPZ.Proofs.Sec11.Units.Distribution
import KPZ.Proofs.Sec11.Units.Estimates
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.Pullback.Laws

/-! The weighted stationary moment passes to the limit through finite spatial maxima. -/

public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal Topology

namespace KPZ.Units

variable {η : Mollifier} {Cw : ℝ}

private def heightWeight (f : Height) (x : Plane) : ℝ :=
  |f x| / (1 + ‖x‖) ^ (9 / 10 : ℝ)

private theorem heightWeight_nonneg (f : Height) (x : Plane) : 0 ≤ heightWeight f x := by
  unfold heightWeight
  positivity

private theorem continuous_heightWeight (x : Plane) : Continuous (fun f => heightWeight f x) :=
  ((continuous_eval_const x).abs.div_const _)

private theorem continuous_heightWeight_space (f : Height) : Continuous (heightWeight f) := by
  unfold heightWeight
  have hc : Continuous (fun x : Plane => (1 + ‖x‖) ^ (9 / 10 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num)).comp (continuous_const.add continuous_norm)
  exact f.continuous.abs.div hc fun _ => by positivity

private def partialWeight (f : Height) : ℕ → ℝ
  | 0 => 0
  | n + 1 => max (partialWeight f n) (heightWeight f (denseSeq Plane n))

private theorem partialWeight_nonneg (f : Height) (n : ℕ) : 0 ≤ partialWeight f n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact (heightWeight_nonneg f _).trans (le_max_right _ _)

private theorem partialWeight_mono (f : Height) : Monotone (partialWeight f) :=
  monotone_nat_of_le_succ (fun _ => le_max_left _ _)

private theorem partialWeight_continuous (n : ℕ) : Continuous (fun f => partialWeight f n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ih.max (continuous_heightWeight _)

private theorem partialWeight_le (f : Height) (n : ℕ) :
    ENNReal.ofReal (partialWeight f n) ≤ weightedHeight f := by
  induction n with
  | zero => simp only [partialWeight, ENNReal.ofReal_zero, zero_le]
  | succ n ih =>
    rw [partialWeight, ENNReal.ofReal_max, max_le_iff]
    exact ⟨ih, le_iSup (fun x => ENNReal.ofReal (heightWeight f x)) (denseSeq Plane n)⟩

private theorem weight_moment_eq (f : Height) {p : ℝ} (hp : 0 < p) :
    weightedHeight f ^ p = ⨆ n, ENNReal.ofReal (partialWeight f n ^ p) := by
  have he (n : ℕ) : ENNReal.ofReal (partialWeight f n ^ p) =
      (ENNReal.ofReal (partialWeight f n)) ^ p :=
    (ENNReal.ofReal_rpow_of_nonneg (partialWeight_nonneg f n) hp.le).symm
  apply le_antisymm
  · rw [← ENNReal.le_rpow_inv_iff hp]
    refine iSup_le fun x => (denseRange_denseSeq Plane).induction_on x ?_ ?_
    · exact isClosed_le (ENNReal.continuous_ofReal.comp (continuous_heightWeight_space f)) continuous_const
    · intro n
      rw [ENNReal.le_rpow_inv_iff hp]
      refine le_iSup_of_le (n + 1) ?_
      rw [he]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_max_right _ _)) hp.le
  · refine iSup_le fun n => ?_
    rw [he]
    exact ENNReal.rpow_le_rpow (partialWeight_le f n) hp.le

private theorem prelimit_height_bound (hstat : StationaryHeightBounds.Stmt) (hw : 1 ≤ Cw)
    (p : ℝ) (hp : 1 ≤ p) :
    ∃ K C : ℝ, 0 < C ∧
      ∀ (B : StationaryScale η Cw), 2 ≤ B.T → K * B.radius η ≤ B.side.toReal →
        (∫⁻ ω, weightedHeight (B.heightSlice 0 ω) ^ p ∂B.P) ≤ ENNReal.ofReal (C ^ p) := by
  obtain ⟨K, _, hK⟩ := hstat η Cw hw
  obtain ⟨C, hC, hC'⟩ := hK p hp
  refine ⟨K, C, hC, ?_⟩
  intro B hT hside
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  let R := B.radius η
  let A := B.size η B.T
  have hR : 0 < R := radius_pos B.toKernelScale (by linarith)
  have hA : 0 < A := size_pos B.toKernelScale B.T
  let H₀ := fun ω => center B.side (B.H 0 ω)
  have hl : 0 < B.side := lt_of_lt_of_le (by norm_num) B.side_ge
  have hmeas : Measurable H₀ :=
    (Foundations.StationaryProof.measurable_center hl B.side_lt).comp (B.stationary.measurable 0)
  have hInd := Foundations.Pullback.past_indep B.white (B.stationary.past 0)
  have hb := (hC' B.side B.side_ge B.side_lt B.Ωp B.Pp B.ξp B.whiteP B.Ω B.P B.ξ B.white
    B.d B.v B.window B.μ B.stationaryMeasure H₀ hmeas (B.heightLaw 0) hInd 0).1 B.T hT hside
  let X : B.Ω → ℝ≥0∞ := fun ω => ⨆ x : Plane, ENNReal.ofReal
    (|smoothedHeight 1 (H₀ ω) x - smoothedHeight 1 (H₀ ω) 0| /
      (1 + ‖x - 0‖ / R) ^ (9 / 10 : ℝ))
  have hX : MemLp X (ENNReal.ofReal p) B.P := hb.1
  have hxnorm : eLpNorm X (ENNReal.ofReal p) B.P ≤ ENNReal.ofReal (C * A) := hb.2
  have hpwr := lintegral_rpow_le_of_eLpNorm_le hp₀ hX.aestronglyMeasurable hxnorm
  simp only [enorm_eq_self] at hpwr
  have he : ∀ᵐ ω ∂B.P, weightedHeight (B.heightSlice 0 ω) ≤ ENNReal.ofReal A⁻¹ * X ω := by
    filter_upwards [KPZ.stationaryScale_heightSlice_apply_ae B 0, B.stationary.normalised] with ω hω
      hzero
    have hH₀ : H₀ ω = B.H 0 ω := by simp [H₀, center, hzero]
    refine iSup_le fun x => ?_
    have hw' := le_iSup (fun y : Plane => ENNReal.ofReal
      (|smoothedHeight 1 (H₀ ω) y - smoothedHeight 1 (H₀ ω) 0| /
        (1 + ‖y - 0‖ / R) ^ (9 / 10 : ℝ))) (R • x)
    refine le_trans ?_ (mul_le_mul_right hw' _)
    change ENNReal.ofReal (|B.heightSlice 0 ω x| / (1 + ‖x‖) ^ (9 / 10 : ℝ)) ≤ _
    rw [hω x, mul_zero, mul_zero, sub_zero, abs_div, abs_of_pos hA, hH₀,
      sub_zero, norm_smul, Real.norm_of_nonneg hR.le, mul_div_cancel_left₀ _ hR.ne',
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hA.le)]
    apply le_of_eq
    congr 1
    ring
  calc
    _ ≤ ∫⁻ ω, (ENNReal.ofReal A⁻¹ * X ω) ^ p ∂B.P :=
      lintegral_mono_ae (he.mono fun _ hh => ENNReal.rpow_le_rpow hh hp₀.le)
    _ ≤ _ := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le]
      rw [lintegral_const_mul'' _ (hX.aemeasurable.pow_const _)]
      refine (mul_le_mul_right hpwr _).trans_eq ?_
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hA.le),
        ← ENNReal.ofReal_rpow_of_nonneg hC.le hp₀.le]
      congr 2
      rw [mul_comm C A, inv_mul_cancel_left₀ hA.ne']

theorem stationary_limit_moments (hstat : StationaryHeightBounds.Stmt) (hw : 1 ≤ Cw) :
    ∃ Cm : ℝ → ℝ,
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Z : Ω → Landscape × LimitHeight) (S : ℕ → StationaryScale η Cw), StrongLimitAlong P Z S →
        ∀ p : ℝ, 1 ≤ p →
          (∫⁻ ω, weightedHeight (fun x => (Z ω).2 (0, x)) ^ p ∂P) ≤ ENNReal.ofReal (Cm p) := by
  classical
  have h (p : ℝ) (hp : 1 ≤ p) := prelimit_height_bound (η := η) hstat hw p hp
  let Cm : ℝ → ℝ := fun p => if hp : 1 ≤ p then ((h p hp).choose_spec.choose) ^ p else 0
  refine ⟨Cm, ?_⟩
  intro Ω _ P _ Z S hS p hp
  let K := (h p hp).choose
  let C := (h p hp).choose_spec.choose
  have hC := (h p hp).choose_spec.choose_spec
  have hp₀ := zero_lt_one.trans_le hp
  let F := fun ω => limitHeightSlice (Z ω).2 0
  have hd : TendstoInDistribution (fun n => (S n).heightSlice 0) atTop F (fun n => (S n).P) P :=
    (hS.2.2 0 1 Fin.elim0 (fun _ => 0)).continuous_comp
      (g := fun w : (Fin 0 → KernelSlice) × (Fin 1 → Height) => w.2 0)
      ((continuous_apply 0).comp continuous_snd)
  have hbound : ∀ᶠ n in atTop,
      (∫⁻ ω, weightedHeight ((S n).heightSlice 0 ω) ^ p ∂(S n).P) ≤ ENNReal.ofReal (C ^ p) := by
    filter_upwards [hS.1.1.eventually_ge_atTop 2, hS.1.2.eventually_ge_atTop K] with n hn hside
    exact hC.2 (S n) hn ((le_div_iff₀ (radius_pos (η := η) (S n).toKernelScale (by linarith))).mp hside)
  change (∫⁻ ω, weightedHeight (F ω) ^ p ∂P) ≤ _
  simp only [Cm, dite_eq_left hp]
  change _ ≤ ENNReal.ofReal (C ^ p)
  simp_rw [weight_moment_eq _ hp₀]
  let f (n : ℕ) (ω : Ω) := ENNReal.ofReal (partialWeight (F ω) n ^ p)
  have hf (n : ℕ) : AEMeasurable (f n) P :=
    ((Real.continuous_rpow_const hp₀.le).comp
      (partialWeight_continuous n)).measurable.ennreal_ofReal.comp_aemeasurable hd.aemeasurable_limit
  have hm : ∀ᵐ ω ∂P, Monotone fun n => f n ω := ae_of_all _ fun ω _ _ hnm =>
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (partialWeight_nonneg _ _) (partialWeight_mono _ hnm) hp₀.le)
  change (∫⁻ ω, ⨆ n, f n ω ∂P) ≤ _
  rw [lintegral_iSup' hf hm]
  refine iSup_le fun n => ?_
  exact distribution_lintegral_bound hd
    ((Real.continuous_rpow_const hp₀.le).comp (partialWeight_continuous n))
    (fun f => Real.rpow_nonneg (partialWeight_nonneg f n) _)
    (hbound.mono fun j hj => (lintegral_mono fun ω => by
      simp only [Function.comp_def]
      rw [← ENNReal.ofReal_rpow_of_nonneg (partialWeight_nonneg ((S j).heightSlice 0 ω) n) hp₀.le]
      exact ENNReal.rpow_le_rpow (partialWeight_le _ n) hp₀.le).trans hj)

end KPZ.Units
