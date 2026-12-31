module

public import SigmaModel.Proofs.Field.Paths.LinearTests
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Continuity for supported tests in the identification of `FieldCutoffPaths` (L8297). -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace SigmaModel.FieldPaths

private theorem supported_norms {ρ : ℝ} (f : E2 → ℝ) (hf : AEStronglyMeasurable f volume)
    {b : ℝ} (hb : 0 ≤ b) (hbd : ∀ x, ‖f x‖ ≤ b)
    (hs : ∀ x, ρ < ‖x‖ → f x = 0) :
    let v := (volume (Metric.closedBall (0 : E2) ρ)).toReal
    let c := 1 + v
    eLpNorm f 1 volume ≤ ENNReal.ofReal (b * c) ∧
      eLpNorm f 2 volume ≤ ENNReal.ofReal (b * c) := by
  intro v c
  let U := Metric.closedBall (0 : E2) ρ
  have hV : ENNReal.ofReal v = volume U := ENNReal.ofReal_toReal measure_closedBall_lt_top.ne
  have hm (p : ℝ≥0∞) (hp : p ≠ 0) (hp' : p ≠ ∞) :
      eLpNorm f p volume ≤ ENNReal.ofReal b * ENNReal.ofReal v ^ (1 / p.toReal) := by
    calc
      _ ≤ eLpNorm (U.indicator (fun _ : E2 => b)) p volume := by
        refine eLpNorm_mono hf fun x => ?_
        by_cases hx : ‖x‖ ≤ ρ
        · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hx), Real.norm_of_nonneg hb]
          exact hbd x
        · rw [hs x (lt_of_not_ge hx), indicator_of_notMem (fun hx' =>
            hx (mem_closedBall_zero_iff.mp hx')), norm_zero]
      _ = _ := by
        rw [eLpNorm_indicator_const Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
          hp hp',
          ← ofReal_norm, Real.norm_of_nonneg hb, hV]
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have hc : v ≤ c := by dsimp [c]; linarith
  have hc₂ : √v ≤ c := by
    apply (Real.sqrt_le_iff).2
    constructor
    · dsimp [c]; positivity
    · dsimp [c]; nlinarith [sq_nonneg v]
  refine ⟨(hm 1 (by norm_num) (by norm_num)).trans ?_,
    (hm 2 (by norm_num) (by norm_num)).trans ?_⟩
  · rw [ENNReal.toReal_one, div_one, ENNReal.rpow_one, ENNReal.ofReal_mul hb]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hc)
  · rw [ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg hv (by norm_num), ← Real.sqrt_eq_rpow,
      ENNReal.ofReal_mul hb]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hc₂)

theorem tested_field_tendsto_in_measure {n : ℕ} (hn : 3 ≤ n) {h : E2 → ℝ}
    (hh : IsAnchorWeight h) {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Ω → Amb n} {W : (ℝ × E2 → ℝ) → Ω → Amb n} (hd : IsLimitData P E W)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (f : E2 → ℝ) (F : ℕ → E2 → ℝ) (hf : MemLp f 2 volume)
    (hF : ∀ l, MemLp (F l) 2 volume) (hs : ∀ x, ρ < ‖x‖ → f x = 0)
    (hS : ∀ l x, ρ < ‖x‖ → F l x = 0)
    (b : ℕ → ℝ) (hb : ∀ l, 0 < b l) (hbt : Tendsto b atTop (𝓝 0))
    (hbd : ∀ l x, ‖F l x - f x‖ ≤ b l) :
    TendstoInMeasure P (fun l => limitField E W h t (F l)) atTop (limitField E W h t f) := by
  obtain ⟨C, hC, H⟩ := FieldLimitMoments.proof n hn h hh T ρ hT hρ 1 (by norm_num)
  obtain ⟨_, _, HP⟩ := FieldPast.proof h hh T ρ hT.le hρ
  let c := 1 + (volume (Metric.closedBall (0 : E2) ρ)).toReal
  have hc : 0 < c := by dsimp [c]; positivity
  have hbnd (l : ℕ) : eLpNorm (limitField E W h t (F l) - limitField E W h t f) 2 P ≤
      ENNReal.ofReal (C * (b l * c)) := by
    let k := b l * c
    have hk : 0 < k := mul_pos (hb l) hc
    let g := k⁻¹ • (F l - f)
    have hg : MemLp g 2 volume := ((hF l).sub hf).const_smul _
    have hgs x (hx : ρ < ‖x‖) : g x = 0 := by simp [g, hS l x hx, hs x hx]
    have hgEq : k • g = F l - f := by rw [smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
    obtain ⟨h1, h2⟩ := supported_norms (F l - f) ((hF l).sub hf).aestronglyMeasurable
      (hb l).le (hbd l) (fun x hx => by simp [hS l x hx, hs x hx])
    have hp (p : ℝ≥0∞) : eLpNorm g p volume = ENNReal.ofReal k⁻¹ * eLpNorm (F l - f) p volume := by
      rw [show g = k⁻¹ • (F l - f) from rfl, eLpNorm_const_smul, ← ofReal_norm,
        Real.norm_of_nonneg (inv_nonneg.mpr hk.le)]
    have h₁ : ENNReal.ofReal k⁻¹ * ENNReal.ofReal k = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hk.le), inv_mul_cancel₀ hk.ne', ENNReal.ofReal_one]
    have hh1 : eLpNorm g 1 volume ≤ 1 := by rw [hp]; exact (mul_le_mul' le_rfl h1).trans_eq h₁
    have hh2 : eLpNorm g 2 volume ≤ ENNReal.ofReal (1 : ℝ)⁻¹ := by
      rw [hp, inv_one, ENNReal.ofReal_one]
      exact (mul_le_mul' le_rfl h2).trans_eq h₁
    have hgBound := (H Ω P E W hd g hg hgs t ht).2 1 (by norm_num) le_rfl hh1 hh2
    have hlin := limitField_add_smul hd (integrable_supported (hF l) (hS l))
      (integrable_supported hf hs) (HP _ (hF l) (hS l) t ht).1 (HP _ hf hs t ht).1 (-1)
    rw [neg_one_smul, ← sub_eq_add_neg, ← hgEq] at hlin
    have hhEq : limitField E W h t (F l) - limitField E W h t f =ᵐ[P]
        k • limitField E W h t g := by
      filter_upwards [hlin, limitField_smul hd (integrable_supported hg hgs)
        (HP _ hg hgs t ht).1 k] with o ho1 ho2
      simpa only [neg_one_smul, sub_eq_add_neg, Pi.sub_apply, Pi.smul_apply] using
        ho1.symm.trans ho2
    rw [eLpNorm_congr_ae hhEq, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hk.le]
    have hng : eLpNorm (limitField E W h t g) 2 P ≤ ENNReal.ofReal C := by
      simpa using hgBound
    exact (mul_le_mul' le_rfl hng).trans_eq (by rw [← ENNReal.ofReal_mul hk.le, mul_comm])
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hbnd
  have hC0 : Tendsto (fun l => C * (b l * c)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (hbt.mul_const c)
  simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hC0

end SigmaModel.FieldPaths
