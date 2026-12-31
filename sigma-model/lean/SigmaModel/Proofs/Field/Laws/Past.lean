module

public import SigmaModel.Statements.Field.Past
public import SigmaModel.Proofs.Bg.Lattice.Heat.PlaneHeatPast

/-!
# `FieldPast` (L499–L504, L8148–L8153, L8266)



-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

private theorem eLpNorm_two_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : MemLp g 2 μ) :
    eLpNorm g 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, |g x| ^ 2 ∂μ)) := by
  rw [hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs]
  rw [Real.sqrt_eq_rpow, one_div]

private theorem eLpNorm_one_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : Integrable g μ) : eLpNorm g 1 μ = ENNReal.ofReal (∫ x, |g x| ∂μ) := by
  rw [eLpNorm_one_eq_lintegral_enorm hg.1, ← ofReal_integral_norm_eq_lintegral_enorm hg]
  simp only [Real.norm_eq_abs]

private theorem integrable_of_support {f : E2 → ℝ} {ρ : ℝ} (hf : MemLp f 2 volume)
    (hs : ∀ x, ρ < ‖x‖ → f x = 0) : Integrable f := by
  have hsub : Function.support f ⊆ Metric.closedBall 0 ρ := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact hx (hs x (not_le.mp h))
  have h1 : MemLp f 2 (volume.restrict (Metric.closedBall 0 ρ)) := hf.restrict _
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : E2) ρ)) :=
    ⟨by simpa using measure_closedBall_lt_top⟩
  have h2 : IntegrableOn f (Metric.closedBall 0 ρ) := h1.integrable (by norm_num)
  exact (integrableOn_iff_integrable_of_support_subset hsub).mp h2

/-- Weighted profiles are integrable, with first moment at most `ρ` times the mass. -/
private theorem weight_of_support {f : E2 → ℝ} {ρ : ℝ} (hf : Integrable f)
    (hs : ∀ x, ρ < ‖x‖ → f x = 0) :
    Integrable (fun x => ‖x‖ * |f x|) ∧ (∫ x, ‖x‖ * |f x|) ≤ ρ * ∫ x, |f x| := by
  have hb : ∀ x, ‖x‖ * |f x| ≤ ρ * |f x| := by
    intro x
    by_cases h : ρ < ‖x‖
    · simp [hs x h]
    · exact mul_le_mul_of_nonneg_right (not_lt.mp h) (abs_nonneg _)
  have hi : Integrable (fun x => ‖x‖ * |f x|) := by
    refine (hf.abs.const_mul ρ).mono (continuous_norm.aestronglyMeasurable.mul hf.abs.1) ?_
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact (hb x).trans (le_abs_self _)
  refine ⟨hi, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hi (hf.abs.const_mul ρ) hb

private theorem anchorWeight_memLp {h : E2 → ℝ} (hh : IsAnchorWeight h) (p : ℝ≥0∞) :
    MemLp h p volume := by
  have hc : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E2) 1) fun x hx => by
      rw [mem_closedBall_zero_iff]
      by_contra hn
      exact hx (hh.support x (not_le.mp hn))
  exact hh.smooth.continuous.memLp_of_hasCompactSupport hc

theorem FieldPast.proof : FieldPast.Stmt := by
  intro h hh T ρ hT hρ
  obtain ⟨C, hC, H⟩ := Bg.PlaneHeatPast.proof T hT
  have hhi : Integrable h := memLp_one_iff_integrable.mp (anchorWeight_memLp hh 1)
  obtain ⟨hhw, -⟩ := weight_of_support hhi hh.support
  set A : ℝ := ∫ x, ‖x‖ * |h x| with hA
  have hA0 : 0 ≤ A := integral_nonneg fun x => by positivity
  refine ⟨C * (1 + ρ + A), by positivity, ?_⟩
  intro f hf hs t ht
  have hfi : Integrable f := integrable_of_support hf hs
  obtain ⟨hfw, hfm⟩ := weight_of_support hfi hs
  set N : ℝ := ∫ x, |f x| with hN
  have hN0 : 0 ≤ N := integral_nonneg fun x => abs_nonneg _
  have hmom : Integrable (fun x => ‖x‖ * (|f x| + |h x|)) :=
    (hfw.add hhw).congr (ae_of_all _ fun x => (mul_add _ _ _).symm)
  have hM : (∫ x, (1 + ‖x‖) * |f x|) + A * N ≤ (1 + ρ + A) * N := by
    have : (∫ x, (1 + ‖x‖) * |f x|) = N + ∫ x, ‖x‖ * |f x| := by
      simp only [add_mul, one_mul]
      exact integral_add hfi.abs hfw
    rw [this]
    nlinarith
  obtain ⟨h1, h2, h3⟩ := H f h hfi hhi hf (anchorWeight_memLp hh 2) hh.integral ((1 + ρ + A) * N)
    (by positivity) hmom hM t ht.1 ht.2
  refine ⟨h1, ?_, ?_⟩
  · intro v hv
    obtain ⟨g1, g2, g3, g4⟩ := h2 v hv
    refine ⟨g1, g2, g3, ?_⟩
    have hv0 : 0 ≤ v := zero_le_one.trans hv
    rw [eLpNorm_one_eq g1, eLpNorm_two_eq g2, eLpNorm_one_eq hfi,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul hv0,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (Real.sqrt_nonneg _)
        (integral_nonneg fun x => abs_nonneg _))
        (mul_nonneg hv0 (Real.sqrt_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ C * ((1 + ρ + A) * N) := g4
      _ = _ := by ring
  · intro d hd htd
    have hd1 : MemLp (limitKernel h (t + d) f) 2 (volume : Measure (ℝ × E2)) :=
      (H f h hfi hhi hf (anchorWeight_memLp hh 2) hh.integral ((1 + ρ + A) * N)
        (by positivity) hmom hM (t + d) (add_nonneg ht.1 hd) htd).1
    have hdiff := hd1.sub h1
    have hf2 := eLpNorm_two_eq hf
    rw [eLpNorm_two_eq hdiff, hf2, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact h3 d hd htd

end SigmaModel
