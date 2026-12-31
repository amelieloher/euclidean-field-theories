module

public import SigmaModel.Proofs.Bg.Oper.Powers.KernelPowers
public import SigmaModel.Proofs.Bg.Oper.Kernels.Adjoint

/-! # Weighted pullbacks of row kernels
Lift an endpoint to the full strip, with a bounded measurable weight (L6225–L6232). -/

public section

open MeasureTheory

namespace SigmaModel.MassOneTrace

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}

open Bg

private theorem weighted_memLp {r : Y → X} (hr : MeasurePreserving r ν μ)
    {W : Y → ℂ} (hW : Measurable W) {C : ℝ} (hC : ∀ y, ‖W y‖ ≤ C)
    (f : OperatorL2 μ) : MemLp (fun y => W y * f (r y)) 2 ν := by
  have hf := (Lp.memLp f).comp_measurePreserving hr
  exact hf.of_le_mul (hW.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _))

omit [MeasurableSpace Z] in
/-- A bounded measurable weight times a measure-preserving pullback acts continuously on L². -/
theorem exists_weightedPullback {r : Y → X} (hr : MeasurePreserving r ν μ)
    {W : Y → ℂ} (hW : Measurable W) {C : ℝ} (hC : ∀ y, ‖W y‖ ≤ C) :
    ∃ L : OperatorL2 μ →L[ℂ] OperatorL2 ν,
      ∀ f : OperatorL2 μ, L f =ᵐ[ν] fun y => W y * f (r y) := by
  let F (f : OperatorL2 μ) := (weighted_memLp hr hW hC f).toLp _
  have hF (f : OperatorL2 μ) : F f =ᵐ[ν] fun y => W y * f (r y) :=
    (weighted_memLp hr hW hC f).coeFn_toLp
  let L : OperatorL2 μ →ₗ[ℂ] OperatorL2 ν :=
    { toFun := F
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [hF (f + g), hF f, hF g, Lp.coeFn_add (F f) (F g),
          hr.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add f g)] with y h1 h2 h3 h4 h5
        rw [h1, h4]
        change W y * (f + g) (r y) = F f y + F g y
        rw [h2, h3]
        rw [show (f + g) (r y) = f (r y) + g (r y) from h5, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [hF (c • f), hF f, Lp.coeFn_smul c (F f),
          hr.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f)] with y h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply] at *
        rw [h1, h3, h2]
        rw [show (c • f) (r y) = c * f (r y) from h4]
        change _ = c * (W y * f (r y))
        ring }
  refine ⟨L.mkContinuous C ?_, hF⟩
  intro f
  have hnorm : ‖Lp.compMeasurePreserving r hr f‖ = ‖f‖ :=
    Lp.norm_compMeasurePreserving f hr
  change ‖F f‖ ≤ C * ‖f‖
  rw [← hnorm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hF f, Lp.coeFn_compMeasurePreserving f hr] with y h1 h2
  rw [h1, h2, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

/-- Pulling back the output of a represented kernel composes its first coordinate. -/
theorem pullback_kernel {r : Y → X} (hr : MeasurePreserving r ν μ)
    {W : Y → ℂ} {L : OperatorL2 μ →L[ℂ] OperatorL2 ν}
    (hL : ∀ f : OperatorL2 μ, L f =ᵐ[ν] fun y => W y * f (r y))
    {k : X × Z → ℂ} {A : OperatorL2 ρ →L[ℂ] OperatorL2 μ}
    (hA : RepresentsKernel μ ρ k A) :
    RepresentsKernel ν ρ (fun p => W p.1 * k (r p.1, p.2)) (L ∘L A) := by
  intro f
  filter_upwards [hL (A f), hr.quasiMeasurePreserving.tendsto_ae.eventually (hA f)]
    with y h1 h2
  refine ⟨?_, ?_⟩
  · simpa only [mul_assoc] using h2.1.const_mul (W y)
  · change L (A f) y = _
    rw [h1, h2.2, ← integral_const_mul]
    simp only [mul_assoc]

end SigmaModel.MassOneTrace
