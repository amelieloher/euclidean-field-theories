module

public import KPZ.Statements.Sec05.Field
public import KPZ.Statements.Foundations.Equation
public import KPZ.Statements.Foundations.FlowLaw
public import KPZ.Statements.Foundations.Kernel
public import KPZ.Statements.Foundations.Stationary
import KPZ.Proofs.Foundations.Flow.Uniqueness

/-! Proposition 5.1, the flow and stationary law at fixed parameters. -/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ

theorem fieldAtFixedParameters_partFlow_of (h1 : Foundations.FlowSolves.partExistence.Stmt) :
    FieldAtFixedParameters.partFlow.Stmt := by
  intro η d v l hd hv hdl hl Ω _ P _ ξ hξ s h hh hperiod hindep
  exact ⟨h1 η d v l hd hv hdl hl Ω P ξ hξ s h hh hperiod hindep,
    Foundations.flowSolves_partUniqueness η d v l hd hv hdl hl Ω P ξ s h⟩

theorem fieldAtFixedParameters_partLaw_of (h5 : Foundations.StationaryLaw.Stmt)
    (h6 : Foundations.StationaryInvariance.Stmt) :
    FieldAtFixedParameters.partLaw.Stmt := by
  intro η d v l hd hv hdl hl
  exact ⟨h5 η d v l hd hv hdl hl, fun μ hμ => (h6 η d v l hd hv hdl hl μ hμ).2⟩

theorem fieldAtFixedParameters_partMoments_of (h7 : Foundations.StationaryMoments.Stmt) :
    FieldAtFixedParameters.partMoments.Stmt := by
  intro η d l hd hdl hl p j hp hj
  dsimp only
  have bound (V : ℝ) := h7 η d l hd hdl hl j p V hp
  have singleOrder (μ : Measure Height) :
      (∫⁻ h : Height, ENNReal.ofReal (Real.exp (p * osc h)) +
        (⨆ x, ‖iteratedFDeriv ℝ j h x‖ₑ) ^ p ∂μ) ≤
      ∫⁻ h : Height, ENNReal.ofReal (Real.exp (p * osc h)) +
        ∑ i ∈ Finset.Icc 1 j, (⨆ x, ‖iteratedFDeriv ℝ i h x‖ₑ) ^ p ∂μ := by
    refine lintegral_mono fun h => add_le_add_right ?_ _
    exact Finset.single_le_sum (f := fun i => (⨆ x, ‖iteratedFDeriv ℝ i h x‖ₑ) ^ p)
      (fun _ _ => zero_le) (Finset.mem_Icc.mpr ⟨hj, le_rfl⟩)
  constructor
  · intro v hv μ hμ
    obtain ⟨C, hC⟩ := bound v
    obtain ⟨hsmooth, hsum⟩ := hC v hv.le le_rfl μ hμ
    exact ⟨hsmooth, ((singleOrder μ).trans hsum).trans_lt ENNReal.ofReal_lt_top⟩
  · obtain ⟨C, hC⟩ := bound 1
    exact ⟨C, fun v hv hv1 μ hμ => (singleOrder μ).trans (hC v hv.le hv1 μ hμ).2⟩

end KPZ
