module

public import SigmaModel.Statements.Point.RangeHeat
public import SigmaModel.Proofs.Model.Heat.Semigroup
public import SigmaModel.Proofs.Bg.Oper.Heat.HeatDerivatives
public import SigmaModel.Proofs.Bg.Oper.HeatTime.HeatTime

/-! RangeDissipation, L7451 and L7468: integrate the scalar spectral energy. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

open Bg

theorem RangeDissipation.proof : RangeDissipation.Stmt := by
  classical
  intro ι _ n μ f hG
  obtain ⟨P, hP, _, hheat⟩ := ModelHeatCalculus.proof μ hG
  have hs (s : ℝ) (hs : 0 < s) := SpectrumSmoothing.proof _ _ _ P hP s f hs
  have hex (s : ℝ) (h : 0 < s) : ∃ d : FormL2 μ,
      WithLp.toLp 2 (heat μ s f, d) ∈ gradGraph μ ∧
      ‖d‖ ^ 2 = RCLike.re ⟪f, P (fun r => (r : ℂ) * Spectrum.heatSymbol (2*s) r) f⟫_ℂ := by
    obtain ⟨d, hd, _, he, _⟩ := hs s h
    exact ⟨d, by rw [hheat]; exact hd, he⟩
  let D (s : ℝ) : FormL2 μ := if h : 0 < s then (hex s h).choose else 0
  have hD (s : ℝ) (h : 0 < s) := (hex s h).choose_spec
  have heq (s : ℝ) (h : s ∈ Set.Ioi (0 : ℝ)) :
      ‖D s‖ ^ 2 = RCLike.re ⟪f, P (fun r => (r : ℂ) * Spectrum.heatSymbol (2*s) r) f⟫_ℂ := by
    rw [show D s = (hex s h).choose from dite_eq_left h]
    exact (hD s h).2
  obtain ⟨hi, hb⟩ := SpectrumEnergyIntegral.proof _ _ _ P hP f
  have hae' : (fun s : ℝ => ‖D s‖ ^ 2) =ᵐ[volume.restrict (Set.Ioi 0)]
      (fun s => RCLike.re ⟪f, P (fun r => (r : ℂ) * Spectrum.heatSymbol (2*s) r) f⟫_ℂ) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall heq)
  refine ⟨D, fun s h => ?_, hi.congr hae'.symm, ?_⟩
  · rw [show D s = (hex s h).choose from dite_eq_left h]
    exact (hD s h).1
  · rw [integral_congr_ae hae']
    exact hb

end SigmaModel
