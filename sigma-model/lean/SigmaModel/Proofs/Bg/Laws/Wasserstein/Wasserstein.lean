module

public import SigmaModel.Proofs.Bg.Laws.Wasserstein.CouplingGlue

/-!
# The Wasserstein triangle inequality

Proves `Wasserstein.Stmt` for the triangle steps at L8278 and L8299–L8304.
The glued measure yields a witness by the distance triangle inequality and Minkowski.
Taking the two infima gives the inequality for the Wasserstein distance.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Bg

/-- The root mean square distance on a common measure space satisfies the triangle inequality. -/
theorem Wasserstein.rms_edist_triangle {Ω X : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace X]
    {P : Measure Ω} {f g h : Ω → X}
    (hfg : AEMeasurable (fun o => edist (f o) (g o)) P)
    (hgh : AEMeasurable (fun o => edist (g o) (h o)) P) :
    (∫⁻ o, edist (f o) (h o) ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤
      (∫⁻ o, edist (f o) (g o) ^ 2 ∂P) ^ (1 / 2 : ℝ) +
        (∫⁻ o, edist (g o) (h o) ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
  calc
    (∫⁻ o, edist (f o) (h o) ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤
        (∫⁻ o, (edist (f o) (g o) + edist (g o) (h o)) ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
      refine ENNReal.rpow_le_rpow (lintegral_mono fun o => ?_) (by norm_num)
      exact pow_le_pow_left' (edist_triangle _ _ _) 2
    _ ≤ _ := by
      simpa only [Pi.add_apply, ENNReal.rpow_two] using
        ENNReal.lintegral_Lp_add_le hfg hgh (p := 2) (by norm_num)

private theorem triangle_witness {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [StandardBorelSpace X]
    {μ ν ξ : Measure X} [IsProbabilityMeasure ν]
    {π σ : Measure (X × X)} (hπ : IsCoupling μ ν π) (hσ : IsCoupling ν ξ σ) :
    ∃ γ : Measure (X × X), IsCoupling μ ξ γ ∧ couplingRms γ ≤ couplingRms π + couplingRms σ := by
  obtain ⟨γ, hγ₁, hγ₂⟩ := CouplingGlue.proof X X X μ ν ξ π σ hπ hσ
  refine ⟨γ.map (fun p => (p.1, p.2.2)), CouplingGlue.endpoints hπ hσ hγ₁ hγ₂, ?_⟩
  have hcost : Measurable fun p : X × X => edist p.1 p.2 ^ 2 :=
    measurable_edist.pow_const 2
  have h₁ : couplingRms π = (∫⁻ p, edist p.1 p.2.1 ^ 2 ∂γ) ^ (1 / 2 : ℝ) := by
    rw [couplingRms, ← hγ₁, lintegral_map hcost (by fun_prop)]
  have h₂ : couplingRms σ = (∫⁻ p, edist p.2.1 p.2.2 ^ 2 ∂γ) ^ (1 / 2 : ℝ) := by
    rw [couplingRms, ← hγ₂, lintegral_map hcost measurable_snd]
  rw [couplingRms, lintegral_map hcost (by fun_prop), h₁, h₂]
  exact Wasserstein.rms_edist_triangle
    ((measurable_fst.edist (measurable_fst.comp measurable_snd)).aemeasurable)
    ((measurable_edist.comp measurable_snd).aemeasurable)

theorem Wasserstein.proof : Wasserstein.Stmt := by
  intro X _ _ _ _ _ μ ν ξ _ _ _
  refine ⟨?_, fun _ _ hπ hσ => triangle_witness hπ hσ⟩
  simp only [wasserstein2, iInf_subtype']
  rw [ENNReal.iInf_add]
  refine le_iInf fun π => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun σ => ?_
  obtain ⟨γ, hγ, hcost⟩ := triangle_witness π.2 σ.2
  exact iInf_le_of_le ⟨γ, hγ⟩ hcost

end SigmaModel.Bg
