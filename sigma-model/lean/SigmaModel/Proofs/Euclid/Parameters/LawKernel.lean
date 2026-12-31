module

public import SigmaModel.Statements.Euclid.Parameters
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Measurability of the Gibbs law (P2:L2491). -/

public section

open MeasureTheory

namespace SigmaModel

theorem EuclidLawKernel.proof : EuclidLawKernel.Stmt := by
  intro ι κ _ _ _ _ d γ b U W hb hW
  have hcont : Continuous (fun p : U × EuclidCoords ι d => W p.1 p.2) :=
    hW.1.2.1.continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd)
      (fun p => ⟨p.1.property, Set.mem_univ _⟩)
  have he : Measurable (fun p : U × EuclidCoords ι d => Real.exp (-b * W p.1 p.2)) :=
    (Real.continuous_exp.comp (continuous_const.mul hcont)).measurable
  have hZ : Measurable (fun θ : U => euclidPartition b (W θ)) :=
    (he.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [euclidLaw, Measure.smul_apply, withDensity_apply _ hs, smul_eq_mul]
  exact (hZ.inv.ennreal_ofReal).mul
    (he.ennreal_ofReal.lintegral_prod_right' (ν := volume.restrict s))

end SigmaModel
