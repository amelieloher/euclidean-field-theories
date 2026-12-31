module

public import SigmaModel.Statements.Point.Return
public import SigmaModel.Proofs.Cost.Adjoint.FibreNorm
public import SigmaModel.Proofs.Cost.TraceLow.Conditional

/-! # PointReturnError (L7568–L7573, L8051–L8055) -/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Bg
open scoped ENNReal

namespace SigmaModel.PointReturn

/-- Conditional square norms contract higher moments under a Gibbs update. -/
theorem conditionalSquare_le {n t w : ℕ} {β : ℝ} (hn : 0 < n)
    (Q : Finset (Site t w)) (μ : Measure (Config (Site t w) n))
    (hμ : μ.bind (condUpdate β Q) = μ) {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ) (hp : 2 ≤ p) (f : Config (Site t w) n → E) (hf : Measurable f)
    (hs : ∀ η, AEStronglyMeasurable (fun q => f (glue Q q η)) (condLaw β Q η))
    (hg : AEStronglyMeasurable f μ) :
    eLpNorm (fun η => eLpNorm (fun q => f (glue Q q η)) 2 (condLaw β Q η))
      (ENNReal.ofReal p) μ ≤ eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  obtain ⟨κ, hκ, hκe⟩ := CostTraceLow.has_conditional_kernel hn β Q
  have hm := hf.comp (Bg.LawKernel.continuous_glue_joint Q).measurable
  have hnorm : Measurable fun η =>
      eLpNorm (fun q => f (glue Q q η)) 2 (condLaw β Q η) := by
    simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hs _), ← hκe]
    exact ((hm.enorm.pow_const _).lintegral_kernel_prod_right' (κ := κ)).pow_const _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0)
    ENNReal.ofReal_ne_top hnorm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hp0.le,
    ← CostAdjoint.lintegral_cond Q hn hμ _ (hf.enorm.pow_const p)]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  apply lintegral_mono
  intro η
  have := isProbabilityMeasure_condLaw hn β Q η
  change eLpNorm (fun q => f (glue Q q η)) 2 (condLaw β Q η) ^ p ≤ _
  have h := eLpNorm_le_eLpNorm_of_exponent_le
    (f := fun q => f (glue Q q η)) (μ := condLaw β Q η)
    (p := 2) (q := ENNReal.ofReal p) (by exact_mod_cast ENNReal.ofReal_le_ofReal hp)
  refine (ENNReal.rpow_le_rpow h hp0.le).trans_eq ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0)
    ENNReal.ofReal_ne_top (hs η), ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul,
    one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]

end SigmaModel.PointReturn

namespace SigmaModel

theorem PointReturnError.proof : PointReturnError.Stmt := by
  intro n R _ hn _ β p _ hp μ Q E hE hEp
  exact PointReturn.conditionalSquare_le (by omega) Q μ
    ((Bg.TorusDisintegration.proof n (by omega) β R R).2 Q) p hp E hE
    (fun η => (hE.comp (continuous_glue Q η).measurable).aestronglyMeasurable)
    hEp.aestronglyMeasurable

end SigmaModel
