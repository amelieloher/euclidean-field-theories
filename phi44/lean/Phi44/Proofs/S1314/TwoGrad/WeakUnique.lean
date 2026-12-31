module

public import Phi44.Defs.S12.WeakCalculus
public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S12.OneForm.Cutoff
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Uniqueness of weak gradients under Gibbs laws

The local distributional tests determine each weak derivative.
This is used for zero rows outside a spatial support and for
translation of the test gradient in Step 2.
-/

open Filter MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs.TwoGrad

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private theorem gibbs_locallyIntegrable {H : (X → ℝ) → ℝ} (hH : Continuous H)
    (hD : HasGibbsDensity H) {f : (X → ℝ) → ℂ} (hf : MemLp f 2 (gibbsLaw H)) :
    LocallyIntegrable f volume := by
  refine locallyIntegrable_iff.mpr fun K hK => ?_
  have hi : MemLp (K.indicator f) 2 (gibbsLaw H) := hf.indicator hK.measurableSet
  have hc : HasCompactSupport (K.indicator f) := HasCompactSupport.intro hK (by
    intro x hx
    exact Set.indicator_of_notMem hx _)
  have hL := OneForm.gibbsMemLpCompact hH hD hi hc
  have hmeasure : IsFiniteMeasure ((volume : Measure (X → ℝ)).restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have hLp := hL.restrict K
  have hI := hLp.integrable (by norm_num)
  exact hI.congr ((ae_restrict_mem hK.measurableSet).mono fun x hx => Set.indicator_of_mem hx _)

/-- Two weak gradients of the same function agree almost everywhere in
each component. -/
public theorem weakGrad_unique_gibbs {H : (X → ℝ) → ℝ} (hH : Continuous H)
    (hD : HasGibbsDensity H) {f : (X → ℝ) → ℂ} {G U : (X → ℝ) → X → ℂ}
    (hG : IsWeakGrad (gibbsLaw H) f G) (hU : IsWeakGrad (gibbsLaw H) f U) (x : X) :
    (fun φ => G φ x) =ᵐ[gibbsLaw H] fun φ => U φ x := by
  have vG := gibbs_locallyIntegrable hH hD (hG.2.1 x)
  have vU := gibbs_locallyIntegrable hH hD (hU.2.1 x)
  have he : (fun φ => G φ x) =ᵐ[(volume : Measure (X → ℝ))] fun φ => U φ x := by
    apply ae_eq_of_integral_contDiff_smul_eq vG vU
    intro ψ hs hc
    have e₁ := (hG.2.2 ψ hs hc x).2.2
    have e₂ := (hU.2.2 ψ hs hc x).2.2
    have he := neg_injective (e₁.symm.trans e₂)
    simpa only [Complex.real_smul, mul_comm] using he
  have hμ : gibbsLaw H ≪ (volume : Measure (X → ℝ)) := tilted_absolutelyContinuous _ _
  exact hμ.ae_le he

end Phi44.Proofs.TwoGrad
