module

public import SigmaModel.Statements.Range.Upper
public import SigmaModel.Proofs.Range.Upper.InverseUnique
public import SigmaModel.Proofs.Range.Upper.EmptySupportTools

/-! RelaxEmptySupport, P2:L312–320. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

theorem RelaxEmptySupport.proof : RelaxEmptySupport.Stmt := by
  intro ι _ _ n μ _ hgr A B F G X z hz hF hG hX h
  rcases h with rfl | rfl
  · have h0 := RelaxUpper.centred_empty hF
    have h1 : F.snd = 0 := hgr.single_valued _ (by rw [← h0]; exact hF.mem)
    have h2 : IsGradientInverse μ z F.snd 0 := by
      rw [h1]
      exact ⟨subset_closure ⟨0, (gradGraph μ).zero_mem⟩, 0, 0, fun p _ => by simp,
        (gradGraph μ).zero_mem, by simp⟩
    have h3 := RelaxUpper.inverse_unique hz hX h2
    subst h3
    refine ⟨by simp, ?_⟩
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ?_
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℂ (Fin n)) 2
      (μ.prod (Measure.count : Measure ι))] with z hz
    rw [hz]
    by_cases h : z ∈ Prod.snd ⁻¹' (B : Set ι)
    · rw [Set.indicator_of_mem h]; exact hz
    · rw [Set.indicator_of_notMem h]; rfl
  · have h0 := RelaxUpper.centred_empty hG
    have h1 : G.snd = 0 := hgr.single_valued _ (by rw [← h0]; exact hG.mem)
    exact ⟨by rw [h1, inner_zero_left], RelaxUpper.formRestrict_empty X⟩

end SigmaModel
