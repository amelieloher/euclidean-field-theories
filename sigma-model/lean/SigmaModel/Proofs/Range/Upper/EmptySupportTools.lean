module

public import SigmaModel.Statements.Main2

/-! Empty supports for centred functions and form masks, P2:L312–320.
-/

public section

open MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace SigmaModel.RelaxUpper

variable {ι : Type*} [MeasurableSpace ι] {n : ℕ} {μ : Measure (Config ι n)}

/-- A centred function supported on the empty set vanishes. -/
theorem centred_empty [IsProbabilityMeasure μ] {p : WithLp 2 (FunL2 μ × FormL2 μ)}
    (h : IsCentredOn μ ∅ p) : p.fst = 0 := by
  obtain ⟨F, -, hF⟩ := h.supported
  rcases isEmpty_or_nonempty (Config ι n) with h0 | ⟨⟨q₀⟩⟩
  · exact absurd (IsProbabilityMeasure.ne_zero μ)
      (by simpa using Measure.eq_zero_of_isEmpty μ)
  have h1 : p.fst =ᵐ[μ] fun _ => F ((∅ : Finset ι).restrict q₀) := by
    filter_upwards [hF] with q hq
    rw [hq]
    congr 1
    funext x
    exact absurd x.2 (Finset.notMem_empty _)
  have h2 := h.centred
  rw [integral_congr_ae h1] at h2
  simp only [integral_const, probReal_univ, one_smul] at h2
  rw [h2] at h1
  apply Lp.ext
  exact h1.trans (Lp.coeFn_zero _ _ _).symm

theorem formRestrict_empty [MeasurableSingletonClass ι] (X : FormL2 μ) : formRestrict ∅ X = 0 := by
  apply Lp.ext
  refine (MemLp.coeFn_toLp _).trans ?_
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  exact Filter.Eventually.of_forall fun z => by simp

end SigmaModel.RelaxUpper
