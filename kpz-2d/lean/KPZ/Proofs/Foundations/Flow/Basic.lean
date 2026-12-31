module

public import KPZ.Statements.Foundations.Kernel
public import KPZ.Statements.Foundations.Adapted
import KPZ.Proofs.Foundations.Flow.Basic.Adapted
import KPZ.Proofs.Foundations.Flow.Basic.Composition

/-!
# Basic properties of the Feynman–Kac flow

The cell kernel gives the simultaneous height identities, comparison and
semigroup law in Section 8.2 and Step 1 of the proof of Proposition 5.1.
Joint measurability and adaptedness use the jointly measurable noise and
its regional series.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace KPZ.Foundations

open FlowProof

/-- The Feynman–Kac flow is measurable and adapted, preserves order, and composes in time. -/
theorem flowBasic_of (h1 : KernelBound.Stmt) (h2 : JointTime.Stmt) : FlowBasic.Stmt := by
  intro η d v l hd hv hdl hlt Ω _ P _ ξ hξ s t hst
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hm := hξ.measurable_uncurry
  refine ⟨measurable_flow_at h2 hd hv hdl hm hst, adapted_flow h2 hd hv hdl hξ, ?_⟩
  rcases hst.eq_or_lt with rfl | hst
  · have hid (a : Height) (ω : Ω) : flow η d v ξ s s a ω = a := flow_diagonal ξ s a ω
    refine ⟨Eventually.of_forall ?_, fun y => Eventually.of_forall ?_,
      fun r _ => Eventually.of_forall ?_, fun h => (lt_irrefl _ h).elim⟩
    · intro ω a ha
      simp only [hid]
      exact ⟨ha, fun _ => True.intro, fun _ _ _ hle => hle⟩
    · intro ω a _
      simp only [hid, evolve, lt_irrefl, ite_false]
    · intro ω a _
      rw [hid]
  · obtain ⟨K⟩ := kernel_version (η := η) h1 hd hv hdl hlt hξ hst
    have hlog := ae_flow_log hd hv hl hlt hm hst K
    have hexp := ae_flow_exp hd hv hl hlt hm hst K
    refine ⟨ae_flow_order hd hv hl hlt hm hst K, ?_, ?_, ?_⟩
    · intro y
      filter_upwards [hlog, ae_evolve_formula hd hv hl hlt hm hst K y] with ω hflow hevolve a ha
      exact (hflow a ha y).trans (hevolve a ha).symm
    · intro r htr
      rcases htr.eq_or_lt with rfl | htr
      · exact Eventually.of_forall fun ω a _ => flow_diagonal ξ t (flow η d v ξ s t a ω) ω
      · exact flow_comp_positive h1 hd hv hdl hlt hξ hst htr K
    · intro _
      refine ⟨K.kernel, K.measurable, K.pointwise, ?_⟩
      filter_upwards [K.regular, hexp] with ω hK he
      exact ⟨hK.1, hK.2, he⟩

end KPZ.Foundations
