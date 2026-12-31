module

public import SigmaModel.Statements.Main2
public import SigmaModel.Statements.Bg.Oper.Basic

/-!
# From the scalar weak equation to the gradient inverse (P2:L303–305, P2:L6351–6354)


-/

public section

open MeasureTheory

namespace SigmaModel.RelaxGraph

variable {ι : Type*} [MeasurableSpace ι] {n : ℕ} {μ : Measure (Config ι n)}

/-- A scalar weak solution for a form-domain input gives its shifted gradient inverse. -/
theorem inverse_of_weak_shift {v : ℝ} {F : WithLp 2 (FunL2 μ × FormL2 μ)}
    (hF : F ∈ gradGraph μ) {u : FunL2 μ} {X : FormL2 μ}
    (hu : WithLp.toLp 2 (u, X) ∈ gradGraph μ)
    (hadj : Bg.GraphAdjoint (gradGraph μ) X (F.fst - (v : ℂ) • u)) :
    IsGradientInverse μ v F.snd X := by
  refine ⟨subset_closure ⟨u, hu⟩, F.fst - (v : ℂ) • u, F.snd - (v : ℂ) • X,
    hadj, ?_, sub_add_cancel _ _⟩
  exact (gradGraph μ).sub_mem hF ((gradGraph μ).smul_mem _ hu)

end SigmaModel.RelaxGraph
