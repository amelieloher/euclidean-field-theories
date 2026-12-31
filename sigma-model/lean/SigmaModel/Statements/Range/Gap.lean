module

public import SigmaModel.Statements.Main2

/-!
# t.gap.lower, t.gap (P2:L6236–6241, L6328–6331, L6341–6347)

The input from Section 11 is the smooth local inequality. Closure and the
infimum argument are separate; in particular the plane uses the same graph.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- t.gap.lower, P2:L6236–6241 and L6330, on smooth cylinder pairs.
The plane inequality for these tests is included in the input from Section 11. -/
def RelaxGapLower.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : ℝ, 0 < a →
    ∃ C β₀ : ℝ, 0 < C ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (R : ℕ) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ],
      IsModelLaw n a β R μ →
      ∀ (F : LocalFun (Site R R) n) (p : WithLp 2 (FunL2 μ × FormL2 μ)),
        p.fst =ᵐ[μ] F.val →
        p.snd =ᵐ[μ.prod Measure.count] (fun z => F.grad z.1 z.2) →
        varL2 μ p.fst ≤ C * tBeta n β * ‖p.snd‖ ^ 2

/-- P2:L6330, closure of the smooth inequality. The smooth pairs form a
linear space (use the union of the two finite supports for addition).
Variance is continuous on L² of a probability law. -/
def RelaxGapClosure.Stmt : Prop :=
  ∀ {ι : Type} [MeasurableSpace ι] {n : ℕ}
    (μ : Measure (Config ι n)) [IsProbabilityMeasure μ] (K : ℝ), 0 ≤ K →
    (∀ (F : LocalFun ι n) (p : WithLp 2 (FunL2 μ × FormL2 μ)),
      p.fst =ᵐ[μ] F.val →
      p.snd =ᵐ[μ.prod Measure.count] (fun z => F.grad z.1 z.2) →
      varL2 μ p.fst ≤ K * ‖p.snd‖ ^ 2) →
    ∀ p ∈ gradGraph μ, varL2 μ p.fst ≤ K * ‖p.snd‖ ^ 2

end SigmaModel
