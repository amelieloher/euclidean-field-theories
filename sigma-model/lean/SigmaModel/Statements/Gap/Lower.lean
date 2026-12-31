module

public import SigmaModel.Statements.Range.Gap

/-! # t.gap.lower/higher, t.gap.lower/three, t.gap.lower, P2:L6236–6331. -/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- Torus smooth-cylinder bound, P2:L6246–6264. -/
def GapTorusHigher.Stmt : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ a : ℝ, 0 < a →
    ∃ C β₀ : ℝ, 0 < C ∧ 0 < β₀ ∧ ∀ β ≥ β₀,
      ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R], a*rBeta n β ≤ R →
      ∀ (F : LocalFun (Site R R) n)
        (p : WithLp 2 (FunL2 (torusLaw β R R n) × FormL2 (torusLaw β R R n))),
        p.fst =ᵐ[torusLaw β R R n] F.val →
        p.snd =ᵐ[(torusLaw β R R n).prod Measure.count] (fun z => F.grad z.1 z.2) →
        varL2 (torusLaw β R R n) p.fst ≤ C*tBeta n β*‖p.snd‖^2

/-- Torus smooth-cylinder bound at three components, P2:L6266–6328. -/
def GapTorusThree.Stmt : Prop :=
  ∀ a : ℝ, 0 < a →
    ∃ C β₀ : ℝ, 0 < C ∧ 0 < β₀ ∧ ∀ β ≥ β₀,
      ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R], a*rBeta 3 β ≤ R →
      ∀ (F : LocalFun (Site R R) 3)
        (p : WithLp 2 (FunL2 (torusLaw β R R 3) × FormL2 (torusLaw β R R 3))),
        p.fst =ᵐ[torusLaw β R R 3] F.val →
        p.snd =ᵐ[(torusLaw β R R 3).prod Measure.count] (fun z => F.grad z.1 z.2) →
        varL2 (torusLaw β R R 3) p.fst ≤ C*tBeta 3 β*‖p.snd‖^2

/-- Pass the uniform torus inequality to the plane on smooth cylinder pairs.
P2:L6330. For a fixed beta only eventual torus sides are needed. -/
def RelaxGapPlane.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (β K : ℝ), 0 < β → 0 ≤ K → ∀ R₀ : ℕ,
    (∀ (R : ℕ) [NeZero R], 3 ≤ R → R₀ ≤ R →
      ∀ (F : LocalFun (Site R R) n)
        (p : WithLp 2 (FunL2 (torusLaw β R R n) × FormL2 (torusLaw β R R n))),
        p.fst =ᵐ[torusLaw β R R n] F.val →
        p.snd =ᵐ[(torusLaw β R R n).prod Measure.count] (fun z => F.grad z.1 z.2) →
        varL2 (torusLaw β R R n) p.fst ≤ K*‖p.snd‖^2) →
    ∀ (μ : Measure (Config (Site 0 0) n)) [IsProbabilityMeasure μ], IsPlaneLimit β μ →
      ∀ (F : LocalFun (Site 0 0) n) (p : WithLp 2 (FunL2 μ × FormL2 μ)),
        p.fst =ᵐ[μ] F.val →
        p.snd =ᵐ[μ.prod Measure.count] (fun z => F.grad z.1 z.2) →
        varL2 μ p.fst ≤ K*‖p.snd‖^2

/-- P2:L6236–6241, L6330, the full form-domain estimate. -/
def GapLower.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : ℝ, 0 < a →
    ∃ C β₀ : ℝ, 0 < C ∧ 0 < β₀ ∧ ∀ β ≥ β₀,
      ∀ (R : ℕ) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ],
        IsModelLaw n a β R μ →
        ∀ p ∈ gradGraph μ, varL2 μ p.fst ≤ C*tBeta n β*‖p.snd‖^2

end SigmaModel
