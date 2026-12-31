module

public import SigmaModel.Defs.Gradient
public import SigmaModel.Statements.Bg.Oper.Spectrum

/-!
# u.model.semigroup

The literal graphHeat is the semigroup of L217–L226 and L243–L249.
Used by t.point/iii and its monotonicity argument (L476–L482, L7856–L7869),
p.range.heat (L7448–L7462) and the heat identification for t.field (L490–L493).
Reality of the semigroup gives the real part in `corrHarmonic` its meaning (t.point, L462).
Use the graph certificate from u.model.closable and the calculus in b.spec.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

universe u

/-- Identification with the bounded calculus of the closed form, including the weak
unit-resolvent equation. Use Bg.SpectrumCalculus and Bg.SpectrumCfc.
-/
def ModelHeatCalculus.Stmt : Prop :=
  ∀ {ι : Type u} [MeasurableSpace ι] {n : ℕ} (μ : Measure (Config ι n)),
    Bg.Spectrum.IsClosedGraph (gradGraph μ) →
      ∃ P, Bg.Spectrum.IsFormCalculus (gradGraph μ) P ∧
        graphResolvent (gradGraph μ) = P (Bg.Spectrum.resolventSymbol 1) ∧
        ∀ t : ℝ, heat μ t = Bg.Spectrum.heat P t

/-- Strong continuity, semigroup law, positive self-adjoint contraction and preservation
of constants. Monotonicity on diagonal pairings serves t.point/iii.
Use Bg.SpectrumHeatSemigroup. -/
def ModelHeatSemigroup.Stmt : Prop :=
  ∀ {ι : Type u} [MeasurableSpace ι] {n : ℕ} (μ : Measure (Config ι n)) [IsFiniteMeasure μ],
    Bg.Spectrum.IsClosedGraph (gradGraph μ) →
      (∀ f, Continuous fun t : ℝ => heat μ t f) ∧
      heat μ 0 = 1 ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → heat μ (s + t) = heat μ s * heat μ t) ∧
      (∀ t : ℝ, (heat μ t).IsPositive ∧ IsSelfAdjoint (heat μ t) ∧ ‖heat μ t‖ ≤ 1) ∧
      (∀ f : FunL2 μ, Antitone fun t : ℝ => (inner ℂ f (heat μ t f)).re) ∧
      ∀ t : ℝ, ∀ f : FunL2 μ, (f =ᵐ[μ] fun _ => (1 : ℂ)) → heat μ t f = f

/-- The domain and value of the right strong derivative are precisely the graph of
minus D*D. Necessity follows by testing the derivative against the resolvent range.
Use Bg.SpectrumInitialDerivative for sufficiency. -/
def ModelHeatGenerator.Stmt : Prop :=
  ∀ {ι : Type u} [MeasurableSpace ι] {n : ℕ} (μ : Measure (Config ι n)),
    Bg.Spectrum.IsClosedGraph (gradGraph μ) →
    ∀ f h : FunL2 μ, HasDerivWithinAt (fun t : ℝ => heat μ t f) (-h) (Set.Ici 0) 0 ↔
      Bg.Spectrum.IsGenerator (gradGraph μ) f h

/-- u.model.semigroup (L462). Heat preserves real functions. So the real part in `corrHarmonic` drops
nothing, also for two different sites of the plane. The graph is invariant under complex conjugation, hence
so are the resolvent and its continuous functions. -/
def ModelHeatReal.Stmt : Prop :=
  ∀ {ι : Type u} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {n : ℕ}
    (μ : Measure (Config ι n)) [IsFiniteMeasure μ],
    Bg.Spectrum.IsClosedGraph (gradGraph μ) → ∀ (t : ℝ) (f : FunL2 μ),
      (∀ᵐ q ∂μ, (f q).im = 0) → ∀ᵐ q ∂μ, (heat μ t f q).im = 0

end SigmaModel
