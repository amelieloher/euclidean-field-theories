module

public import SigmaModel.Statements.Bg.Laws.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# b.compact.laws

Users t.mass/limit, u.s1415.compact, u.s16.sides and x.s1415.planelimit at
L243–L246, L308–L319, L6582–L6585 and L7295–L7308. Compactness and metrizability
are Mathlib instances; subsequences follow from `CompactSpace.tendsto_subseq`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace SigmaModel.Bg

/-- Local continuous tests characterize weak convergence. In L6582 the translates,
rotations and reflections are continuous on the product, so invariance passes by
`ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous` and uniqueness of limits.
The index set includes the plane, a cylinder or a finite torus. -/
def CompactLaws.Stmt : Prop :=
  ∀ (ι : Type*) [Countable ι] (n : ℕ) (J : Type*) (l : Filter J)
    (μs : J → ProbabilityMeasure (Config ι n)) (μ : ProbabilityMeasure (Config ι n)),
    Tendsto μs l (𝓝 μ) ↔
      ∀ I : Finset ι, ∀ f : C(Config I n, ℝ),
        Tendsto (fun j => ∫ q, f (I.restrict q) ∂(μs j : Measure (Config ι n))) l
          (𝓝 (∫ q, f (I.restrict q) ∂(μ : Measure (Config ι n))))

/-- Consistent finite marginals extend uniquely. Consistency at L7307 follows by
restriction of the torus laws and continuity of each finite restriction in the limit.
A positive spin dimension supplies a fixed spin for extending finite configurations. -/
def ConsistentLaws.Stmt : Prop :=
  ∀ (ι : Type*) [Countable ι] (n : ℕ), 0 < n →
    ∀ (m : (I : Finset ι) → ProbabilityMeasure (Config I n)),
      IsProjectiveMeasureFamily (α := fun _ : ι => Sph n) (fun I => (m I : Measure (Config I n))) →
      ∃! μ : ProbabilityMeasure (Config ι n),
        IsProjectiveLimit (μ : Measure (Config ι n)) (fun I => (m I : Measure (Config I n)))

end SigmaModel.Bg
