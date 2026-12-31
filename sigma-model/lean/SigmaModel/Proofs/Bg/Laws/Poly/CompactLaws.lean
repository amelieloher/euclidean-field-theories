module

public import SigmaModel.Statements.Bg.Laws.CompactLaws

/-!
# Weak convergence on the spin product

Finite continuous tests recover the weak topology used in Paper 1, L243–L246,
L308–L319, L6582–L6585 and L7295–L7308.
-/

public section

open MeasureTheory Filter Topology
open scoped Topology

namespace SigmaModel.Bg

private noncomputable def finiteMarginals {ι : Type*} {n : ℕ}
    (μ : ProbabilityMeasure (Config ι n)) (I : Finset ι) :
    ProbabilityMeasure (Config I n) :=
  μ.map I.restrict

private theorem finiteMarginals_embedding {ι : Type*} [Countable ι] (n : ℕ) :
    IsEmbedding (finiteMarginals (ι := ι) (n := n)) := by
  have hc : Continuous (finiteMarginals (ι := ι) (n := n)) :=
    continuous_pi fun I => ProbabilityMeasure.continuous_map
      (I.continuous_restrict (A := fun _ => Sph n))
  refine (hc.isClosedEmbedding ?_).isEmbedding
  intro μ ν heq
  let m (I : Finset ι) : Measure (Config I n) := (finiteMarginals μ I).toMeasure
  have hμ : IsProjectiveLimit μ.toMeasure m := fun _ => rfl
  have hν : IsProjectiveLimit ν.toMeasure m := by
    intro I
    exact congrArg ProbabilityMeasure.toMeasure (congrFun heq I).symm
  exact ProbabilityMeasure.toMeasure_injective (hμ.unique hν)

private theorem marginal_integral {ι : Type*} [Countable ι] {n : ℕ}
    (I : Finset ι) (f : C(Config I n, ℝ)) (μ : ProbabilityMeasure (Config ι n)) :
    ∫ q, f q ∂(finiteMarginals μ I).toMeasure =
      ∫ q, f (I.restrict q) ∂μ.toMeasure :=
  integral_map (I.continuous_restrict (A := fun _ => Sph n)).measurable.aemeasurable
    f.continuous.aestronglyMeasurable

theorem CompactLaws.proof : CompactLaws.Stmt := by
  intro ι _ n J l μs μ
  rw [(finiteMarginals_embedding (ι := ι) n).tendsto_nhds_iff (f := μs) (y := μ) (l := l),
    tendsto_pi_nhds]
  constructor
  · intro h I f
    simpa only [Function.comp_apply, BoundedContinuousFunction.mkOfCompact_apply,
      marginal_integral] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (h I)
        (BoundedContinuousFunction.mkOfCompact f))
  · intro h I
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    change Tendsto (fun j => ∫ q, f.toContinuousMap q ∂(finiteMarginals (μs j) I).toMeasure)
      l (𝓝 (∫ q, f.toContinuousMap q ∂(finiteMarginals μ I).toMeasure))
    simpa only [marginal_integral] using h I f.toContinuousMap

end SigmaModel.Bg
