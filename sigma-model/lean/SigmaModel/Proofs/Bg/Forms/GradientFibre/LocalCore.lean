module

public import SigmaModel.Proofs.Field.Dual.Conditional
public import SigmaModel.Proofs.Field.Dual.Tests

/-!
# Smooth cylinder core for the gradient graph

The generators are already a linear space, so one can approximate a graph
vector by individual smooth cylinder tests (L224–L226, L245–L246, L7400).
-/

public section

open MeasureTheory

namespace SigmaModel

variable {ι : Type*} [MeasurableSpace ι] {n : ℕ}
  {μ : Measure (Config ι n)}

private abbrev GraphPair (μ : Measure (Config ι n)) :=
  WithLp 2 (FunL2 μ × FormL2 μ)

private def smoothPair (p : GraphPair μ) : Prop :=
  ∃ F : LocalFun ι n,
    p.fst =ᵐ[μ] F.val ∧ p.snd =ᵐ[μ.prod Measure.count] fun z => F.grad z.1 z.2

private theorem smoothPair_add {p q : GraphPair μ} (hp : smoothPair p) (hq : smoothPair q) :
    smoothPair (p + q) := by
  obtain ⟨F, hF, hFd⟩ := hp
  obtain ⟨G, hG, hGd⟩ := hq
  obtain ⟨H, hH, hHd⟩ := PointDual.exists_add_test F G
  refine ⟨H, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_add p.fst q.fst, hF, hG] with x ha hf hg
    simpa only [WithLp.add_fst, Pi.add_apply, hH, hf, hg] using ha
  · filter_upwards [Lp.coeFn_add p.snd q.snd, hFd, hGd] with z ha hf hg
    simpa only [WithLp.add_snd, Pi.add_apply, hHd, hf, hg] using ha

private theorem smoothPair_smul (c : ℂ) {p : GraphPair μ} (hp : smoothPair p) :
    smoothPair (c • p) := by
  obtain ⟨F, hF, hFd⟩ := hp
  refine ⟨PointDual.scale c F, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul c p.fst, hF] with x ha hf
    simpa only [WithLp.smul_fst, Pi.smul_apply, hf, PointDual.scale_val, smul_eq_mul] using ha
  · filter_upwards [Lp.coeFn_smul c p.snd, hFd] with z ha hf
    simpa only [WithLp.smul_snd, Pi.smul_apply, hf, PointDual.scale_grad] using ha

private theorem smoothPair_zero : smoothPair (0 : GraphPair μ) := by
  obtain ⟨F, hF, hFd⟩ := PointDual.exists_zero_test ι n
  refine ⟨F, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ)] with q h
    simpa only [WithLp.zero_fst, hF, Pi.zero_apply] using h
  · filter_upwards
      [Lp.coeFn_zero (E := EuclideanSpace ℂ (Fin n)) (p := 2) (μ := μ.prod Measure.count)]
      with z h
    simpa only [WithLp.zero_snd, hFd, Pi.zero_apply] using h

/-- The gradient graph is the closure of the smooth cylinder pairs themselves. -/
theorem gradGraph_eq_closure_local :
    (gradGraph μ : Set (WithLp 2 (FunL2 μ × FormL2 μ))) =
      closure {p | ∃ F : LocalFun ι n, p.fst =ᵐ[μ] F.val ∧
        p.snd =ᵐ[μ.prod Measure.count] fun z => F.grad z.1 z.2} := by
  change (gradGraph μ : Set (GraphPair μ)) = closure {p | smoothPair p}
  let A : Submodule ℂ (GraphPair μ) :=
    { carrier := {p | smoothPair p}
      add_mem' := smoothPair_add
      zero_mem' := smoothPair_zero
      smul_mem' := smoothPair_smul }
  have hA : Submodule.span ℂ {p : GraphPair μ | smoothPair p} = A :=
    le_antisymm (Submodule.span_le.2 (fun _ h => h)) (fun _ h => Submodule.subset_span h)
  change closure ((Submodule.span ℂ {p : GraphPair μ | smoothPair p}) : Set (GraphPair μ)) = _
  rw [hA]
  rfl

end SigmaModel
