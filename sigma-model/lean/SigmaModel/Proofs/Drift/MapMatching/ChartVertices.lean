module

public import SigmaModel.Defs.Drift.Map
public import SigmaModel.Proofs.Tools.Laplace.Chart
import SigmaModel.Proofs.Drift.Ward.Chart
import SigmaModel.Proofs.Drift.PlaneMap.DerivativeSymmetry

/-!
# Local common-chart energy vertices, L2182–L2192

Smooth radial continuation, with the chart's Gram entries and the
tangent inner products of each translated polynomial term.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.DriftMapMatching

noncomputable section

/-- Smooth continuation of the common chart Gram entry. -/
@[expose] def vertexGram {d : ℕ} (u v : Amb d) : ℝ :=
  Tools.clippedHeight (‖u‖^2) * Tools.clippedHeight (‖v‖^2) + inner ℝ u v

/-- Tangent Gram entry at the local origin. -/
@[expose] def vertexTang {d : ℕ} (o u v : Amb d) : ℝ :=
  vertexGram u v - vertexGram o u * vertexGram o v

/-- Slots of a local polynomial term, with the origin distinguished. -/
abbrev PolySlots (k : ℕ) := Option (Fin k × Bool)

@[expose] def polyVertex {d k : ℕ} (u : PolySlots k → Amb d) : ℝ :=
  ∏ i : Fin k, vertexTang (u none) (u (some (i,false))) (u (some (i,true)))

@[expose] def kineticVertex {d : ℕ} (u : Fin 2 → Amb d) : ℝ :=
  vertexGram (u 0) (u 1) / 2

@[expose] def compensatingVertex {d : ℕ} (u : PolySlots 2 → Amb d) : ℝ :=
  (∑ i : Fin 2, vertexTang (u none) (u (some (i,false))) (u (some (i,false))) +
    ∑ i : Fin 2, vertexTang (u none) (u (some (i,true))) (u (some (i,true)))) / 4

theorem vertexGram_smooth {d : ℕ} {X : Type} [Fintype X] (x y : X)
    {k : ℕ∞} :
    ContDiff ℝ k (fun u : X → Amb d => vertexGram (u x) (u y)) := by
  have hp (x : X) : ContDiff ℝ k (fun u : X → Amb d => u x) :=
    (ContinuousLinearMap.proj x : (X → Amb d) →L[ℝ] Amb d).contDiff
  have hh (x : X) : ContDiff ℝ k (fun u : X → Amb d => Tools.clippedHeight (‖u x‖^2)) :=
    Tools.clippedHeight_smooth.comp ((contDiff_norm_sq ℝ).comp (hp x))
  exact ((hh x).mul (hh y)).add ((hp x).inner ℝ (hp y))

theorem vertexTang_smooth {d : ℕ} {X : Type} [Fintype X] (o x y : X)
    {k : ℕ∞} :
    ContDiff ℝ k (fun u : X → Amb d => vertexTang (u o) (u x) (u y)) :=
  (vertexGram_smooth x y).sub ((vertexGram_smooth o x).mul (vertexGram_smooth o y))

theorem polyVertex_smooth {d k : ℕ} {n : ℕ∞} :
    ContDiff ℝ n (polyVertex (d := d) (k := k)) := by
  apply contDiff_prod
  intro i _
  exact vertexTang_smooth _ _ _

theorem kineticVertex_smooth {d : ℕ} {n : ℕ∞} :
    ContDiff ℝ n (kineticVertex (d := d)) :=
  (vertexGram_smooth 0 1).div_const _

theorem compensatingVertex_smooth {d : ℕ} {n : ℕ∞} :
    ContDiff ℝ n (compensatingVertex (d := d)) := by
  unfold compensatingVertex
  apply ContDiff.div_const
  apply ContDiff.add <;> apply ContDiff.sum <;> intro i _ <;> exact vertexTang_smooth _ _ _

theorem vertexGram_iso {d : ℕ} (R : Amb d ≃ₗᵢ[ℝ] Amb d) (u v : Amb d) :
    vertexGram (R u) (R v) = vertexGram u v := by
  simp only [vertexGram, R.norm_map, R.inner_map_map]

theorem vertexTang_iso {d : ℕ} (R : Amb d ≃ₗᵢ[ℝ] Amb d) (o u v : Amb d) :
    vertexTang (R o) (R u) (R v) = vertexTang o u v := by
  simp only [vertexTang, vertexGram_iso]

theorem vertex_jet_iso {d m : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (f : (X → Amb d) → ℝ)
    (hf : ∀ R : Amb d ≃ₗᵢ[ℝ] Amb d, ∀ u, f (fun x => R (u x)) = f u) :
    IsDriftIsotropic (driftDerivative (m := m) f) := by
  intro R I w
  simpa using DriftPlaneMap.derivative_relabel_rotate f (Equiv.refl X) R (hf R) I w

theorem vertexGram_chart {d : ℕ} (u v : Amb d) (hu : ‖u‖^2 ≤ 1/4)
    (hv : ‖v‖^2 ≤ 1/4) :
    vertexGram u v = inner ℝ (driftChart u) (driftChart v) := by
  rw [DriftWard.ambient_inner_chart, vertexGram, Tools.clippedHeight_eq hu,
    Tools.clippedHeight_eq hv]
  rfl

end
end SigmaModel.DriftMapMatching
