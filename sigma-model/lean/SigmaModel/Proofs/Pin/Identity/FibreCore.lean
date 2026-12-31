module

public import SigmaModel.Proofs.Bg.Forms.FibreFields.Core

/-! Passage from countably many fibre tests to the adjoint graph for L4710. -/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace SigmaModel.Bg.FibreFields

open FormCalc

/-- A common countable family of tests suffices for almost-everywhere membership in the
adjoint graph, even when the fields and the finite measures vary with the exterior. -/
theorem ae_graphAdjoint_of_smooth_tests {X : Type*} [MeasurableSpace X]
    (m : Measure X) {ι : Type} [Fintype ι] {n p : ℕ}
    (ν : X → Measure (Config ι n)) [∀ η, IsFiniteMeasure (ν η)]
    (w : ι → ℝ) (T : ∀ η, FormSp ℝ (ν η) (p + 1))
    (V : ∀ η, FormSp ℝ (ν η) p)
    (h : ∀ a : Smooth ℝ ι n p, ∀ᵐ η ∂m,
      ⟪V η, (testPair (ν η) w a).fst⟫_ℝ =
        ⟪T η, (testPair (ν η) w a).snd⟫_ℝ) :
    ∀ᵐ η ∂m, GraphAdjoint (extGraph ℝ (ν η) w p) (T η) (V η) := by
  obtain ⟨a, ha⟩ := exists_common_core (𝕜 := ℝ) (n := n) (p := p) w
  filter_upwards [ae_all_iff.mpr (fun k => h (a k))] with η hη
  intro v hv
  let E := FormSp ℝ (ν η) p
  let F := FormSp ℝ (ν η) (p + 1)
  let K : Submodule ℝ (WithLp 2 (E × F)) :=
    ((innerSL ℝ (V η)).comp (WithLp.fstL 2 ℝ E F) -
      (innerSL ℝ (T η)).comp (WithLp.sndL 2 ℝ E F)).ker
  have he (u : WithLp 2 (E × F)) :
      u ∈ K ↔ ⟪V η, u.fst⟫_ℝ = ⟪T η, u.snd⟫_ℝ := by
    simp [K, sub_eq_zero]
  have hK : IsClosed (K : Set (WithLp 2 (E × F))) := by
    change IsClosed {u : WithLp 2 (E × F) |
      (((innerSL ℝ (V η)).comp (WithLp.fstL 2 ℝ E F) -
        (innerSL ℝ (T η)).comp (WithLp.sndL 2 ℝ E F)) u) = 0}
    exact isClosed_eq (ContinuousLinearMap.continuous _) continuous_const
  apply (he v).mp
  apply closure_minimal _ hK (ha (ν η) hv)
  rintro _ ⟨k, rfl⟩
  exact (he _).mpr (hη k)

end SigmaModel.Bg.FibreFields
