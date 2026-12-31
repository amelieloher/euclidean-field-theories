module

public import SigmaModel.Proofs.Bg.Forms.FibreFields.Measurable
import SigmaModel.Proofs.Bg.Forms.Graph.SmoothFormDense

/-! Measurable norms of conditional projected classes, including the default (L4752–L4753). -/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel

open Bg FormCalc FibreFields

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n p : ℕ}

private theorem zeroSpeed_pair (ν : Measure (Config ι n)) [IsFiniteMeasure ν]
    (V : FormSp 𝕜 ν p) :
    minPair (extGraph 𝕜 ν (fun _ => 0) p) V = WithLp.toLp 2 (V, 0) := by
  apply Submodule.starProjection_eq_self_iff.mpr
  let G := extGraph 𝕜 ν (fun _ => 0) p
  have hclosed : IsClosed {v : FormSp 𝕜 ν p | WithLp.toLp 2
      (v, (0 : FormSp 𝕜 ν (p + 1))) ∈ G} :=
    (Submodule.isClosed_topologicalClosure _).preimage
      ((WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).symm.continuous.comp
        (continuous_id.prodMk continuous_const))
  apply closure_minimal _ hclosed (SmoothFormDense.proof 𝕜 ι n p ν V)
  rintro _ ⟨a, rfl⟩
  have hz : a.ext (fun _ => 0) = 0 := by
    funext q I
    simp [Smooth.ext]
  have h := (SmoothFormClass.proof 𝕜 ι n p a (fun _ => 0)).2.2 ν
  rw [hz] at h
  have hz' : cls ν (0 : Config ι n → Idx ι n (p + 1) → 𝕜) = 0 := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [h.2.1, Lp.coeFn_zero (Arr 𝕜 ι n (p + 1)) 2 ν] with q hq hzero
    change (cls ν (0 : Config ι n → Idx ι n (p + 1) → 𝕜)).val q =
      (0 : Lp (Arr 𝕜 ι n (p + 1)) 2 ν) q
    rw [show (cls ν (0 : Config ι n → Idx ι n (p + 1) → 𝕜)).val q =
      arr (0 : Idx ι n (p + 1) → 𝕜) from hq, hzero]
    simp [arr]
    rfl
  change WithLp.toLp 2 (cls ν a.val, (0 : FormSp 𝕜 ν (p + 1))) ∈ G
  rw [← hz']
  exact h.2.2

/-- Measurability of the norm of a projected class, with its default on non-L² fibres. -/
theorem CostExteriorTwo.measurable_norm_cls {X : Type} [MeasurableSpace X]
    (κ : Kernel X (Config ι n)) [IsSFiniteKernel κ] (hκ : ∀ η, IsFiniteMeasure (κ η))
    (W : X × Config ι n → Idx ι n p → 𝕜) (hW : Measurable W) :
    Measurable fun η => ‖cls (κ η) (fun q => W (η, q))‖ := by
  have h := (FibreMeasurable.proof 𝕜 ι n p X κ hκ (fun _ => 0) W hW).2.1
  convert h using 1
  funext η
  let := hκ η
  change ‖cls (κ η) (fun q => W (η, q))‖ =
    ‖(minPair (extGraph 𝕜 (κ η) (fun _ => 0) p) (cls (κ η) fun q => W (η, q))).fst‖
  rw [zeroSpeed_pair]
  rfl

end SigmaModel
