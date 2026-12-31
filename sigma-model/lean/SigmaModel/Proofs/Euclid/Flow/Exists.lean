module

public import SigmaModel.Proofs.Euclid.Flow.Gradient
public import SigmaModel.Proofs.Euclid.Flow.Picard

/-! EuclidFlowExists, P2:L2570. Jointly measurable Picard iteration
and uniqueness for the additive integral equation. -/

public section

open MeasureTheory

namespace SigmaModel

theorem EuclidFlowExists.proof : EuclidFlowExists.Stmt := by
  intro ι _ _ d γ b W N _ hN hW
  let _ := N.space
  obtain ⟨L, hL⟩ := EuclidFlowTools.grad_lipschitz hW
  let A : (N.Ω × EuclidCoords ι d) → ℝ → EuclidCoords ι d :=
    fun p t => p.2 + N.path p.1 t
  have hA (p : N.Ω × EuclidCoords ι d) : Continuous (A p) :=
    continuous_const.add (hN.2.2.1 p.1).1
  have hm : Measurable (Function.uncurry A) :=
    (measurable_snd.comp measurable_fst).add
      (hN.2.1.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  obtain ⟨Z, hZm, hZc, hZe⟩ :=
    EuclidFlowTools.measurable_additive_integral_solution hL.neg hA hm
  let X : EuclidFlow N := fun ξ z t => Z (ξ,z) t
  have hX : X.IsSolution N W := by
    refine ⟨?_, fun ξ z => ⟨hZc (ξ,z), fun t ht => ?_⟩⟩
    · exact hZm.comp (show Measurable (fun p : N.Ω × EuclidCoords ι d × ℝ =>
        ((p.1,p.2.1),p.2.2)) from
        ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)))
    · simpa [A, X, Pi.neg_apply, intervalIntegral.integral_neg, sub_eq_add_neg] using
        hZe (ξ,z) t ht
  refine ⟨X, hX, fun Y hY ξ z t ht => ?_⟩
  apply EuclidFlowTools.additive_integral_unique (F := -euclidGrad W)
    (A := A (ξ,z)) hL.neg (hX.2 ξ z).1 (hY.2 ξ z).1 _ _ t ht
  · intro s hs
    simpa [A, Pi.neg_apply, intervalIntegral.integral_neg, sub_eq_add_neg] using
      (hX.2 ξ z).2 s hs
  · intro s hs
    simpa [A, Pi.neg_apply, intervalIntegral.integral_neg, sub_eq_add_neg] using
      (hY.2 ξ z).2 s hs

end SigmaModel
