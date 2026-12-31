module

public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! Gluing through the lattice Gaussian field for the transport argument at paper line 3405. -/

public noncomputable section

open MeasureTheory ProbabilityTheory

namespace Phi44.Proofs.W2

/-- Glue two pair laws with a common middle marginal by disintegrating the
first law. The first coordinate `X` can be the countable product of real spins.
The last coordinate only needs a measurable space. -/
theorem glueThroughMiddle {X Y Z : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [MeasurableSpace Z]
    (P : Measure (X × Y)) (Q : Measure (Y × Z))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hmid : P.snd = Q.fst) :
    ∃ T : Measure ((Y × Z) × X), IsProbabilityMeasure T ∧ T.fst = Q ∧
      T.map (fun t => (t.2, t.1.1)) = P := by
  let P' : Measure (Y × X) := P.map Prod.swap
  have : IsProbabilityMeasure P' := inferInstanceAs (IsProbabilityMeasure (P.map Prod.swap))
  have hfst : P'.fst = Q.fst := by
    change (P.map Prod.swap).fst = Q.fst
    rwa [Measure.fst_map_swap]
  let K := P'.condKernel
  let K' : Kernel (Y × Z) X := K.comap Prod.fst measurable_fst
  let T := Q ⊗ₘ K'
  refine ⟨T, inferInstance, Measure.fst_compProd _ _, ?_⟩
  have hproj : Measurable (fun t : (Y × Z) × X => (t.1.1, t.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hleft : T.map (fun t => (t.1.1, t.2)) = P' := by
    rw [← Measure.disintegrate P' K, hfst]
    ext S hS
    rw [Measure.map_apply hproj hS,
      Measure.compProd_apply (hproj hS), Measure.compProd_apply hS]
    have he (yz : Y × Z) :
        Prod.mk yz ⁻¹' ((fun t : (Y × Z) × X => (t.1.1, t.2)) ⁻¹' S) =
          Prod.mk yz.1 ⁻¹' S := rfl
    simp_rw [he]
    have hm : Measurable (fun y : Y => K y (Prod.mk y ⁻¹' S)) :=
      Kernel.measurable_kernel_prodMk_left hS
    change (∫⁻ yz, K yz.1 (Prod.mk yz.1 ⁻¹' S) ∂Q) = ∫⁻ y, K y (Prod.mk y ⁻¹' S) ∂Q.fst
    exact (lintegral_map hm measurable_fst).symm
  have hs : P'.map Prod.swap = P := by
    change (P.map Prod.swap).map Prod.swap = P
    rw [Measure.map_map measurable_swap measurable_swap]
    exact Measure.map_id
  rw [← hs, ← hleft, Measure.map_map measurable_swap hproj]
  rfl

end Phi44.Proofs.W2
