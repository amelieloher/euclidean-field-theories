module

public import SigmaModel.Proofs.Lift.GaussianCompare.ClosedJets
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# First derivatives of iterated parameter integrals on a closed convex domain
L3965–L3967 and L3981. The integrands of successive angle operators may only
be continuously differentiable within the parameter box.
-/

public section

namespace SigmaModel.LiftInverseError

open MeasureTheory Set Filter
open scoped Topology

/-- Differentiate a parameter integral on a closed convex set, with within derivatives. -/
theorem integral_contDiffOn_one {E F Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ω] (μ : Measure Ω) {S : Set E}
    (hS : IsClosed S) (hc : Convex ℝ S) (hne : (interior S).Nonempty)
    (g : E → Ω → F) (B : Ω → ℝ) (hB : Integrable B μ)
    (hg : ∀ ω, ContDiffOn ℝ 1 (g · ω) S)
    (hi : ∀ x ∈ S, AEStronglyMeasurable (g x) μ)
    (hbd : ∀ x ∈ S, ∀ ω, ‖g x ω‖ ≤ B ω ∧ ‖fderivWithin ℝ (g · ω) S x‖ ≤ B ω) :
    let G := fun x => ∫ ω, g x ω ∂μ
    ContDiffOn ℝ 1 G S ∧ ∀ x ∈ S, ‖G x‖ ≤ ∫ ω, B ω ∂μ ∧
      ‖fderivWithin ℝ G S x‖ ≤ ∫ ω, B ω ∂μ := by
  intro G
  have hu := uniqueDiffOn_convex hc hne
  have hcl : closure (interior S) = S :=
    (hc.closure_interior_eq_closure_of_nonempty_interior hne).trans hS.closure_eq
  let d := fun x ω => fderivWithin ℝ (g · ω) S x
  have hd (ω : Ω) : ContinuousOn (fun x => d x ω) S :=
    (hg ω).continuousOn_fderivWithin hu le_rfl
  have hdi (x : E) (hx : x ∈ interior S) :
      AEStronglyMeasurable (d x) μ := by
    have hm := Bg.IteratedFDerivMeasurable.proof μ 1 (interior S) g isOpen_interior
      (fun x hx => hi x (interior_subset hx))
      (ae_of_all _ fun ω => (hg ω).mono interior_subset) x hx 1 le_rfl
    let L := continuousMultilinearCurryFin1 ℝ E F
    refine (L.continuous.comp_aestronglyMeasurable hm).congr (ae_of_all _ fun ω => ?_)
    have hdiff := ((hg ω x (interior_subset hx)).contDiffAt
      (mem_interior_iff_mem_nhds.mp hx)).differentiableAt one_ne_zero
    rw [show d x ω = fderiv ℝ (g · ω) x from
      fderivWithin_eq_fderiv (hu x (interior_subset hx)) hdiff]
    ext v
    simp [L, iteratedFDeriv_one_apply]
  have hdm (x : E) (hx : x ∈ S) : AEStronglyMeasurable (d x) μ := by
    obtain ⟨u, hu', hlim⟩ := mem_closure_iff_seq_limit.mp (hcl.symm ▸ hx)
    apply aestronglyMeasurable_of_tendsto_ae atTop (f := fun n => d (u n))
      (fun n => hdi _ (hu' n))
    exact ae_of_all _ fun ω => (hd ω x hx).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hlim,
        Eventually.of_forall fun n => interior_subset (hu' n)⟩)
  let D := fun x => ∫ ω, d x ω ∂μ
  have hD : ContinuousOn D S := continuousOn_of_dominated hdm
    (fun x hx => ae_of_all _ fun ω => (hbd x hx ω).2) hB
    (ae_of_all _ hd)
  have hG : ContinuousOn G S := continuousOn_of_dominated hi
    (fun x hx => ae_of_all _ fun ω => (hbd x hx ω).1) hB
    (ae_of_all _ fun ω => (hg ω).continuousOn)
  have hDiff (x : E) (hx : x ∈ interior S) : HasFDerivAt G (D x) x := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (isOpen_interior.mem_nhds hx) (F' := d)
      (Filter.mem_of_superset (isOpen_interior.mem_nhds hx)
        (fun y hy => hi y (interior_subset hy)))
      (hB.mono' (hi x (interior_subset hx)) (ae_of_all _ fun ω => (hbd x (interior_subset hx) ω).1))
      (hdm x (interior_subset hx))
      (ae_of_all _ fun ω y hy => (hbd y (interior_subset hy) ω).2) hB
      (ae_of_all _ fun ω y hy => ?_)
    exact ((hg ω y (interior_subset hy)).differentiableWithinAt one_ne_zero
      |>.hasFDerivWithinAt).hasFDerivAt (mem_interior_iff_mem_nhds.mp hy)
  have hWithin (x : E) (hx : x ∈ S) : HasFDerivWithinAt G (D x) S x := by
    rw [← hcl]
    apply hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (hDiff y hy).differentiableAt.differentiableWithinAt)
      hc.interior isOpen_interior
      (fun y hy => hG y (hcl ▸ hy) |>.mono interior_subset)
    exact (hD x hx |>.mono interior_subset).congr'
      (eventually_nhdsWithin_of_forall fun y hy => (hDiff y hy).fderiv.symm)
  have heq : EqOn (fderivWithin ℝ G S) D S :=
    fun x hx => (hWithin x hx).fderivWithin (hu x hx)
  refine ⟨?_, fun x hx => ⟨?_, ?_⟩⟩
  · change ContDiffOn ℝ (0 + 1) G S
    rw [contDiffOn_succ_iff_fderivWithin hu]
    exact ⟨fun x hx => (hWithin x hx).differentiableWithinAt, by simp,
      contDiffOn_zero.mpr (hD.congr heq)⟩
  · exact norm_integral_le_of_norm_le hB (ae_of_all _ fun ω => (hbd x hx ω).1)
  · rw [heq hx]
    exact norm_integral_le_of_norm_le hB (ae_of_all _ fun ω => (hbd x hx ω).2)

end SigmaModel.LiftInverseError
