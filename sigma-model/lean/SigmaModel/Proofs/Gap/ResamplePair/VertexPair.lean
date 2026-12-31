module

public import SigmaModel.Proofs.Gap.Annulus.Vertex
public import SigmaModel.Proofs.Gap.GoodRing.Disintegrate
public import SigmaModel.Proofs.Gap.ResamplePair.ConditionalVariance

/-!
# Vertex pair for GapResamplePair, P2:L6184–6187
Both conditional draws use the same prescription of the other vertices.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.GapResamplePair

open Gap

variable {X : Type*} [MeasurableSpace X] {v : VertexLaw X}

private def outside (z : Site v.w v.w) : v.Sites := Finset.univ.erase z

private theorem mem_outside (z j : Site v.w v.w) : j ∈ outside z ↔ j ≠ z := by
  simp [outside]

/-- The all-point conditional kernel obtained by prescribing the vertices other than (z). -/
noncomputable def vertexKernel (hb : GapAnnulus.Bounded v) (z : Site v.w v.w) :
    Kernel v.Array v.Array :=
  ⟨v.given (outside z), hb.measurable_given _⟩

instance (hb : GapAnnulus.Bounded v) (z : Site v.w v.w) :
    IsMarkovKernel (vertexKernel hb z) :=
  ⟨hb.isProbability_given (outside z)⟩

theorem vertexKernel_stationary (hb : GapAnnulus.Bounded v) (z : Site v.w v.w) :
    vertexKernel hb z ∘ₘ v.law = v.law := by
  obtain ⟨q⟩ : Nonempty v.Array := by
    let : Nonempty X := nonempty_of_isProbabilityMeasure v.base
    infer_instance
  rw [GapBadSide.law_eq_given v q]
  exact hb.given_bind (Finset.empty_subset (outside z)) q

theorem vertexPair_agrees [MeasurableEq X] [MeasurableSingletonClass X] (hb : GapAnnulus.Bounded v)
    (z : Site v.w v.w) :
    ∀ᵐ p ∂kernelPair v.law (vertexKernel hb z), ∀ j ≠ z, p.1 j = p.2 j := by
  classical
  have hs : MeasurableSet {p : v.Array × v.Array | ∀ j ≠ z, p.1 j = p.2 j} := by
    have he : {p : v.Array × v.Array | ∀ j ≠ z, p.1 j = p.2 j} =
        ⋂ j : {j : Site v.w v.w // j ≠ z}, {p | p.1 j.val = p.2 j.val} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
    rw [he]
    exact MeasurableSet.iInter fun j => measurableSet_eq_fun
      ((measurable_pi_apply j.val).comp measurable_fst)
      ((measurable_pi_apply j.val).comp measurable_snd)
  unfold kernelPair
  apply Measure.ae_comp_of_ae_ae hs
  exact Filter.Eventually.of_forall fun q => by
    rw [Kernel.prod_apply]
    apply (Measure.ae_prod_iff_ae_ae hs).mpr
    filter_upwards [hb.ae_given (outside z) q] with p hp
    filter_upwards [hb.ae_given (outside z) q] with p' hp' j hj
    have h := (mem_outside z j).mpr hj
    exact (hp j h).trans (hp' j h).symm

theorem siteVariance_eq_pair [MeasurableSingletonClass X] (hb : GapAnnulus.Bounded v)
    (z : Site v.w v.w) {f : v.Array → ℝ} (hf : Measurable f) (h₂ : MemLp f 2 v.law) :
    v.siteVariance v.law f z =
      (∫ p, (f p.1 - f p.2) ^ 2 ∂kernelPair v.law (vertexKernel hb z)) / 2 := by
  classical
  let := hb.isProbability_law
  let Y := {j : Site v.w v.w // j ≠ z} → X
  let read : v.Array → Y := fun q j => q j.val
  have hr : Measurable read := measurable_pi_iff.mpr fun j => measurable_pi_apply j.val
  obtain ⟨x₀⟩ : Nonempty X := nonempty_of_isProbabilityMeasure v.base
  let fill : Y → v.Array := fun y j => if h : j ≠ z then y ⟨j, h⟩ else x₀
  have hfill : Measurable fill := by
    refine measurable_pi_iff.mpr fun j => ?_
    by_cases h : j ≠ z
    · simpa only [fill, dite_eq_left h] using
        (measurable_pi_apply (X := fun _ : {j : Site v.w v.w // j ≠ z} => X) ⟨j, h⟩)
    · simpa only [fill, dite_eq_right h] using
        (measurable_const (a := x₀) : Measurable (fun _ : Y => x₀))
  let K := vertexKernel hb z
  have he (q : v.Array) : K q = K.comap fill hfill (read q) := by
    apply hb.given_congr
    intro j hj
    simp [fill, read, (mem_outside z j).mp hj]
  have hs : ∀ᵐ q ∂v.law, ∀ᵐ w ∂K q, read w = read q :=
    Filter.Eventually.of_forall fun q =>
      (hb.ae_given (outside z) q).mono fun w hw =>
        funext fun j => hw j.val ((mem_outside z j.val).mpr j.property)
  exact integral_condVar_eq_pair hr K (vertexKernel_stationary hb z)
    (K.comap fill hfill) he hs hf h₂

end SigmaModel.GapResamplePair
