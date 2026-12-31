module

public import SigmaModel.Statements.Gap.Trials
public import SigmaModel.Proofs.Gap.Annulus.Vertex
public import SigmaModel.Proofs.Gap.SiteTower.General

/-!
# GapSiteTower, P2:L6151–6153

Averaging over the prescribed law on a smaller free set restores the single-site variances:
the prescribed laws have the tower property, and the single-site variance under a prescribed
law is the mean variance under the law with every other vertex prescribed.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Gap

namespace GapSiteTower

variable {X : Type*} [MeasurableSpace X] {v : VertexLaw X}

/-- The single-site variance only reads the test up to null sets. -/
theorem siteVariance_congr {μ : Measure v.Array} {f g : v.Array → ℝ} (h : f =ᵐ[μ] g)
    (z : Site v.w v.w) : v.siteVariance μ f z = v.siteVariance μ g z :=
  integral_congr_ae (condVar_congr_ae h)

/-- Under a prescribed law which leaves `z` free, the single-site variance at `z` is the mean
variance under the law with every other vertex prescribed. -/
theorem siteVariance_given [MeasurableSingletonClass X] (hb : GapAnnulus.Bounded v)
    (s : v.Sites) (q : v.Array) {z : Site v.w v.w} (hz : z ∉ s)
    {f : v.Array → ℝ} (hf : Measurable f) (h₂ : MemLp f 2 (v.given s q)) :
    Integrable (fun w => variance f (v.given (Finset.univ.erase z) w)) (v.given s q) ∧
    v.siteVariance (v.given s q) f z =
      ∫ w, variance f (v.given (Finset.univ.erase z) w) ∂v.given s q := by
  classical
  have := hb.isProbability_given s q
  let Y := {j : Site v.w v.w // j ≠ z} → X
  let read : v.Array → Y := fun x j => x j.val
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
  let K : Kernel v.Array v.Array :=
    ⟨v.given (Finset.univ.erase z), hb.measurable_given _⟩
  have : IsMarkovKernel K := ⟨hb.isProbability_given _⟩
  have hsub : s ⊆ Finset.univ.erase z := fun j hj =>
    Finset.mem_erase.mpr ⟨fun h => hz (h ▸ hj), Finset.mem_univ _⟩
  have hK : K ∘ₘ v.given s q = v.given s q := hb.given_bind hsub q
  have he (x : v.Array) : K x = K.comap fill hfill (read x) := by
    apply hb.given_congr
    intro j hj
    have h : j ≠ z := (Finset.mem_erase.mp hj).1
    simp [fill, read, h]
  have hs : ∀ᵐ x ∂v.given s q, ∀ᵐ w ∂K x, read w = read x :=
    .of_forall fun x => (hb.ae_given (Finset.univ.erase z) x).mono fun w hw =>
      funext fun j => hw j.val (Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩)
  exact ⟨integrable_variance_stationary K hK hf h₂,
    integral_condVar_eq_integral_variance hr K hK (K.comap fill hfill) he hs hf h₂⟩

end GapSiteTower

open GapSiteTower in
theorem GapSiteTower.proof : GapSiteTower.Stmt := by
  intro X _ _ v C c _ _ hinc A D hDA q μ f hf
  have hb : GapAnnulus.Bounded v := ⟨C, hinc.1⟩
  have : IsProbabilityMeasure μ := hb.isProbability_given _ _
  set g : v.Array → ℝ := hf.aestronglyMeasurable.mk f
  have hg : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg₂ : MemLp g 2 μ := hf.ae_eq hfg
  let K : Kernel v.Array v.Array := ⟨v.given (Finset.univ \ D), hb.measurable_given _⟩
  have : IsMarkovKernel K := ⟨hb.isProbability_given _⟩
  have hK : K ∘ₘ μ = μ :=
    hb.given_bind (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hDA) q
  have hae : ∀ᵐ y ∂μ, f =ᵐ[K y] g := Measure.ae_ae_of_ae_comp (hK.symm ▸ hfg)
  have hrow : ∀ᵐ y ∂μ, MemLp g 2 (K y) := ae_memLp_two_stationary K hK hg hg₂
  refine ⟨?_, ?_, fun z hz => ?_⟩
  · filter_upwards [hae, hrow] with y h1 h2
    exact h2.ae_eq h1.symm
  · exact (integrable_variance_stationary K hK hg hg₂).congr
      (hae.mono fun y hy => (variance_congr hy).symm)
  · have hzD : z ∉ Finset.univ \ D := by simp [hz]
    have hzA : z ∉ Finset.univ \ A := by simp [hDA hz]
    obtain ⟨hint, houter⟩ := siteVariance_given hb _ q hzA hg hg₂
    have hinner : (fun y => v.siteVariance (K y) f z) =ᵐ[μ]
        fun y => ∫ w, variance g (v.given (Finset.univ.erase z) w) ∂K y := by
      filter_upwards [hae, hrow] with y h1 h2
      rw [siteVariance_congr h1]
      exact (siteVariance_given hb _ y hzD hg h2).2
    obtain ⟨h1, h2⟩ := integral_integral_stationary K hK hint
    refine ⟨h1.congr hinner.symm, (integral_congr_ae hinner).trans (h2.trans ?_)⟩
    exact houter.symm.trans (siteVariance_congr hfg z).symm

end SigmaModel
