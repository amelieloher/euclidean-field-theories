module

public import SigmaModel.Proofs.Tilt.RectangleMoments.Laws
public import SigmaModel.Proofs.Tilt.RectangleMoments.ConditionalComparison
public import SigmaModel.Proofs.Entropy.Product.ProductKernel
import Mathlib.Probability.Kernel.CondDistrib

/-! Comparing prescribed and actual rectangle marginals for TiltRectangleMoments, P2:L5346–5351. -/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.TiltRectangleMoments

open Gap

variable {X I : Type*} [MeasurableSpace X] [Fintype I]
  {v : VertexLaw X}

@[expose] noncomputable def givenKernel (hB : GapAnnulus.Bounded v) (S T : v.Sites) (q : v.Array) :
    Kernel (S → X) v.Array :=
  ⟨fun w => v.given T (complete S q w),
    (hB.measurable_given T).comp (measurable_complete S q)⟩

instance givenKernel_markov (hB : GapAnnulus.Bounded v) (S T : v.Sites) (q : v.Array) :
    IsMarkovKernel (givenKernel hB S T q) :=
  ⟨fun w => hB.isProbability_given T (complete S q w)⟩

theorem givenKernel_apply (hB : GapAnnulus.Bounded v) (S T : v.Sites) (q : v.Array)
    (w : S → X) : givenKernel hB S T q w = v.given T (complete S q w) := rfl

private theorem integral_joint_read {W Y : Type*} [MeasurableSpace W] [MeasurableSpace Y]
    (ζ : Measure v.Array) [IsProbabilityMeasure ζ] (u : v.Array → W) (read : v.Array → Y)
    (hu : Measurable u) (hr : Measurable read)
    (κ : Kernel W Y) [IsMarkovKernel κ]
    (hj : ζ.map (fun x => (u x, read x)) = (ζ.map u) ⊗ₘ κ)
    (f : Y → ℝ) (hf : Measurable f) :
    (∫ z, f z.2 ∂(ζ.map u) ⊗ₘ κ) = ∫ x, f (read x) ∂ζ := by
  rw [← hj]
  exact integral_map (hu.prodMk hr).aemeasurable
    (show Measurable (fun z : W × Y => f z.2) from hf.comp measurable_snd).aestronglyMeasurable

theorem compare_rectangle_marginals [StandardBorelSpace X] [MeasurableSingletonClass X]
    [Nonempty X] (hB : GapAnnulus.Bounded v) (R : I → v.Sites) (fixed : v.Array)
    (ζ : Measure v.Array) [IsProbabilityMeasure ζ] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hKL : klDiv ζ v.law ≤ ENNReal.ofReal b)
    (hdom : ∀ w : v.Array,
      let W := Finset.univ \ Finset.univ.biUnion R
      let read : v.Array → ∀ i, R i → X := fun z i => (R i).restrict z
      (v.given W w).map read ≤ ENNReal.ofReal (Real.exp a) •
        Measure.pi (fun i => (v.given (Finset.univ \ R i) (probPatch W w fixed)).map
          (R i).restrict)) :
    ∃ d : I → ℝ, (∀ i, 0 ≤ d i) ∧ 2 * ∑ i, d i ^ 2 ≤ a + b ∧
      ∀ i (f : (R i → X) → ℝ), Measurable f → ∀ (B : ℝ), 0 < B → (∀ x, |f x| ≤ B) →
        |(∫ z, f ((R i).restrict z) ∂ζ) -
          ∫ w, ∫ z, f ((R i).restrict z) ∂v.given (Finset.univ \ R i)
            (probPatch (Finset.univ \ Finset.univ.biUnion R) w fixed) ∂ζ| ≤ 2 * B * d i := by
  classical
  have : IsProbabilityMeasure v.law := hB.isProbability_law
  let W := Finset.univ \ Finset.univ.biUnion R
  let read : v.Array → ∀ i, R i → X := fun z i => (R i).restrict z
  have hr : Measurable read := Measurable.of_eval fun _ => measurable_read _
  have hw := measurable_read (v := v) W
  let F : v.Array → (W → X) × (∀ i, R i → X) := fun z => (W.restrict z, read z)
  have hF : Measurable F := hw.prodMk hr
  let JP := ζ.map F
  let μ := ζ.map W.restrict
  let ν := v.law.map W.restrict
  have hμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hw.aemeasurable).mpr
    inferInstance
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hw.aemeasurable).mpr
    inferInstance
  have hJP : IsProbabilityMeasure JP := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr
    inferInstance
  have hfst : JP.fst = μ := Measure.map_map measurable_fst hF
  let κ := JP.condKernel
  have hκ : μ ⊗ₘ κ = JP := hfst ▸ JP.disintegrate κ
  let η := (givenKernel hB W W fixed).map read
  have hη : IsMarkovKernel η := Kernel.IsMarkovKernel.map _ hr
  let π i := (givenKernel hB W (Finset.univ \ R i) fixed).map ((R i).restrict)
  have hπ (i : I) : IsMarkovKernel (π i) := Kernel.IsMarkovKernel.map _ (measurable_read _)
  obtain ⟨ρ, hρ, hρeq⟩ := EntropyProductKernel.proof _ _ _ π
  have hJν : ν ⊗ₘ η = v.law.map F := (map_pair_given hB W fixed read hr).symm
  have hKLF : klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) ≤ ENNReal.ofReal b := by
    rw [hκ, hJν]
    exact (klDiv_map_le ζ v.law hF).trans hKL
  have hdom' (w : W → X) : η w ≤ ENNReal.ofReal (Real.exp a) • ρ w := by
    rw [hρeq]
    simp only [η, π, Kernel.map_apply _ hr, Kernel.map_apply _ (measurable_read _),
      givenKernel_apply]
    have he : probPatch W (complete W fixed w) fixed = complete W fixed w := by
      funext x
      by_cases hx : x ∈ W <;> simp [probPatch, complete, hx]
    have ht := hdom (complete W fixed w)
    change (v.given W (complete W fixed w)).map read ≤
      ENNReal.ofReal (Real.exp a) • Measure.pi (fun i =>
        (v.given (Finset.univ \ R i) (probPatch W (complete W fixed w) fixed)).map
          (R i).restrict) at ht
    rw [he] at ht
    exact ht
  obtain ⟨d, hd, hs, htests⟩ := product_tests μ ν κ η ρ π hρeq ha hb hKLF hdom'
  refine ⟨d, hd, hs, fun i f hf B hBp hb => ?_⟩
  let ev : (∀ i, R i → X) → (R i → X) := fun z => z i
  have hev : Measurable ev := measurable_pi_apply i
  have hmarg : μ ⊗ₘ κ.map ev = ζ.map (fun w => (W.restrict w, (R i).restrict w)) := by
    rw [Measure.compProd_map hev, hκ, Measure.map_map (measurable_id.prodMap hev) hF]
    rfl
  have : IsMarkovKernel (κ.map ev) := Kernel.IsMarkovKernel.map κ hev
  have hleft := integral_joint_read ζ W.restrict (R i).restrict hw (measurable_read _)
    (κ.map ev) hmarg.symm f hf
  have hright : (∫ z, f z.2 ∂μ ⊗ₘ π i) =
      ∫ w, ∫ z, f ((R i).restrict z) ∂v.given (Finset.univ \ R i) (probPatch W w fixed) ∂ζ := by
    have hi : Integrable (fun z : (W → X) × (R i → X) => f z.2) (μ ⊗ₘ π i) :=
      Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable B
        (.of_forall fun z => by simpa using hb z.2)
    rw [Measure.integral_compProd hi, integral_map hw.aemeasurable
      hf.stronglyMeasurable.integral_kernel.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun w => ?_)
    dsimp only
    rw [show π i (W.restrict w) = ((v.given (Finset.univ \ R i)
      (complete W fixed (W.restrict w))).map (R i).restrict) by
        dsimp only [π]
        rw [Kernel.map_apply _ (measurable_read _), givenKernel_apply],
      complete_restrict, integral_map (measurable_read (v := v) (R i)).aemeasurable
        hf.aestronglyMeasurable]
  have htest := htests i f hf B hBp hb
  rw [← hleft, ← hright]
  exact htest

end SigmaModel.TiltRectangleMoments
