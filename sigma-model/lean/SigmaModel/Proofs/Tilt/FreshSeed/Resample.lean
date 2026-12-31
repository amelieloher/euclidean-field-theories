module

public import Mathlib.MeasureTheory.Integral.Marginal

/-!
# Resampling one coordinate of a product measure

General lemmas for `TiltFreshSeed` (P2:L5679–5684): the integral of a function over a product
measure does not change when one coordinate, whose factor is a probability measure, is replaced
by a fresh draw from that factor. The second lemma is the same for a product of products.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.TiltFreshSeed

/-- Replacing the coordinate `i` of a product measure by a fresh draw keeps the integral. Only
the factor `i` has to be a probability measure. -/
theorem lintegral_pi_resample {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (i : ι)
    [IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f a ∂Measure.pi μ =
      ∫⁻ a, ∫⁻ x, f (Function.update a i x) ∂μ i ∂Measure.pi μ := by
  have hg : Measurable fun a : ∀ i, α i => ∫⁻ x, f (Function.update a i x) ∂μ i :=
    Measurable.lintegral_prod_right'
      (f := fun p : (∀ i, α i) × α i => f (Function.update p.1 i p.2))
      (hf.comp measurable_update')
  refine lintegral_eq_of_lmarginal_eq {i} hf hg ?_
  rw [lmarginal_singleton, lmarginal_singleton]
  funext a
  simp only [Function.update_idem, lintegral_const, measure_univ, mul_one]

/-- The same for the coordinate `k` of the factor `j` in a product of products. -/
theorem lintegral_pi_pi_resample {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (ν : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (ν i)] (j : ι) (k : κ) {f : (∀ i, κ → α i) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ a, f a ∂(Measure.pi fun i => Measure.pi fun _ : κ => ν i) =
      ∫⁻ a, ∫⁻ x, f (Function.update a j (Function.update (a j) k x)) ∂ν j
        ∂(Measure.pi fun i => Measure.pi fun _ : κ => ν i) := by
  set P : ∀ i, Measure (κ → α i) := fun i => Measure.pi fun _ : κ => ν i with hP
  have hu : Measurable fun p : (∀ i, κ → α i) × α j =>
      Function.update p.1 j (Function.update (p.1 j) k p.2) := by
    have h₀ : Measurable fun p : (∀ i, κ → α i) × α j => (p.1 j, p.2) :=
      ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
    have h₁ := (measurable_update' (X := fun _ : κ => α j) (a := k)).comp h₀
    exact (measurable_update' (X := fun i => κ → α i) (a := j)).comp (measurable_fst.prodMk h₁)
  have hg : Measurable fun a : ∀ i, κ → α i =>
      ∫⁻ x, f (Function.update a j (Function.update (a j) k x)) ∂ν j :=
    Measurable.lintegral_prod_right'
      (f := fun p : (∀ i, κ → α i) × α j =>
        f (Function.update p.1 j (Function.update (p.1 j) k p.2))) (hf.comp hu)
  rw [lintegral_pi_resample P j hg, lintegral_pi_resample P j hf]
  refine lintegral_congr fun a => ?_
  simp only [Function.update_self, Function.update_idem]
  have ha : Measurable fun b : κ → α j => f (Function.update a j b) :=
    hf.comp (measurable_update a)
  exact lintegral_pi_resample (fun _ : κ => ν j) k ha

end SigmaModel.TiltFreshSeed
