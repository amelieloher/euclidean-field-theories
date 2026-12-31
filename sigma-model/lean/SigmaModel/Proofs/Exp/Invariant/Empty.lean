module

public import SigmaModel.Proofs.Exp.Invariant.Sample

/-!
# WeightInvariant: empty selection normalization (L1483, L1750)
-/

public section

open MeasureTheory

namespace SigmaModel.ExpInvariant

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {𝕜 : Type} [RCLike 𝕜] (X : StepOn 𝕜 n G G')

private theorem empty_sites : X.sites ∅ = ∅ := by
  simp [StepOn.sites, sitesOf]

private theorem empty_edges : X.edges ∅ = ∅ := by
  simp [StepOn.edges, empty_sites, Periods.bondsIn]

private theorem empty_fixed (m : Finset (Mark G G')) : X.fixed ∅ m = ∅ := by
  simp [StepOn.fixed, empty_sites]

private theorem empty_free (m : Finset (Mark G G')) : X.free ∅ m = ∅ := by
  simp [StepOn.free, empty_sites]

private theorem empty_rows (m : Finset (Mark G G')) : X.rows ∅ m = ∅ := by
  simp [StepOn.rows, empty_edges]

private theorem empty_bonds : X.T'.bondsIn ∅ = ∅ := by
  simp [Periods.bondsIn]

private theorem empty_plaquettes : X.T'.plaquettesIn ∅ = ∅ := by
  simp [Periods.plaquettesIn]

theorem empty_integrand (V : Config G' n) (A : G' → Option Lattice) (q : Config G n) :
    X.integrand ∅ ∅ V A q = 1 := by
  classical
  have h1 (f : X.edges ∅ → ℝ) : ∑ e, f e = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    exact False.elim (by simpa only [empty_edges, Finset.notMem_empty] using e.property)
  have h2 (f : X.T'.bondsIn ∅ → ℝ) : ∑ e, f e = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    exact False.elim (by simpa only [empty_bonds, Finset.notMem_empty] using e.property)
  have h3 (f : X.T'.plaquettesIn ∅ → ℝ) : ∑ e, f e = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    exact False.elim (by simpa only [empty_plaquettes, Finset.notMem_empty] using e.property)
  unfold StepOn.integrand StepOn.marked StepOn.assigned StepOn.markTests
  dsimp only
  simp only [h1, h2, h3]
  simp only [StepOn.patternOf, Finset.biUnion_empty, empty_fixed, empty_free,
    empty_edges, empty_rows, empty_bonds, Finset.filter_empty,
    Finset.card_empty, pow_zero, Finset.sum_empty, Finset.prod_empty]
  simp
  exact Finset.prod_eq_one fun x hx => False.elim
    (Finset.notMem_empty x (Finset.mem_filter.mp hx).1)

theorem empty_weight (hn : 0 < n) (V : Config G' n) : X.selections.weight ∅ V = 1 := by
  classical
  let := isProbabilityMeasure_sphUnif hn
  let : IsProbabilityMeasure (productUnif (X.fixed ∅ (StepOn.patternOf
      (∅ : Finset (StepLabel G G')))) n) := by unfold productUnif; infer_instance
  let : IsProbabilityMeasure (X.noise n ∅ (StepOn.patternOf
      (∅ : Finset (StepLabel G G')))) := probability_noise X _ _
  have hg : X.GoodOutput ∅ V := by simp [StepOn.GoodOutput]
  have hdraw : X.drawn ∅ (StepOn.patternOf (∅ : Finset (StepLabel G G'))) = ∅ := by
    simp [StepOn.drawn]
  have : IsEmpty (X.drawn ∅ (StepOn.patternOf (∅ : Finset (StepLabel G G')))) := by
    rw [hdraw]
    infer_instance
  have : Unique (X.drawn ∅ (StepOn.patternOf (∅ : Finset (StepLabel G G'))) →
      Option X.g.block) := inferInstance
  change X.weightIn (Bg.Polymer.supportUnion X.supp ∅) ∅ V = 1
  rw [show Bg.Polymer.supportUnion X.supp (∅ : Finset (StepLabel G G')) = ∅ by
    simp [Bg.Polymer.supportUnion]]
  unfold StepOn.weightIn
  rw [ite_eq_left hg]
  simp [empty_integrand]

end SigmaModel.ExpInvariant

