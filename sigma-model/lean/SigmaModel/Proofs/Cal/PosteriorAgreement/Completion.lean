module

public import SigmaModel.Proofs.Prob.Sampler.Sampling
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Local versions of a function on a compact support
The measurable completion of P2:L4701–4705: a measurable function which on a closed set `S`
depends on the coordinates outside `N` only up to `δ` is within `δ` on `S` of a measurable function
of the coordinates in `N`. No hypothesis on the model.
-/

public section

open MeasureTheory

namespace SigmaModel

theorem exists_measurable_local_approx {ι X : Type*} [Fintype ι] [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {S : Set (ι → X)} (hS : IsClosed S) (N : Finset ι) (H : (ι → X) → ℝ) (hH : Measurable H)
    {B δ : ℝ} (hB : 0 ≤ B) (hHB : ∀ q, |H q| ≤ B)
    (hloc : ∀ V ∈ S, ∀ V' ∈ S, Set.EqOn V V' N → |H V - H V'| ≤ δ) :
    ∃ G : (ι → X) → ℝ, Measurable G ∧ (∀ q, |G q| ≤ B) ∧
      (∀ q q', Set.EqOn q q' N → G q = G q') ∧ ∀ V ∈ S, |H V - G V| ≤ δ := by
  classical
  let π : (ι → X) → (N → X) := fun q x => q x.val
  have hπ : Continuous π := continuous_pi fun x => continuous_apply _
  let D : Set ((N → X) × (ι → X)) := {p | p.2 ∈ S ∧ π p.2 = p.1}
  have hD : IsClosed D :=
    (hS.preimage continuous_snd).inter (isClosed_eq (hπ.comp continuous_snd) continuous_fst)
  obtain ⟨f, hf, hmem⟩ := ProbCompactCompletion.proof (N → X) (ι → X) D hD
  have himage : Prod.fst '' D = π '' S := by
    ext y
    constructor
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
      exact ⟨p.2, h1, h2⟩
    · rintro ⟨V, hV, rfl⟩
      exact ⟨(π V, V), ⟨hV, rfl⟩, rfl⟩
  have hmeas : MeasurableSet (Prod.fst '' D) := by
    rw [himage]
    exact (hS.isCompact.image hπ).isClosed.measurableSet
  let g : (N → X) → ℝ := fun y => if h : y ∈ Prod.fst '' D then H (f ⟨y, h⟩) else 0
  have hg : Measurable g :=
    Measurable.dite (s := Prod.fst '' D) (hH.comp hf) measurable_const hmeas
  refine ⟨g ∘ π, hg.comp hπ.measurable, fun q => ?_, fun q q' h => ?_, fun V hV => ?_⟩
  · simp only [Function.comp_apply, g]
    split_ifs
    · exact hHB _
    · simpa using hB
  · have : π q = π q' := funext fun x => h x.property
    simp only [Function.comp_apply, this]
  · have hy : π V ∈ Prod.fst '' D := by
      rw [himage]; exact ⟨V, hV, rfl⟩
    have hsel := hmem ⟨π V, hy⟩
    simp only [Function.comp_apply, g, dite_eq_left hy]
    refine hloc V hV _ hsel.1 fun x hx => ?_
    exact (congrFun hsel.2 ⟨x, hx⟩).symm

end SigmaModel
