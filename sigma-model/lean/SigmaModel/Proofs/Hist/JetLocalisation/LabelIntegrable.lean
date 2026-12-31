module

public import SigmaModel.Proofs.Hist.JetLocalisation.LabelTest
public import SigmaModel.Proofs.Hist.JetInsertion.Weight
import all SigmaModel.Proofs.Hist.JetLocalisation.CompareTests

/-! Integrability for summands indexed by a subset of the occurrence labels, P2:L2280–2282. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact MeasureTheory HistoryJetInsertion

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}

private theorem map_label_subset {A T : Finset (Fin m)} (hT : T ⊆ A) :
    ∃ U : Finset (Fin A.card), U.map (A.orderEmbOfFin rfl).toEmbedding = T := by
  let e := (A.orderEmbOfFin rfl).toEmbedding
  refine ⟨Finset.univ.filter (fun i => e i ∈ T), ?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact (Finset.mem_filter.mp hj).2
  · intro hi
    have he : i ∈ Set.range (A.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hT hi
    obtain ⟨j, rfl⟩ := he
    exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩

theorem labelledIntegrand_integrable (S : Setup d)
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (hv : ∀ i, ‖v i‖ ≤ 1) (hm : m ≤ 9)
    {E L : Set d.Word} (hE : MeasurableSet E) (hL : MeasurableSet L)
    {γ : d.Collection} (ha : d.active E S.r₀ γ) {A T : Finset (Fin m)} (hT : T ⊆ A)
    (P : Finpartition (A \ T)) :
    Integrable (labelledIntegrand E L S.r₀ I v γ T P)
      (Measure.pi (fun _ : P.parts => historyReference (rules := d.rules)
        (budget := d.budget) d.cap)) := by
  classical
  let e := A.orderEmbOfFin rfl
  obtain ⟨U, hU⟩ := map_label_subset hT
  have hCard : A.card ≤ 9 := (Finset.card_le_univ A).trans (by simpa using hm)
  have heq : (Finset.univ \ U).map e.toEmbedding = A \ T := by
    rw [Finset.map_sdiff, HistLog.map_univ_orderEmb, hU]
  revert P
  rw [← heq, ← hU]
  intro P
  have hsurj := (partitionMapEquiv e.toEmbedding (Finset.univ \ U)).surjective
  obtain ⟨Q, rfl⟩ := hsurj P
  let μ := historyReference (rules := d.rules) (budget := d.budget) d.cap
  have : IsFiniteMeasure μ := isFiniteMeasure_historyReference S.props
  let a := mapPartEquiv e.toEmbedding Q
  let ep := MeasurableEquiv.piCongrLeft (fun _ : (mapPartition e.toEmbedding Q).parts => d.Word) a
  have hm₁ : MeasurePreserving ep (Measure.pi fun _ : Q.parts => μ)
      (Measure.pi fun _ : (mapPartition e.toEmbedding Q).parts => μ) :=
    measurePreserving_piCongrLeft (fun _ => μ) a
  apply (hm₁.integrable_comp_emb ep.measurableEmbedding).mp
  have h := integrable_permittedIntegrand S (I ∘ e) (v ∘ e) (fun i => hv _) hCard
    hE hL ha U Q
  rw [permittedIntegrand_eq] at h
  refine h.congr (ae_of_all _ fun g => ?_)
  have ha' : ep g ∘ a = g := by funext K; simp [ep, MeasurableEquiv.piCongrLeft]
  change labelledIntegrand E L S.r₀ (I ∘ e) (v ∘ e) γ U Q g =
    labelledIntegrand E L S.r₀ I v γ (U.map e.toEmbedding) (mapPartition e.toEmbedding Q) (ep g)
  rw [← labelledIntegrand_map e γ U (Finset.univ \ U) Q (ep g), ha']

end SigmaModel.HistoryJetLocalisation
