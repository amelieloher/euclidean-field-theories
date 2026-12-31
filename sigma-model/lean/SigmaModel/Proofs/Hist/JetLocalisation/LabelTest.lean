module

public import SigmaModel.Proofs.Hist.JetLocalisation.LabelTerm

/-! Reindex the short tests on subsets in the factorisation, P2:L2280–2282. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact MeasureTheory

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m k : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}

omit [NeZero R] in
theorem insertionTerm_labelled (E L : Set d.Word) (r : State X Y n)
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (γ : d.Collection)
    (A : Finset (Fin m)) (P : Finpartition (Finset.univ \ A)) :
    insertionTerm d E L r I v γ P = labelledTerm E L r I v γ A P := rfl

@[expose] noncomputable def labelledTest (E L : Set d.Word) (r : State X Y n)
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (γ : d.Collection)
    (S : Finset (Fin m)) : ℝ :=
  ∑ A ∈ S.powerset, ∑ P : Finpartition (S \ A), labelledTerm E L r I v γ A P

omit [NeZero R] in
theorem insertionTest_labelled (E L : Set d.Word) (r : State X Y n)
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) {γ : d.Collection}
    (hγ : d.active E r γ) :
    insertionTest d E L r I v γ = labelledTest E L r I v γ Finset.univ := by
  rw [insertionTest, ite_eq_left hγ]
  rfl

omit [NeZero R] in
theorem labelledTest_map (E L : Set d.Word) (r : State X Y n)
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (γ : d.Collection)
    (e : Fin k ↪o Fin m) (S : Finset (Fin k))
    (hfin : IsFiniteMeasure (historyReference (rules := d.rules) (budget := d.budget) d.cap)) :
    labelledTest E L r (I ∘ e) (v ∘ e) γ S =
      labelledTest E L r I v γ (S.map e.toEmbedding) := by
  classical
  unfold labelledTest
  have hp : (S.map e.toEmbedding).powerset = S.powerset.image (Finset.map e.toEmbedding) := by
    calc
      _ = (S.image e.toEmbedding).powerset := by rw [Finset.map_eq_image]
      _ = S.powerset.image (fun U => U.image e.toEmbedding) := Finset.powerset_image
      _ = _ := Finset.image_congr (fun U _ => (Finset.map_eq_image _ U).symm)
  rw [hp, Finset.sum_image]
  · refine Finset.sum_congr rfl fun A _ => ?_
    conv_rhs => rw [← Finset.map_sdiff]
    refine Fintype.sum_equiv (partitionMapEquiv e.toEmbedding (S \ A)) _ _ ?_
    intro P
    exact labelledTerm_map e γ A (S \ A) P hfin
  · exact fun _ _ _ _ h => Finset.map_injective _ h

end SigmaModel.HistoryJetLocalisation
