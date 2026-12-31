module

public import SigmaModel.Proofs.Hist.JetLocalisation.PartitionSplit
public import SigmaModel.Proofs.Hist.JetLocalisation.LabelTerm
import SigmaModel.Proofs.Hist.JetInsertion.Local

/-! Splitting the marked tuples and their product measures, P2:L2278–2282. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact MeasureTheory HistoryJetInsertion

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {A D : Finset (Fin m)}

@[expose] def mergePartEquiv (h : Disjoint A D) (P : Finpartition A) (Q : Finpartition D) :
    P.parts ⊕ Q.parts ≃ (mergePartitions h P Q).parts :=
  Equiv.Finset.union P.parts Q.parts (mergePartitions_parts_disjoint h P Q)

@[simp]
theorem mergePartEquiv_inl_val (h : Disjoint A D) (P : Finpartition A) (Q : Finpartition D)
    (K : P.parts) : (mergePartEquiv h P Q (.inl K)).val = K.val := rfl

@[simp]
theorem mergePartEquiv_inr_val (h : Disjoint A D) (P : Finpartition A) (Q : Finpartition D)
    (K : Q.parts) : (mergePartEquiv h P Q (.inr K)).val = K.val := rfl

/-- The left and right marked tuples give all marks of the merged partition. -/
@[expose] noncomputable def mergeTuples (h : Disjoint A D) (P : Finpartition A)
    (Q : Finpartition D) :
    ((P.parts → d.Word) × (Q.parts → d.Word)) ≃ᵐ ((mergePartitions h P Q).parts → d.Word) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : P.parts ⊕ Q.parts => d.Word)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : (mergePartitions h P Q).parts => d.Word)
      (mergePartEquiv h P Q))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
omit [Fintype J] [LinearOrder J] in
theorem mergeTuples_preserving (h : Disjoint A D) (P : Finpartition A) (Q : Finpartition D)
    (μ : Measure d.Word) [SigmaFinite μ] :
    MeasurePreserving (mergeTuples h P Q)
      ((Measure.pi (fun _ : P.parts => μ)).prod (Measure.pi (fun _ : Q.parts => μ)))
      (Measure.pi (fun _ : (mergePartitions h P Q).parts => μ)) :=
  (measurePreserving_piCongrLeft (fun _ => μ) (mergePartEquiv h P Q)).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : P.parts ⊕ Q.parts => μ))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [LinearOrder J] [NeZero R] in
@[simp]
theorem mergeTuples_inl (h : Disjoint A D) (P : Finpartition A) (Q : Finpartition D)
    (g : P.parts → d.Word) (f : Q.parts → d.Word) (K : P.parts) :
    mergeTuples h P Q (g, f) (mergePartEquiv h P Q (.inl K)) = g K := by
  unfold mergeTuples
  rw [MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply,
    MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [LinearOrder J] [NeZero R] in
@[simp]
theorem mergeTuples_inr (h : Disjoint A D) (P : Finpartition A) (Q : Finpartition D)
    (g : P.parts → d.Word) (f : Q.parts → d.Word) (K : Q.parts) :
    mergeTuples h P Q (g, f) (mergePartEquiv h P Q (.inr K)) = f K := by
  unfold mergeTuples
  rw [MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply,
    MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  rfl

private theorem extend_split {ι κ ν J W : Type*} (e : ι ⊕ κ ≃ ν) (j : ν ↪ J)
    (x : ν → W) (g : ι → W) (f : κ → W) (γ : J → W)
    (h₁ : ∀ K, x (e (.inl K)) = g K) (h₂ : ∀ K, x (e (.inr K)) = f K) :
    Function.extend j x γ =
      Function.extend (fun K => j (e (.inr K))) f
        (Function.extend (fun K => j (e (.inl K))) g γ) := by
  let ja : ι ↪ J :=
    (Function.Embedding.inl : ι ↪ ι ⊕ κ).trans (e.toEmbedding.trans j)
  let jd : κ ↪ J :=
    (Function.Embedding.inr : κ ↪ ι ⊕ κ).trans (e.toEmbedding.trans j)
  change Function.extend j x γ = Function.extend jd f (Function.extend ja g γ)
  funext t
  by_cases ht : ∃ i, j i = t
  · obtain ⟨i, rfl⟩ := ht
    obtain ⟨K | K, rfl⟩ := e.surjective i
    · have ht' : ¬ ∃ L, jd L = ja K := by
        rintro ⟨L, hL⟩
        exact Sum.inr_ne_inl (e.injective (j.injective hL))
      change Function.extend j x γ (j (e (.inl K))) =
        Function.extend jd f (Function.extend ja g γ) (ja K)
      rw [Function.extend_apply' _ _ _ ht', ja.injective.extend_apply, j.injective.extend_apply]
      exact h₁ K
    · change Function.extend j x γ (j (e (.inr K))) =
        Function.extend jd f (Function.extend ja g γ) (jd K)
      rw [jd.injective.extend_apply, j.injective.extend_apply]
      exact h₂ K
  · have hta : ¬ ∃ K, ja K = t := fun ⟨K, hK⟩ => ht ⟨e (.inl K), hK⟩
    have htd : ¬ ∃ K, jd K = t := fun ⟨K, hK⟩ => ht ⟨e (.inr K), hK⟩
    rw [Function.extend_apply' _ _ _ ht, Function.extend_apply' _ _ _ htd,
      Function.extend_apply' _ _ _ hta]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem insertMany_merge (h : Disjoint A D) (P : Finpartition A) (Q : Finpartition D)
    (g : P.parts → d.Word) (f : Q.parts → d.Word) (γ : d.Collection)
    (j : (mergePartitions h P Q).parts ↪ J)
    (hj : ∀ i, mergeTuples h P Q (g, f) i ∈ slotSet d (j i)) :
    insertMany d (mergeTuples h P Q (g, f)) γ = insertMany d f (insertMany d g γ) := by
  let e := mergePartEquiv h P Q
  let ja : P.parts ↪ J :=
    (Function.Embedding.inl : P.parts ↪ P.parts ⊕ Q.parts).trans (e.toEmbedding.trans j)
  let jd : Q.parts ↪ J :=
    (Function.Embedding.inr : Q.parts ↪ P.parts ⊕ Q.parts).trans (e.toEmbedding.trans j)
  have hja (K : P.parts) : g K ∈ slotSet d (ja K) := by
    have he := hj (e (.inl K))
    rw [show mergeTuples h P Q (g, f) (e (.inl K)) = g K from mergeTuples_inl h P Q g f K] at he
    exact he
  have hjd (K : Q.parts) : f K ∈ slotSet d (jd K) := by
    have he := hj (e (.inr K))
    rw [show mergeTuples h P Q (g, f) (e (.inr K)) = f K from mergeTuples_inr h P Q g f K] at he
    exact he
  rw [insertMany_eq_extend _ γ j hj, insertMany_eq_extend f _ jd hjd,
    insertMany_eq_extend g γ ja hja]
  exact extend_split e j (Sum.inr ∘ mergeTuples h P Q (g, f)) (Sum.inr ∘ g) (Sum.inr ∘ f) γ
    (fun K => congrArg Sum.inr (mergeTuples_inl h P Q g f K))
    (fun K => congrArg Sum.inr (mergeTuples_inr h P Q g f K))

end SigmaModel.HistoryJetLocalisation
