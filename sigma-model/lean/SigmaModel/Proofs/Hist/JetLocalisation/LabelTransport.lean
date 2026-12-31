module

public import SigmaModel.Proofs.Hist.JetLocalisation.PartitionMap
public import SigmaModel.Proofs.Hist.Log.Tools
public import SigmaModel.Proofs.Hist.JetInsertion.Palm
import SigmaModel.Proofs.Hist.JetInsertion.Local

/-! Occurrence labels and insertion tuples under reindexing, P2:L2220 and P2:L2278–2282. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact MeasureTheory

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m k : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}

omit [NeZero R] in
theorem subsetJet_reindex (e : Fin k ↪o Fin m) (f : State X Y n → ℝ)
    (r : State X Y n) (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (K : Finset (Fin k)) :
    subsetJet f r (I ∘ e) (v ∘ e) K = subsetJet f r I v (K.map e.toEmbedding) := by
  rw [HistLog.subsetJet_comp f r I v _ (e ∘ K.orderEmbOfFin rfl)
    (e.strictMono.comp (K.orderEmbOfFin rfl).strictMono)
    (fun i => Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem K rfl i, rfl⟩)
    (Finset.card_map _)]
  rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem jetSites_reindex (e : Fin k ↪ Fin m) (I : Fin m → X ⊕ Y) (K : Finset (Fin k)) :
    jetSites d (I ∘ e) K = jetSites d I (K.map e) := by
  unfold jetSites
  rw [Finset.map_eq_image, Finset.image_image]
  rfl

/-- The parts of the reindexed partition correspond to those of the original partition. -/
@[expose] noncomputable def mapPartEquiv {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : ι ↪ κ) {A : Finset ι} (Q : Finpartition A) : Q.parts ≃ (mapPartition e Q).parts :=
  Equiv.ofBijective (fun K => ⟨K.val.map e, Finset.mem_image_of_mem _ K.property⟩) (by
    constructor
    · intro K L h
      exact Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h))
    · intro K
      obtain ⟨L, hL, h⟩ := Finset.mem_image.mp K.property
      exact ⟨⟨L, hL⟩, Subtype.ext h⟩)

@[simp]
theorem mapPartEquiv_val {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : ι ↪ κ) {A : Finset ι} (Q : Finpartition A) (K : Q.parts) :
    (mapPartEquiv e Q K).val = K.val.map e := rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem insertMany_reindex {S : Finset (Finset (Fin m))} {T : Finset (Finset (Fin k))}
    (e : S ≃ T) (g : T → d.Word) (γ : d.Collection)
    (hg : ∀ i, (g i).IsHistory d.cap)
    (hp : ∀ i j, i ≠ j → (g i).compatible (g j)) :
    insertMany d (g ∘ e) γ = insertMany d g γ := by
  classical
  let a (i : T) := (g i).1.failures.min' (hg i).2.1.1
  have ha (i : T) : a i ∈ (g i).1.failures := Finset.min'_mem _ _
  let s : T ↪ J := ⟨a, fun i j h => by
    by_contra hne
    exact Finset.disjoint_left.mp (hp i j hne)
      (HistoryJetInsertion.failures_subset (hg i) (ha i))
      (h ▸ HistoryJetInsertion.failures_subset (hg j) (ha j))⟩
  have hs (i : T) : g i ∈ HistoryJetInsertion.slotSet d (s i) :=
    ⟨ha i, fun j hj => Finset.min'_le _ _ hj⟩
  unfold Function.comp
  rw [HistoryJetInsertion.insertMany_eq_extend _ _ (e.toEmbedding.trans s) (fun i => hs (e i)),
    HistoryJetInsertion.insertMany_eq_extend _ _ s hs]
  funext j
  by_cases hj : ∃ i, s i = j
  · obtain ⟨i, rfl⟩ := hj
    have he : (e.toEmbedding.trans s) (e.symm i) = s i := by simp
    rw [← he, Function.Injective.extend_apply (e.toEmbedding.trans s).injective, he,
      Function.Injective.extend_apply s.injective]
    simp
  · have hj' : ¬ ∃ i, (e.toEmbedding.trans s) i = j :=
      fun ⟨i, hi⟩ => hj ⟨e i, hi⟩
    rw [Function.extend_apply' _ _ _ hj', Function.extend_apply' _ _ _ hj]

end SigmaModel.HistoryJetLocalisation
