module

public import SigmaModel.Statements.Hist.Symmetry
public import SigmaModel.Proofs.Hist.Symmetry.MeasurableSigma

/-! # HistorySymmetry: relabeling the history words (P2:L1781–1785, L1837, L1864). -/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistorySymmetry

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} (s : StepSymmetry d)

def shapeEquiv {D : ℕ} (e : J ≃ J) : Shape J D ≃ Shape J D where
  toFun t := (t.1.map e.toEmbedding, ⟨t.2.1, fun i => (e (t.2.2 i).1, (t.2.2 i).2)⟩)
  invFun t := (t.1.map e.symm.toEmbedding, ⟨t.2.1, fun i => (e.symm (t.2.2 i).1, (t.2.2 i).2)⟩)
  left_inv := by
    rintro ⟨A, m, w⟩
    simp [Finset.map_map]
  right_inv := by
    rintro ⟨A, m, w⟩
    simp [Finset.map_map]

omit [Fintype J] [LinearOrder J] in
@[simp] theorem shapeEquiv_initial {D : ℕ} (e : J ≃ J) (t : Shape J D) :
    (shapeEquiv e t).1 = t.1.map e.toEmbedding := rfl

omit [Fintype J] [LinearOrder J] in
@[simp] theorem shapeEquiv_size {D : ℕ} (e : J ≃ J) (t : Shape J D) :
    (shapeEquiv e t).2.1 = t.2.1 := rfl

omit [Fintype J] [LinearOrder J] in
@[simp] theorem shapeEquiv_letter {D : ℕ} (e : J ≃ J) (t : Shape J D) (i : Fin t.2.1.val) :
    (shapeEquiv e t).2.2 i = (e (t.2.2 i).1, (t.2.2 i).2) := rfl

def wordFibreEquiv (t : Shape J d.budget) :
    ((t.1 → ℝ) × Marks d.rules t) ≃ᵐ
      (((shapeEquiv s.label t).1 → ℝ) × Marks d.rules (shapeEquiv s.label t)) :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (t.1.equivMap s.label.toEmbedding)).prodCongr
    (MeasurableEquiv.piCongrRight fun i =>
      (MeasurableEquiv.refl Unit).sumCongr (s.mark (t.2.2 i).1))

def wordEquiv : d.Word ≃ᵐ d.Word :=
  measurableSigmaCongr (shapeEquiv s.label) (wordFibreEquiv s)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [NeZero R] in
@[simp] theorem wordEquiv_shape (g : d.Word) : (wordEquiv s g).1 = shapeEquiv s.label g.1 := rfl

def attemptRelabel (a : Attempt d.rules) : Attempt d.rules :=
  ⟨s.label a.1, a.2.map (s.mark a.1)⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [NeZero R] in
@[simp] theorem wordEquiv_attempt (g : d.Word) (i : Fin g.1.2.1.val) :
    (wordEquiv s g).attempt i = attemptRelabel s (g.attempt i) := by
  change Sigma.mk (β := fun j => Option (d.rules j).Mark) (s.label (g.1.2.2 i).1)
    (((MeasurableEquiv.refl Unit).sumCongr (s.mark (g.1.2.2 i).1)) (g.2.2 i)).getRight? = _
  cases h : g.2.2 i <;>
    simp [Word.attempt, attemptRelabel, h, MeasurableEquiv.sumCongr, Equiv.sumCongr]
  rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem neighbours_relabel (hs : s.Valid d) (j : J) :
    neighbours d.rules (s.label j) = (neighbours d.rules j).map s.label.toEmbedding := by
  classical
  ext k
  obtain ⟨k, rfl⟩ := s.label.surjective k
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, neighbours, Finset.mem_insert,
    Finset.mem_filter, Finset.mem_univ, true_and, EmbeddingLike.apply_eq_iff_eq]
  unfold adjacent
  rw [(hs.2.2.1 j).1, (hs.2.2.1 k).1, ← Finset.map_inter, ← Finset.map_empty s.block.toEmbedding]
  simp

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [NeZero R] in
theorem attempts_relabel (g : d.Word) :
    (wordEquiv s g).attempts = g.attempts.map (attemptRelabel s) := by
  rw [Word.attempts, Word.attempts, List.map_ofFn]
  exact congrArg List.ofFn (funext (wordEquiv_attempt s g))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem pending_relabel (hs : s.Valid d) (g : d.Word) (k : ℕ) :
    (wordEquiv s g).pending k = (g.pending k).map s.label.toEmbedding := by
  classical
  have step (a : Attempt d.rules) (A : Finset J) :
      (match (attemptRelabel s a).2 with
      | none => (A.map s.label.toEmbedding).erase (attemptRelabel s a).1
      | some _ => A.map s.label.toEmbedding ∪
        (neighbours d.rules (attemptRelabel s a).1 ∩ (wordEquiv s g).1.1)) =
      (match a.2 with
      | none => A.erase a.1
      | some _ => A ∪ (neighbours d.rules a.1 ∩ g.1.1)).map s.label.toEmbedding := by
    rcases a with ⟨j, m⟩
    cases m <;> simp [attemptRelabel, neighbours_relabel s hs, Finset.map_erase,
      Finset.map_union, Finset.map_inter]
  simp only [Word.pending, attempts_relabel, ← List.map_take, List.foldl_map]
  generalize g.attempts.take k = l
  suffices aux : ∀ A : Finset J,
      l.foldl (fun A a => match (attemptRelabel s a).2 with
        | none => A.erase (attemptRelabel s a).1
        | some _ => A ∪ (neighbours d.rules (attemptRelabel s a).1 ∩ (wordEquiv s g).1.1))
        (A.map s.label.toEmbedding) =
      (l.foldl (fun A a => match a.2 with
        | none => A.erase a.1
        | some _ => A ∪ (neighbours d.rules a.1 ∩ g.1.1)) A).map s.label.toEmbedding by
    have h := aux g.1.1
    simp only [wordEquiv_shape, shapeEquiv_initial] at h ⊢
    convert h using 3
    · rename_i A
      funext a
      cases (attemptRelabel s a).2 <;> rfl
    · funext A a
      cases a.2 <;> rfl
  induction l with
  | nil => intro A; rfl
  | cons a l ih =>
    intro A
    simp only [List.foldl_cons]
    rw [step]
    exact ih _

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem pending_subset_initial (g : d.Word) (k : ℕ) : g.pending k ⊆ g.1.1 := by
  rw [Word.pending]
  generalize g.attempts.take k = l
  suffices h : ∀ A : Finset J, A ⊆ g.1.1 →
      l.foldl (fun A a => match a.2 with
        | none => A.erase a.1
        | some _ => A ∪ (neighbours d.rules a.1 ∩ g.1.1)) A ⊆ g.1.1 by
    have h' := h g.1.1 (Finset.Subset.refl _)
    convert h' using 2
    funext A a
    cases a.2 <;> rfl
  induction l with
  | nil => exact fun _ hA => hA
  | cons a l ih =>
    intro A hA
    apply ih
    rcases a with ⟨j, m⟩
    cases m with
    | none => exact (Finset.erase_subset _ _).trans hA
    | some _ =>
      classical
      exact Finset.union_subset hA Finset.inter_subset_right

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [NeZero R] in
theorem priority_relabel (g : d.Word) (j : J) :
    (wordEquiv s g).priority (s.label j) = g.priority j := by
  rw [Word.priority, Word.priority]
  split
  next h =>
    have hj : j ∈ g.1.1 := by simpa using h
    rw [dite_eq_left hj]
    let e := g.1.1.equivMap s.label.toEmbedding
    change (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e) g.2.1 ⟨s.label j, h⟩ = _
    have he : e ⟨j, hj⟩ = ⟨s.label j, h⟩ := Subtype.ext rfl
    rw [← he, MeasurableEquiv.piCongrLeft_apply_apply]
  next h =>
    have hj : j ∉ g.1.1 := fun hj => h (by simpa)
    rw [dite_eq_right hj]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem wordValid_relabel (hs : s.Valid d) (g : d.Word)
    (ht : Function.Injective g.2.1) : (wordEquiv s g).Valid ↔ g.Valid := by
  classical
  have hstrict (a k : J) (ha : a ∈ g.1.1) (hk : k ∈ g.1.1) :
      g.priority a < g.priority k ∨ (g.priority a = g.priority k ∧ s.label a ≤ s.label k) ↔
      g.priority a < g.priority k ∨ (g.priority a = g.priority k ∧ a ≤ k) := by
    by_cases h : g.priority a = g.priority k
    · have he : a = k := congrArg Subtype.val (ht (by simpa [Word.priority, ha, hk] using h))
      subst k
      simp
    · simp [h]
  have hlast : (wordEquiv s g).pending g.1.2.1.val = ∅ ↔ g.pending g.1.2.1.val = ∅ := by
    rw [pending_relabel s hs]
    simp
  have hb : (∀ j ∈ (wordEquiv s g).1.1,
      0 ≤ (wordEquiv s g).priority j ∧ (wordEquiv s g).priority j ≤ 1) ↔
      ∀ j ∈ g.1.1, 0 ≤ g.priority j ∧ g.priority j ≤ 1 := by
    simp only [wordEquiv_shape, shapeEquiv_initial, Finset.forall_mem_map, Equiv.toEmbedding_apply,
      priority_relabel]
  have hstep (i : Fin g.1.2.1.val) :
      (let a := (wordEquiv s g).attempt i
       let A := (wordEquiv s g).pending i.val
       a.1 ∈ A ∧ (a.2.isSome = ((wordEquiv s g).1.2.2 i).2) ∧
         (∀ k ∈ A, (wordEquiv s g).priority a.1 < (wordEquiv s g).priority k ∨
           ((wordEquiv s g).priority a.1 = (wordEquiv s g).priority k ∧ a.1 ≤ k))) ↔
      (let a := g.attempt i
       let A := g.pending i.val
       a.1 ∈ A ∧ a.2.isSome = (g.1.2.2 i).2 ∧
         ∀ k ∈ A, g.priority a.1 < g.priority k ∨
           (g.priority a.1 = g.priority k ∧ a.1 ≤ k)) := by
    dsimp only
    rw [wordEquiv_attempt, pending_relabel s hs]
    simp only [attemptRelabel, wordEquiv_shape, shapeEquiv_letter, Finset.mem_map_equiv,
      Equiv.symm_apply_apply, Option.isSome_map, priority_relabel]
    apply and_congr_right
    intro ha
    refine and_congr_right' ?_
    rw [← s.label.forall_congr_right]
    simp only [Equiv.symm_apply_apply, priority_relabel]
    exact forall_congr' fun k => imp_congr_right fun hk =>
      hstrict _ _ (pending_subset_initial g _ ha) (pending_subset_initial g _ hk)
  exact and_congr hb (and_congr (forall_congr' hstep) hlast)

omit [Fintype J] in
theorem failures_relabel {D : ℕ} (e : J ≃ J) (t : Shape J D) :
    (shapeEquiv e t).failures = t.failures.map e.toEmbedding := by
  classical
  unfold Shape.failures
  rw [Finset.map_eq_image, Finset.image_image]
  rfl

omit [Fintype J] [LinearOrder J] in
theorem count_relabel {D : ℕ} (e : J ≃ J) (t : Shape J D) :
    (shapeEquiv e t).count = t.count := rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem neighbourhood_relabel (hs : s.Valid d) (A : Finset J) :
    Hist.neighbourhood d.rules (A.map s.label.toEmbedding) =
      (Hist.neighbourhood d.rules A).map s.label.toEmbedding := by
  classical
  ext j
  obtain ⟨j, rfl⟩ := s.label.surjective j
  simp only [Hist.neighbourhood, Finset.mem_biUnion, Finset.mem_map_equiv,
    Equiv.symm_apply_apply]
  constructor
  · rintro ⟨k, hk, hjk⟩
    obtain ⟨k, rfl⟩ := s.label.surjective k
    exact ⟨k, by simpa using hk, by simpa [neighbours_relabel s hs] using hjk⟩
  · rintro ⟨k, hk, hjk⟩
    exact ⟨s.label k, by simpa, by simpa [neighbours_relabel s hs]⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem connected_relabel (hs : s.Valid d) (A : Finset J) :
    connected d.rules (A.map s.label.toEmbedding) ↔ connected d.rules A := by
  have hsquare (a b : J) :
      squareAdjacent d.rules (s.label a) (s.label b) ↔ squareAdjacent d.rules a b := by
    classical
    simp only [squareAdjacent, neighbours_relabel s hs, ← Finset.map_inter, Finset.map_nonempty]
  have hstep (a b : J) :
      (s.label a ∈ A.map s.label.toEmbedding ∧ s.label b ∈ A.map s.label.toEmbedding ∧
        squareAdjacent d.rules (s.label a) (s.label b)) ↔
      (a ∈ A ∧ b ∈ A ∧ squareAdjacent d.rules a b) := by simp [hsquare]
  constructor
  · rintro ⟨hA, h⟩
    refine ⟨Finset.map_nonempty.mp hA, fun a ha b hb => ?_⟩
    have hab := h (s.label a) (by simpa) (s.label b) (by simpa)
    have hh := hab.lift s.label.symm (fun i j hij => by
      obtain ⟨i, rfl⟩ := s.label.surjective i
      obtain ⟨j, rfl⟩ := s.label.surjective j
      simpa only [Function.onFun, Equiv.symm_apply_apply] using (hstep i j).mp hij)
    simpa only [Function.onFun, Equiv.symm_apply_apply] using hh
  · rintro ⟨hA, h⟩
    refine ⟨Finset.map_nonempty.mpr hA, fun a ha b hb => ?_⟩
    obtain ⟨a, rfl⟩ := s.label.surjective a
    obtain ⟨b, rfl⟩ := s.label.surjective b
    exact (h a (by simpa using ha) b (by simpa using hb)).lift s.label
      (fun i j hij => (hstep i j).mpr hij)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem isHistory_relabel (hs : s.Valid d) (g : d.Word) (ht : Function.Injective g.2.1) :
    (wordEquiv s g).IsHistory d.cap ↔ g.IsHistory d.cap := by
  simp only [Word.IsHistory, wordValid_relabel s hs g ht, wordEquiv_shape, failures_relabel,
    connected_relabel s hs, shapeEquiv_initial, neighbourhood_relabel s hs, count_relabel,
    Finset.map_inj]

end

end SigmaModel.HistorySymmetry






