module

public import SigmaModel.Proofs.Hist.Symmetry.State
public import SigmaModel.Proofs.Hist.Symmetry.Words

/-! # HistorySymmetry: inverse words, cutoffs and local weights (P2:L1787–1795, L1853–1864). -/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistorySymmetry

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} (s : StepSymmetry d)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [NeZero R] in
theorem inverseAttempt_relabel (hs : s.Valid d) (a : Attempt d.rules) (r : State X Y n) :
    (attemptMap (attemptRelabel s a)).symm (s.act d r) =
      s.act d ((attemptMap a).symm r) := by
  rcases a with ⟨j, m⟩
  cases m
  · rfl
  · exact inverse_act s hs j _ r

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [NeZero R] in
private theorem undoList_relabel (hs : s.Valid d) (l : List (Attempt d.rules)) (r : State X Y n) :
    (l.map (attemptRelabel s)).foldl (fun z a => (attemptMap a).symm z) (s.act d r) =
      s.act d (l.foldl (fun z a => (attemptMap a).symm z) r) := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldl_cons, inverseAttempt_relabel s hs]
    exact ih _

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [NeZero R] in
theorem wordUndo_relabel (hs : s.Valid d) (g : d.Word) (r : State X Y n) :
    (wordEquiv s g).undo (s.act d r) = s.act d (g.undo r) := by
  rw [Word.undo, Word.undo, attempts_relabel, ← List.map_reverse]
  exact undoList_relabel s hs _ r

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [NeZero R] in
theorem preTest_relabel (hs : s.Valid d) (g : d.Word) (r : State X Y n) (i : ℕ) :
    d.preTest (wordEquiv s g) (s.act d r) i = s.act d (d.preTest g r i) := by
  rw [StepData.preTest, StepData.preTest, attempts_relabel, ← List.map_drop, ← List.map_reverse]
  exact undoList_relabel s hs _ r

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [NeZero R] in
theorem attemptDensity_relabel (hs : s.Valid d) (g : d.Word) (r : State X Y n)
    (i : Fin g.1.2.1.val) :
    d.attemptDensity (wordEquiv s g) (s.act d r) i = d.attemptDensity g r i := by
  let F (a : Attempt d.rules) (q : State X Y n) :=
    a.2.elim ((d.rules a.1).pass q) (fun m => (d.rules a.1).fail (q, m))
  have hF (g' : d.Word) (i' : Fin g'.1.2.1.val) (r' : State X Y n) :
      d.attemptDensity g' r' i' = F (g'.attempt i') (d.preTest g' r' i'.val) := by
    unfold StepData.attemptDensity F
    split <;> rename_i h <;> rw [h] <;> rfl
  rw [hF (wordEquiv s g) i (s.act d r), hF g i r, preTest_relabel s hs]
  have h (a : Attempt d.rules) (q : State X Y n) :
      F (attemptRelabel s a) (s.act d q) = F a q := by
    rcases a with ⟨j, m⟩
    cases m with
    | none => exact (hs.2.2.2.2.2.2.2.2 j q).1
    | some m => exact ((hs.2.2.2.2.2.2.2.2 j q).2 m).1
  exact (congrArg (fun a => F a (s.act d (d.preTest g r i.val)))
    (wordEquiv_attempt s g i)).trans (h _ _)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [NeZero R] in
theorem last_relabel (g : d.Word) (i : Fin g.1.2.1.val) :
    d.last (wordEquiv s g) i ↔ d.last g i := by
  change (∀ j : Fin g.1.2.1.val, i < j →
    ((wordEquiv s g).attempt j).1 ≠ ((wordEquiv s g).attempt i).1) ↔ _
  have he (j : Fin g.1.2.1.val) :
      ((wordEquiv s g).attempt j).1 = s.label (g.attempt j).1 :=
    congrArg Sigma.fst (wordEquiv_attempt s g j)
  simp only [he, StepData.last]
  exact forall_congr' fun _ => imp_congr_right fun _ => not_congr s.label.injective.eq_iff

theorem wordJacobian_relabel {C c₀ cPath : ℝ} {P : ℕ} (hn : 0 < n)
    (hp : RuleProperties d C P c₀ cPath) (hm : RuleSmooth d C P) (hs : s.Valid d)
    (g : d.Word) (r : State X Y n) :
    d.jacobian (wordEquiv s g) (s.act d r) = d.jacobian g r := by
  let F (a : Attempt d.rules) (q : State X Y n) := a.2.elim 1 (fun m => d.invJac a.1 m q)
  have hF (g' : d.Word) (r' : State X Y n) :
      d.jacobian g' r' = ∏ i : Fin g'.1.2.1.val,
        F (g'.attempt i) (d.preTest g' r' (i.val + 1)) := by
    unfold StepData.jacobian
    apply Finset.prod_congr rfl
    intro i _
    unfold F
    split <;> rename_i h <;> rw [h] <;> rfl
  rw [hF, hF]
  have h (a : Attempt d.rules) (q : State X Y n) :
      F (attemptRelabel s a) (s.act d q) = F a q := by
    rcases a with ⟨j, m⟩
    cases m with
    | none => rfl
    | some m => exact inverseJac_act s hn hp hm hs j m q
  change (∏ i : Fin g.1.2.1.val, F ((wordEquiv s g).attempt i)
    (d.preTest (wordEquiv s g) (s.act d r) (i.val + 1))) = _
  apply Finset.prod_congr rfl
  intro i _
  rw [preTest_relabel s hs]
  exact (congrArg (fun a => F a (s.act d (d.preTest g r (i.val + 1))))
    (wordEquiv_attempt s g i)).trans (h _ _)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [NeZero R] in
theorem moving_relabel (hs : s.Valid d) (g : d.Word) :
    (wordEquiv s g).moving = g.moving.map s.block.toEmbedding := by
  classical
  unfold Word.moving
  rw [wordEquiv_shape, failures_relabel]
  ext z
  obtain ⟨z, rfl⟩ := s.block.surjective z
  simp only [Finset.mem_biUnion, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨j, hj, hz⟩
    refine ⟨s.label.symm j, hj, ?_⟩
    obtain ⟨j, rfl⟩ := s.label.surjective j
    simpa [(hs.2.2.1 j).2.1] using hz
  · rintro ⟨j, hj, hz⟩
    exact ⟨s.label j, by simpa, by simpa [(hs.2.2.1 j).2.1]⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [NeZero R] in
theorem cutoff_relabel (hs : s.Valid d) (z : X ⊕ Y) (r : State X Y n) :
    d.cutoff (s.fine.sumCongr s.observation z) (s.act d r) = d.cutoff z r ∧
      d.cutoffPatch (s.fine.sumCongr s.observation z) = (d.cutoffPatch z).map s.block.toEmbedding :=
  Sum.rec (fun x => hs.2.2.2.2.2.2.1 r x) (fun y => hs.2.2.2.2.2.2.2.1 r y) z

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem cutoffsFor_relabel (hs : s.Valid d) (g : d.Word) (r : State X Y n) :
    d.cutoffsFor (wordEquiv s g) =
      (d.cutoffsFor g).map (s.fine.sumCongr s.observation).toEmbedding := by
  classical
  ext z
  obtain ⟨z, rfl⟩ := (s.fine.sumCongr s.observation).surjective z
  simp only [StepData.cutoffsFor, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_map_equiv, Equiv.symm_apply_apply, moving_relabel s hs,
    (cutoff_relabel s hs z r).2, ← Finset.map_inter, Finset.map_nonempty]

theorem localWeight_relabel {C c₀ cPath : ℝ} {P : ℕ} (hn : 0 < n)
    (hp : RuleProperties d C P c₀ cPath) (hm : RuleSmooth d C P) (hs : s.Valid d)
    (g : d.Word) (r : State X Y n) :
    d.localWeight (wordEquiv s g) (s.act d r) = d.localWeight g r := by
  classical
  unfold StepData.localWeight
  have hl : (∏ i : Fin g.1.2.1.val,
      if d.last (wordEquiv s g) i then 1
      else d.attemptDensity (wordEquiv s g) (s.act d r) i) =
      ∏ i : Fin g.1.2.1.val, if d.last g i then 1 else d.attemptDensity g r i := by
    apply Finset.prod_congr rfl
    intro i _
    simp only [last_relabel s, attemptDensity_relabel s hs]
  have hc : (∏ z ∈ d.cutoffsFor g, d.cutoff ((s.fine.sumCongr s.observation).toEmbedding z)
        (s.act d (g.undo r))) = ∏ z ∈ d.cutoffsFor g, d.cutoff z (g.undo r) := by
    exact Finset.prod_congr rfl (fun z _ => (cutoff_relabel s hs z (g.undo r)).1)
  rw [wordJacobian_relabel s hn hp hm hs, cutoffsFor_relabel s hs g r, Finset.prod_map,
    wordUndo_relabel s hs]
  change _ * (∏ i : Fin g.1.2.1.val, if d.last (wordEquiv s g) i then 1 else _) * _ = _
  rw [hl, hc]

end

end SigmaModel.HistorySymmetry


