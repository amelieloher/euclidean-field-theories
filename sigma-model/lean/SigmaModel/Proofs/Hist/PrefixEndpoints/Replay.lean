module

public import SigmaModel.Proofs.Hist.PrefixEndpoints.Order
public import SigmaModel.Proofs.Hist.PrefixEndpoints.Transfer

/-!
# `HistoryPrefixEndpoints`: one run read through a representative request

P2:L1945–1952. For a valid run with positive factors, every admissible request with
the trace of the occurrence reads supported marks, and the composition of these
marks gives the fields just before and after the occurrence.
-/

public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryPrefixEndpoints

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {t : ℕ} {C c₀ cPath : ℝ} {P : ℕ}

/-- The input and the marks which a request reads from a run. -/
@[expose] noncomputable def readMarks [∀ j, Nonempty (d.rules j).Mark]
    (q : Request (J := J) t) (z : State X Y n × d.Word) : State X Y n × Marks d q :=
  (z.1, decode q fun a => d.readRequest (q a) z.2)

/-- The two fields composed from the marks of a request. -/
@[expose] def endpoints (q : Request (J := J) t) (p : State X Y n × Marks d q) :
    Config X n × Config X n :=
  ((state q (t - 1) p).1, (state q t p).1)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
private theorem read_selected {g : d.Word} {k : Fin g.1.2.1.val} {x : J × ℕ}
    (h1 : d.index g k = x) (h2 : (g.attempt k).2.isSome = true) :
    ∃ m : (d.rules x.1).Mark,
      d.readRequest x g = ⟨x.1, Sum.inr m⟩ ∧ g.attempt k = ⟨x.1, some m⟩ := by
  have hfind : (List.finRange g.1.2.1.val).find? (fun p => d.index g p = x) = some k := by
    cases h : (List.finRange g.1.2.1.val).find? (fun p => d.index g p = x) with
    | none =>
      have := List.find?_eq_none.mp h k (List.mem_finRange _)
      simp [h1] at this
    | some p =>
      have := of_decide_eq_true (List.find?_some (p := fun p => decide (d.index g p = x)) h)
      rw [index_injective g (this.trans h1.symm)]
  have hread : d.readRequest x g = ⟨(g.1.2.2 k).1, g.2.2 k⟩ := by
    unfold StepData.readRequest
    rw [hfind]
  rw [hread]
  have h3 : (g.attempt k).1 = x.1 := congrArg Prod.fst h1
  change (g.2.2 k).getRight?.isSome = true at h2
  change (g.1.2.2 k).1 = x.1 at h3
  have key : ∀ (l l' : J) (y : Unit ⊕ (d.rules l).Mark), l = l' →
      y.getRight?.isSome = true → ∃ m : (d.rules l').Mark,
      (⟨l, y⟩ : TaggedMark d) = ⟨l', Sum.inr m⟩ ∧
      (⟨l, y.getRight?⟩ : Attempt d.rules) = ⟨l', some m⟩ := by
    rintro l _ y rfl hy
    cases y with
    | inl u => simp at hy
    | inr m => exact ⟨m, rfl, rfl⟩
  exact key _ _ (g.2.2 k) h3 h2

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
/-- A positive forward density has a nonzero failure factor at each failed attempt. -/
private theorem fail_ne_zero {F : Finset (J × ℕ)} {r : State X Y n} {g : d.Word}
    (hfd : 0 < d.forwardDensity F r g) (k : Fin g.1.2.1.val) {l : J}
    {m : (d.rules l).Mark} (e : g.attempt k = ⟨l, some m⟩) :
    (d.rules l).fail (runState r ((List.ofFn g.attempt).take k.val), m) ≠ 0 := by
  have hne := Finset.prod_ne_zero_iff.mp hfd.ne' k (Finset.mem_univ _)
  have hfac : d.index g k ∉ F := by
    intro hF
    refine hfd.ne' (Finset.prod_eq_zero (Finset.mem_univ k) ?_)
    have : (g.attempt k).2.isNone = false := by
      rw [e]
      rfl
    simp [hF, this]
  simp only [hfac, ite_false] at hne
  change _ ≠ 0 at hne
  have hrun : runState r (g.attempts.take k.val) =
      runState r ((List.ofFn g.attempt).take k.val) := rfl
  rw [hrun] at hne
  have key : ∀ (l l' : J) (m : (d.rules l).Mark) (m' : (d.rules l').Mark),
      (⟨l, some m⟩ : Attempt d.rules) = ⟨l', some m'⟩ → ∀ r,
      (d.rules l).fail (r, m) ≠ 0 → (d.rules l').fail (r, m') ≠ 0 := by
    intro l l' m m' h r hne
    cases h
    exact hne
  split at hne
  · rename_i h
    have h1 := congrArg (fun b : Attempt d.rules => b.2.isNone) e
    simp [h] at h1
  · rename_i mark h
    refine key _ _ mark _ ?_ _ hne
    rw [← e]
    exact Sigma.ext rfl (heq_of_eq h.symm)

omit [DecidableEq X] [DecidableEq Y] in
/-- A run with an occurrence is read correctly by every request with its trace. -/
theorem replayed [∀ j, Nonempty (d.rules j).Mark] (hr : RuleProperties d C P c₀ cPath)
    {o : PrefixOrder d} (ho : PrefixOrder.Good d o) {F : Finset (J × ℕ)} (ht : 1 ≤ t)
    {j : J} {z : State X Y n × d.Word} (hw : 0 < d.inWeight z.1) (hg : z.2.Valid)
    (hu : z.2.1.1 = Finset.univ) (hfd : 0 < d.forwardDensity F z.1 z.2)
    (hocc : o.occurs d t j z.2) :
    ∃ q ∈ records d j t, ∀ q' ∈ records d j t, code d.rules q' = code d.rules q →
      d.requested q' z.2 ∧ readMarks q' z ∈ good d q' ∧
        o.pair d t j z = endpoints q' (readMarks q' z) := by
  classical
  obtain ⟨hcl, hlen, q, hq, hqs⟩ := occurrence ho hg hu hocc
  refine ⟨q, hq, fun q' hq' hc => ?_⟩
  have hS := sameTrace_of_code d.rules (admissible_of_mem hq).realisable
    (admissible_of_mem hq').realisable hc.symm
  obtain ⟨sel', hcl', hmem, hmem', hmap⟩ := replay hcl hlen ht hq hq' hqs hS
  have hlen' : sel'.length = t := by
    have := congrArg List.length hmap
    simpa using this
  have hat : ∀ a : Fin t, d.index z.2 (getElem sel' a.val (by omega)) = q' a := by
    intro a
    have := List.getElem_of_eq hmap
      (show a.val < (sel'.map (d.index z.2)).length by
        rw [List.length_map]
        omega)
    simpa using this
  have hsome : ∀ a : Fin t,
      (z.2.attempt (getElem sel' a.val (by omega))).2.isSome = true :=
    fun a => hcl'.fails _ (List.getElem_mem _)
  have hread := fun a => read_selected (hat a) (hsome a)
  have hμ : ∀ a : Fin t,
      z.2.attempt (getElem sel' a.val (by omega)) =
        ⟨(q' a).1, some ((readMarks q' z).2 a)⟩ := by
    choose m hm1 hm2 using hread
    have e : (readMarks q' z).2 = m := decode_tag q' _ m hm1
    intro a
    rw [e]
    exact hm2 a
  have hword : word q' (readMarks q' z).2 = sel'.map z.2.attempt := by
    refine List.ext_getElem (by simp [word, hlen']) fun a h1 h2 => ?_
    have ha : a < t := by simpa [word] using h1
    have := hμ ⟨a, ha⟩
    simp only [word, List.getElem_ofFn, List.getElem_map]
    exact this.symm
  have hstate : ∀ k, state q' k (readMarks q' z) =
      runState z.1 ((sel'.take k).map z.2.attempt) := by
    intro k
    change runState z.1 ((word q' (readMarks q' z).2).take k) = _
    rw [hword, List.map_take]
  refine ⟨fun a => ⟨_, hat a, hsome a⟩, ⟨hw, fun a => ?_⟩, ?_⟩
  · let k := getElem sel' a.val (show a.val < sel'.length by omega)
    have hk : k ∈ sel' := List.getElem_mem _
    have hidx : sel'.idxOf k = a.val := hcl'.nodup.idxOf_getElem _ _
    have hagree := agree_selected hr.locality hcl' z.1 k hk
    have hl : (z.2.attempt k).1 = (q' a).1 := congrArg Sigma.fst (hμ a)
    rw [hidx, ← hstate, hl] at hagree
    refine lt_of_le_of_ne ((hr.normalized _).2.2.2.2.2.2.2.2.1 _) (Ne.symm ?_)
    rw [fail_congr hr.locality _ hagree]
    exact fail_ne_zero hfd k (hμ a)
  · have hbefore : o.before d t j z =
        runState z.1 ((((o z.2 j).take t).take (t - 1)).map z.2.attempt) := by
      unfold PrefixOrder.before
      rw [List.take_take, min_eq_left (Nat.sub_le _ _)]
    have h1 : state q' (t - 1) (readMarks q' z) = o.before d t j z := by
      rw [hstate, hbefore]
      exact runState_selected_eq hr.locality (hcl.take _) (hcl'.take _) hmem' z.1
    have h2 : state q' t (readMarks q' z) = o.after d t j z := by
      rw [hstate, List.take_of_length_le hlen'.le]
      exact runState_selected_eq hr.locality hcl hcl' hmem z.1
    unfold endpoints
    rw [h1, h2]
    rfl

end SigmaModel.HistoryPrefixEndpoints
