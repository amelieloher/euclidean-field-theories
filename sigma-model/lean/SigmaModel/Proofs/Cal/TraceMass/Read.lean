module

public import SigmaModel.Statements.Cal.FailureSteps
public import SigmaModel.Proofs.Hist.PrefixEndpoints.Replay

/-!
# `CalTraceMass`: reading a record from a run, P2:L4626–4631

A run in the trace event of a request fails at the requested attempts, and the marks read at
these attempts, applied in the order of the request, are supported: the selection is closed
under earlier failures at adjacent labels, so each selected move reads the same field on its
patch as in the original word.
-/

public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.HistoryPrefixEndpoints

namespace SigmaModel.CalTraceMass

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {t : ℕ} {C c₀ cPath : ℝ} {P : ℕ}
  {F : Finset (J × ℕ)} {q : Request (J := J) t} {z : State X Y n × d.Word}

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- A request with a nonempty trace event lists distinct attempts. -/
theorem injective_of_mem (hz : z ∈ Cal.traceEvent d F q) : Function.Injective q := by
  obtain ⟨-, sel, hnd, -, -, hmap⟩ := hz
  have h := hnd.map (index_injective (d := d) z.2)
  rw [hmap] at h
  exact List.nodup_ofFn.mp h

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
/-- The mark read at a failed attempt is the mark of this attempt. -/
private theorem read_failed {g : d.Word} {k : Fin g.1.2.1.val} {x : J × ℕ}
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
private theorem fail_ne_zero {r : State X Y n} {g : d.Word}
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
/-- A run of the trace event carries the requested failures with supported marks. -/
theorem read_of_mem [∀ j, Nonempty (d.rules j).Mark] (hr : RuleProperties d C P c₀ cPath)
    (hz : z ∈ Cal.traceEvent d F q) :
    d.requested q z.2 ∧ readMarks q z ∈ good d q := by
  obtain ⟨⟨hw, -, hfd⟩, sel, hnd, hfails, hclosed, hmap⟩ := hz
  have hcl : ClosedSelection z.2.attempt sel := ⟨hnd, hfails, hclosed⟩
  have hlen : sel.length = t := by
    have := congrArg List.length hmap
    simpa using this
  have hat : ∀ a : Fin t, d.index z.2 (getElem sel a.val (by omega)) = q a := by
    intro a
    have := List.getElem_of_eq hmap
      (show a.val < (sel.map (d.index z.2)).length by
        rw [List.length_map]
        omega)
    simpa using this
  have hsome : ∀ a : Fin t,
      (z.2.attempt (getElem sel a.val (by omega))).2.isSome = true :=
    fun a => hfails _ (List.getElem_mem _)
  have hread := fun a => read_failed (hat a) (hsome a)
  have hμ : ∀ a : Fin t,
      z.2.attempt (getElem sel a.val (by omega)) =
        ⟨(q a).1, some ((readMarks q z).2 a)⟩ := by
    choose m hm1 hm2 using hread
    have e : (readMarks q z).2 = m := decode_tag q _ m hm1
    intro a
    rw [e]
    exact hm2 a
  have hword : word q (readMarks q z).2 = sel.map z.2.attempt := by
    refine List.ext_getElem (by simp [word, hlen]) fun a h1 h2 => ?_
    have ha : a < t := by simpa [word] using h1
    have := hμ ⟨a, ha⟩
    simp only [word, List.getElem_ofFn, List.getElem_map]
    exact this.symm
  have hstate : ∀ k, state q k (readMarks q z) =
      runState z.1 ((sel.take k).map z.2.attempt) := by
    intro k
    change runState z.1 ((word q (readMarks q z).2).take k) = _
    rw [hword, List.map_take]
  refine ⟨fun a => ⟨_, hat a, hsome a⟩, hw, fun a => ?_⟩
  let k := getElem sel a.val (show a.val < sel.length by omega)
  have hk : k ∈ sel := List.getElem_mem _
  have hidx : sel.idxOf k = a.val := hnd.idxOf_getElem _ _
  have hagree := agree_selected hr.locality hcl z.1 k hk
  have hl : (z.2.attempt k).1 = (q a).1 := congrArg Sigma.fst (hμ a)
  rw [hidx, ← hstate, hl] at hagree
  refine lt_of_le_of_ne ((hr.normalized _).2.2.2.2.2.2.2.2.1 _) (Ne.symm ?_)
  rw [fail_congr hr.locality _ hagree]
  exact fail_ne_zero hfd k (hμ a)

end SigmaModel.CalTraceMass
