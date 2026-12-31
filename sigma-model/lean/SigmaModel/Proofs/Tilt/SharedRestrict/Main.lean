module

public import SigmaModel.Statements.Tilt.Shared
public import SigmaModel.Proofs.Cal.RestrictedCoupling.Words
public import SigmaModel.Proofs.Hist.RunLaw.Recovery
public import SigmaModel.Proofs.Tilt.SharedRestrict.Run

/-!
# `TiltSharedRestrict`: restriction of a run to a component (P2:L5679–5682)

The attempts of the full run at labels of `S`, the closed neighbourhood of `A`, are followed
step by step. A failure at a label outside `S` would belong to `A ⊆ S` if it had a neighbour
in `S`; so it changes neither the pending labels of `S` nor the spins on their patches. An
attempt at a label of `S` is also the next attempt of the run on `S`: the label has least
priority there too, its seed has the same number, and the rule reads the state on its patch.
-/

public section

open SigmaModel.Compact SigmaModel.Tilt SigmaModel.Hist

namespace SigmaModel.TiltSharedRestrict

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {Ω : J → Type}
  {out : ∀ j, State X Y n × Ω j → Unit ⊕ (d.rules j).Mark}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
/-- A failure at a label whose patch misses `W` keeps the spins on `W`. -/
theorem agree_attemptMap_left (hl : ∀ j, (d.rules j).Local) {W : Finset (Site R R)}
    {a : Attempt d.rules} (ha : a.2.isSome = true → Disjoint (d.rules a.1).patch W)
    {r r' : State X Y n} (hr : d.Agree W r r') : d.Agree W (attemptMap a r) r' := by
  obtain ⟨j, _ | mark⟩ := a
  · exact hr
  obtain ⟨hmov, hfix1, hfix2, -⟩ := hl j
  intro z hz
  have hz' : d.blockOf z ∉ (d.rules j).moving := fun h =>
    Finset.disjoint_left.mp (ha rfl) (hmov h) hz
  refine Eq.trans ?_ (hr z hz)
  cases z with
  | inl x => exact hfix1 r mark x hz'
  | inr y => exact hfix2 r mark y hz'

variable (d) in
/-- The attempts at labels of `S`. -/
private def kept (S : Finset J) (l : List (Attempt d.rules)) : List (Attempt d.rules) :=
  l.filter fun a => a.1 ∈ S

/-- The relation between the full run after `k` steps and the run on `S` which has made the
same attempts at labels of `S`. -/
private structure Follows (out : ∀ j, State X Y n × Ω j → Unit ⊕ (d.rules j).Mark)
    (S : Finset J) (ω : Seeds J Ω d.budget) (r : State X Y n)
    (l : List (Attempt d.rules)) : Prop where
  run : kept d S l = sharedRun d out S ω r (kept d S l).length
  pending : pendingAfter d S (kept d S l) = pendingAfter d Finset.univ l ∩ S
  agree : d.Agree (S.biUnion fun j => (d.rules j).patch) (runState r l) (runState r (kept d S l))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem follows (hl : ∀ j, (d.rules j).Local)
    (hreads : ∀ j r r' w, (d.rules j).pass r = (d.rules j).pass r' →
      (∀ mark, (d.rules j).fail (r,mark) = (d.rules j).fail (r',mark)) →
      out j (r,w) = out j (r',w))
    (S : Finset J) (ω : Seeds J Ω d.budget) (r : State X Y n)
    (hF : ∀ j ∈ failuresOf d (sharedRun d out Finset.univ ω r d.budget), j ∉ S →
      neighbours d.rules j ∩ S = ∅)
    (k : ℕ) (hk : k ≤ d.budget) :
    Follows out S ω r (sharedRun d out Finset.univ ω r k) := by
  induction k with
  | zero =>
    exact ⟨rfl, (Finset.univ_inter S).symm, fun _ _ => rfl⟩
  | succ k ih =>
    have ih := ih (Nat.le_of_succ_le hk)
    cases hj : nextLabel ω.1
        (pendingAfter d Finset.univ (sharedRun d out Finset.univ ω r k)) with
    | none => rwa [sharedRun_succ_none d out _ ω r hj]
    | some j =>
      have hpre := sharedRun_prefix d out Finset.univ ω r hk
      rw [sharedRun_succ_some d out _ ω r hj] at hpre ⊢
      set l := sharedRun d out Finset.univ ω r k with hldef
      have hleast := least_of_nextLabel hj
      by_cases hjS : j ∈ S
      · -- the run on `S` makes the same attempt
        have hnext : nextLabel ω.1 (pendingAfter d S (kept d S l)) = some j := by
          rw [ih.pending]
          exact nextLabel_of_least ⟨Finset.mem_inter.mpr ⟨hleast.1, hjS⟩,
            fun i hi => hleast.2 i (Finset.mem_inter.mp hi).1⟩
        have hpatch : (d.rules j).patch ⊆ S.biUnion fun j => (d.rules j).patch :=
          Finset.subset_biUnion_of_mem (fun j => (d.rules j).patch) hjS
        have hsame : attemptAt d out ω r (kept d S l) j = attemptAt d out ω r l j := by
          have hcount : attemptsOf d (kept d S l) j = attemptsOf d l j := by
            unfold attemptsOf kept
            rw [List.filter_filter]
            refine congrArg List.length (List.filter_congr fun a _ => ?_)
            by_cases h : a.1 = j <;> simp [h, hjS]
          have hloc := (hl j).2.2.2 (runState r l) (runState r (kept d S l))
            (fun x hx => ih.agree (Sum.inl x) (hpatch hx))
            (fun y hy => ih.agree (Sum.inr y) (hpatch hy))
          unfold attemptAt
          rw [hcount, hreads j _ _ _ hloc.1 hloc.2.1]
        have hkept : kept d S (l ++ [attemptAt d out ω r l j]) =
            kept d S l ++ [attemptAt d out ω r l j] := by
          simp [kept, List.filter_append, attemptAt, hjS]
        refine ⟨?_, ?_, ?_⟩
        · rw [hkept, List.length_append, List.length_singleton]
          conv_rhs => rw [sharedRun_succ_some d out S ω r (ih.run ▸ hnext), ← ih.run, hsame]
        · rw [hkept, pendingAfter_snoc, pendingAfter_snoc, ih.pending]
          cases (attemptAt d out ω r l j).2 with
          | none =>
            dsimp only
            rw [Finset.erase_inter]
          | some mark =>
            dsimp only
            rw [Finset.inter_univ, Finset.union_inter_distrib_right]
        · rw [hkept]
          simp only [runState, List.foldl_append, List.foldl_cons, List.foldl_nil]
          exact CalRestrictedCoupling.agree_attemptMap hl hpatch ih.agree
      · -- the attempt is outside `S`
        have hfar : (attemptAt d out ω r l j).2.isSome = true →
            neighbours d.rules j ∩ S = ∅ := by
          intro hsome
          refine hF j ?_ hjS
          unfold failuresOf
          rw [List.mem_toFinset, List.mem_map]
          exact ⟨attemptAt d out ω r l j,
            List.mem_filter.mpr ⟨hpre.subset (by simp), hsome⟩, rfl⟩
        have hkept : kept d S (l ++ [attemptAt d out ω r l j]) = kept d S l := by
          simp [kept, List.filter_append, attemptAt, hjS]
        refine ⟨by rw [hkept]; exact ih.run, ?_, ?_⟩
        · rw [hkept, pendingAfter_snoc, ih.pending]
          cases hm : (attemptAt d out ω r l j).2 with
          | none =>
            dsimp only
            rw [Finset.erase_inter, Finset.erase_eq_of_notMem]
            exact fun h => hjS (Finset.mem_inter.mp h).2
          | some mark =>
            dsimp only
            have h0 : neighbours d.rules (attemptAt d out ω r l j).1 ∩ S = ∅ :=
              hfar (by rw [hm]; rfl)
            rw [Finset.inter_univ, Finset.union_inter_distrib_right, h0, Finset.union_empty]
        · rw [hkept]
          simp only [runState, List.foldl_append, List.foldl_cons, List.foldl_nil]
          refine agree_attemptMap_left hl (fun hsome => ?_) ih.agree
          refine (Finset.disjoint_biUnion_right _ _ _).mpr fun s hs => ?_
          rw [Finset.disjoint_iff_inter_eq_empty]
          by_contra hadj
          have hmem : s ∈ neighbours d.rules j ∩ S := by
            refine Finset.mem_inter.mpr ⟨?_, hs⟩
            classical
            exact Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
          rw [hfar hsome] at hmem
          exact Finset.notMem_empty s hmem

end SigmaModel.TiltSharedRestrict

namespace SigmaModel

open TiltSharedRestrict in
/-- Restriction of a run to a component (P2:L5679–5682). -/
theorem TiltSharedRestrict.proof : TiltSharedRestrict.Stmt := by
  intro n _ C P c₀ cPath _ _ _ R _ _ X Y J _ _ _ _ _ _ d hd Ω out hreads hsupp ω r hr A S l l₀ hF
  have hAS : A ⊆ S := fun a ha =>
    Finset.mem_biUnion.mpr ⟨a, ha, HistoryRunLaw.self_mem_neighbours a⟩
  have hfol : Follows out S ω r l := by
    refine follows hd.locality hreads S ω r (fun j hj hjS => ?_) d.budget le_rfl
    by_contra hne
    exact hjS (hAS (hF j hj (Finset.nonempty_iff_ne_empty.mpr hne)))
  have hdone : pendingAfter d S (sharedRun d out S ω r (kept d S l).length) = ∅ := by
    rw [← hfol.run, hfol.pending,
      pending_sharedRun_budget (out := out) hd hsupp ω hr, Finset.empty_inter]
  have hlen : (kept d S l).length ≤ d.budget :=
    (List.length_filter_le _ _).trans (length_sharedRun_le d out _ ω r d.budget)
  have heq : l₀ = kept d S l :=
    (sharedRun_stop d out S ω r hlen hdone).trans hfol.run.symm
  refine ⟨heq.symm, fun j hj => ?_, fun j hj z hz => ?_⟩
  · rw [heq] at hj
    unfold failuresOf at hj
    rw [List.mem_toFinset, List.mem_map] at hj
    obtain ⟨a, ha, rfl⟩ := hj
    obtain ⟨ha, hsome⟩ := List.mem_filter.mp ha
    obtain ⟨hal, haS⟩ := List.mem_filter.mp ha
    have haS : a.1 ∈ S := of_decide_eq_true haS
    refine hF a.1 ?_ ⟨a.1, Finset.mem_inter.mpr ⟨HistoryRunLaw.self_mem_neighbours _, haS⟩⟩
    unfold failuresOf
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨a, List.mem_filter.mpr ⟨hal, hsome⟩, rfl⟩
  · rw [heq]
    exact hfol.agree z (Finset.subset_biUnion_of_mem (fun j => (d.rules j).patch) hj hz)

end SigmaModel
