module

public import SigmaModel.Defs.Tilt.Shared
public import SigmaModel.Proofs.Hist.RunLaw.Recursion

/-!
# `TiltSharedCompare` (P2:L5683–5692): the shared run of two states
The shared run is monotone in the number of attempts and is a supported word. Two runs with the
same seeds make the same attempts as long as no attempt falls into the event `differ`.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Tilt SigmaModel.Hist

namespace SigmaModel.TiltSharedCompare

variable {X Y B J : Type} [Fintype X] [Fintype Y] [Fintype B] [DecidableEq B]
  [Fintype J] [LinearOrder J] {n : ℕ} (d : StepData X Y B J n) {Ω : J → Type}
  (out : ∀ j, State X Y n × Ω j → Unit ⊕ (d.rules j).Mark)
  (differ : ∀ j, Set ((State X Y n × State X Y n) × Ω j))
  (S : Finset J) (ω : Seeds J Ω d.budget)

omit [Fintype X] [Fintype Y] [Fintype B] in
/-- The first attempts of a shared run are a prefix of its later ones. -/
theorem sharedRun_prefix (r : State X Y n) {k m : ℕ} (h : k ≤ m) :
    sharedRun d out S ω r k <+: sharedRun d out S ω r m := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ m _ ih =>
    refine ih.trans ?_
    rw [sharedRun]
    split
    · exact List.prefix_rfl
    · exact List.prefix_append _ _

omit [Fintype X] [Fintype Y] [Fintype B] [Fintype J] in
theorem failuresOf_mono {l l' : List (Attempt d.rules)} (h : l <+: l') :
    failuresOf d l ⊆ failuresOf d l' := by
  intro j hj
  simp only [failuresOf, List.mem_toFinset, List.mem_map, List.mem_filter] at hj ⊢
  obtain ⟨a, ⟨ha, hs⟩, rfl⟩ := hj
  exact ⟨a, ⟨h.subset ha, hs⟩, rfl⟩

omit [Fintype X] [Fintype Y] [Fintype B] in
/-- A mark is drawn only where its density is positive, so the shared run is supported. -/
theorem supportedWord_sharedRun
    (hs : ∀ j r w mark, out j (r,w) = Sum.inr mark → 0 < (d.rules j).fail (r,mark))
    (r : State X Y n) (k : ℕ) : SupportedWord r (sharedRun d out S ω r k) := by
  induction k with
  | zero => exact fun i => i.elim0
  | succ k ih =>
    rw [sharedRun]
    split
    · exact ih
    · next j _ =>
      refine HistoryRunLaw.supportedWord_snoc ih ?_
      unfold Supported
      split
      · trivial
      · next mark hm =>
        exact subset_closure (hs j _ _ mark (Sum.getRight?_eq_some_iff.mp hm))

omit [Fintype X] [Fintype Y] [Fintype B] in
/-- Outside `differ` the two runs make the same attempts. -/
theorem sharedRun_eq
    (ha : ∀ j r r' w, ((r,r'),w) ∉ differ j → out j (r,w) = out j (r',w))
    (r r' : State X Y n) (N : ℕ) (h : ∀ k < N, ¬differsAt d out differ S ω r r' k) :
    ∀ k ≤ N, sharedRun d out S ω r k = sharedRun d out S ω r' k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have e := ih (by omega)
    have hd := h k (by omega)
    unfold differsAt at hd
    rw [sharedRun, sharedRun, ← e]
    rw [← e] at hd
    dsimp only at hd ⊢
    split
    · rfl
    · next j hj =>
      rw [hj] at hd
      rw [ha j _ _ _ hd]

omit [Fintype X] [Fintype Y] [Fintype B] in
/-- Without a split, and with failures in `A` only, no attempt differs. -/
theorem not_differsAt (A : Finset J) (r r' : State X Y n)
    (hsplit : ((r,r'),ω) ∉ splitEvent d out differ A)
    (hF : failuresOf d (sharedRun d out (neighbourhood d.rules A) ω r d.budget) ⊆ A) :
    ∀ k < d.budget, ¬differsAt d out differ (neighbourhood d.rules A) ω r r' k := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hd
    refine hsplit ⟨k, fun m hm => ih m hm (hm.trans hk), ?_, hd⟩
    exact (failuresOf_mono d (sharedRun_prefix d out _ ω r hk.le)).trans hF

end SigmaModel.TiltSharedCompare
