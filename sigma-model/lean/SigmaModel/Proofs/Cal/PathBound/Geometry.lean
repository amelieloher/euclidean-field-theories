module

public import SigmaModel.Statements.Cal.SimulatorSteps
public import SigmaModel.Proofs.Hist.WordCount.Lattice
import SigmaModel.Proofs.Compact.LocalCentres.Decay
import SigmaModel.Proofs.Obs.Classes.SquareTorus

/-! # Geometry of `CalPathBound`, P2:L4636–4640 -/

public section

namespace SigmaModel.CalPathBound

open Compact Hist
open CompactLocalCentres (siteDist_triangle)
open SquareTorus (siteDist_comm)
open HistoryWordCount (card_siteDist_le siteDist_le_of_mem_ball walks mem_walks card_walks_le)

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P : ℕ}

abbrev patchRadius (d : StepData X Y (Site R R) J n) (C : ℝ) (P : ℕ) : ℕ :=
  ⌈logarithmic C P d.b⌉₊

omit [DecidableEq X] [DecidableEq Y] in
private theorem patch_dist (hp : RuleProperties d C P c₀ cPath) {j : J} {x : Site R R}
    (hx : x ∈ (d.rules j).patch) :
    siteDist (d.rules j).centre x ≤ 2 * patchRadius d C P :=
  siteDist_le_of_mem_ball (hp.patch j hx)

omit [DecidableEq X] [DecidableEq Y] in
private theorem neighbour_dist (hp : RuleProperties d C P c₀ cPath) {j k : J}
    (hk : k ∈ neighbours d.rules j) :
    siteDist (d.rules j).centre (d.rules k).centre ≤ 4 * patchRadius d C P := by
  classical
  unfold neighbours at hk
  rcases Finset.mem_insert.mp hk with rfl | hk
  · simp [siteDist]
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hk).2
  obtain ⟨hxj, hxk⟩ := Finset.mem_inter.mp hx
  have hj := patch_dist hp hxj
  have hk := patch_dist hp hxk
  rw [siteDist_comm] at hk
  have h := siteDist_triangle (d.rules j).centre x (d.rules k).centre
  omega

omit [DecidableEq X] [DecidableEq Y] in
private theorem square_dist (hp : RuleProperties d C P c₀ cPath) {j k : J}
    (h : squareAdjacent d.rules j k) :
    siteDist (d.rules j).centre (d.rules k).centre ≤ 8 * patchRadius d C P := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨hj, hk⟩ := Finset.mem_inter.mp ha
  have hj := neighbour_dist hp hj
  have hk := neighbour_dist hp hk
  rw [siteDist_comm] at hk
  have h := siteDist_triangle (d.rules j).centre (d.rules a).centre (d.rules k).centre
  omega

omit [DecidableEq X] [DecidableEq Y] in
private theorem chain_dist (hp : RuleProperties d C P c₀ cPath) {j : J} {l : List J}
    (h : List.IsChain (squareAdjacent d.rules) (j :: l)) {k : J} (hk : k ∈ j :: l) :
    siteDist (d.rules j).centre (d.rules k).centre ≤ 8 * patchRadius d C P * l.length := by
  induction l generalizing j with
  | nil =>
    simp only [List.mem_singleton] at hk
    subst k
    simp [siteDist]
  | cons a l ih =>
    rcases List.mem_cons.mp hk with rfl | hk
    · simp [siteDist]
    rw [List.isChain_cons_cons] at h
    have hj := square_dist hp h.1
    have ha := ih h.2 hk
    have ht := siteDist_triangle (d.rules j).centre (d.rules a).centre (d.rules k).centre
    rw [List.length_cons, Nat.mul_succ]
    omega

omit [DecidableEq X] [DecidableEq Y] in
private theorem patch_near_of_short (hp : RuleProperties d C P c₀ cPath)
    {A : Finset (Site R R)} {j k a : J} {l : List J} {s : ℕ}
    (hj : ((d.rules j).patch ∩ A).Nonempty)
    (hc : List.IsChain (squareAdjacent d.rules) (j :: l)) (hk : k ∈ j :: l)
    (ha : a ∈ neighbours d.rules k) (hlen : 8 * patchRadius d C P * (l.length + 1) ≤ s) :
    (d.rules a).patch ⊆ Compact.neighbourhood A s := by
  obtain ⟨x, hx⟩ := hj
  obtain ⟨hxj, hxA⟩ := Finset.mem_inter.mp hx
  intro y hy
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxA, ?_⟩
  have hx := patch_dist hp hxj
  have hkj := chain_dist hp hc hk
  have hak := neighbour_dist hp ha
  have hy := patch_dist hp hy
  rw [siteDist_comm] at hy hak hkj
  have h₁ := siteDist_triangle y (d.rules a).centre (d.rules k).centre
  have h₂ := siteDist_triangle y (d.rules k).centre (d.rules j).centre
  have h₃ := siteDist_triangle y (d.rules j).centre x
  rw [Nat.mul_succ] at hlen
  omega

private def labelsNear (d : StepData X Y (Site R R) J n) (x : Site R R) (r : ℕ) : Finset J :=
  Finset.univ.filter fun j => siteDist x (d.rules j).centre ≤ r

omit [DecidableEq X] [DecidableEq Y] in
private theorem card_labelsNear (hp : RuleProperties d C P c₀ cPath) (x : Site R R) (r : ℕ) :
    (labelsNear d x r).card ≤ ⌊C⌋₊ * (2 * r + 1) ^ 2 := by
  classical
  have h : labelsNear d x r ⊆
      (Finset.univ.filter fun y => siteDist x y ≤ r).biUnion fun y =>
        Finset.univ.filter fun j => (d.rules j).centre = y := by
    intro j hj
    simpa [labelsNear] using hj
  refine (Finset.card_le_card h).trans ?_
  refine (Finset.card_biUnion_le_card_mul _ _ ⌊C⌋₊ fun y _ =>
    Nat.le_floor (hp.labelsAt y)).trans ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (card_siteDist_le x r)

/-- A common bound on the number of starting labels per site and jumps per label. -/
abbrev labelBound (d : StepData X Y (Site R R) J n) (C : ℝ) (P : ℕ) : ℕ :=
  ⌊C⌋₊ * (2 * (8 * patchRadius d C P) + 1) ^ 2

private def prefixes (d : StepData X Y (Site R R) J n) (C : ℝ) (P : ℕ)
    (A : Finset (Site R R)) (m : ℕ) : Finset (List J) := by
  classical
  let near := fun x => labelsNear d x (8 * patchRadius d C P)
  exact ((A.biUnion near).biUnion fun j =>
    walks (fun k => near (d.rules k).centre) m j).filter
      fun l => l.Nodup ∧ l.length = m + 1

omit [DecidableEq X] [DecidableEq Y] in
private theorem card_prefixes (hp : RuleProperties d C P c₀ cPath)
    (A : Finset (Site R R)) (m : ℕ) :
    (prefixes d C P A m).card ≤ A.card * labelBound d C P ^ (m + 1) := by
  classical
  let K := labelBound d C P
  let near := fun x => labelsNear d x (8 * patchRadius d C P)
  have hnear : ∀ x, (near x).card ≤ K := fun x => card_labelsNear hp x _
  calc
    _ ≤ (A.biUnion near).card * K ^ m :=
      Finset.card_filter_le _ _ |>.trans
        (Finset.card_biUnion_le_card_mul _ _ _ fun j _ =>
          card_walks_le _ (fun k => hnear (d.rules k).centre) m j)
    _ ≤ (A.card * K) * K ^ m :=
      Nat.mul_le_mul_right _ (Finset.card_biUnion_le_card_mul _ _ _ fun x _ => hnear x)
    _ = _ := by rw [pow_succ', Nat.mul_assoc]

omit [DecidableEq X] [DecidableEq Y] in
private theorem short_path_agreement (hp : RuleProperties d C P c₀ cPath)
    {A : Finset (Site R R)} {s : ℕ} {r r' : State X Y n} {S T : Finset J}
    (hin : d.Agree (Compact.neighbourhood A s) r r')
    (hsel : ∀ a ∈ Cal.selectNear d A s, a ∈ S ↔ a ∈ T)
    {j k a : J} {l : List J} (hj : ((d.rules j).patch ∩ A).Nonempty)
    (hc : List.IsChain (squareAdjacent d.rules) (j :: l)) (hk : k ∈ j :: l)
    (ha : a ∈ neighbours d.rules k) (hlen : 8 * patchRadius d C P * (l.length + 1) ≤ s) :
    ¬ (¬ (a ∈ S ↔ a ∈ T) ∨ a ∈ S ∧ ¬ d.Agree (d.rules a).patch r r') := by
  have hpatch := patch_near_of_short hp hj hc hk ha hlen
  have hagree : d.Agree (d.rules a).patch r r' := fun x hx => hin x (hpatch hx)
  rintro (hne | ⟨_, hne⟩)
  · obtain ⟨y, hy⟩ := (hp.moving a).1
    have hyp := (hp.locality a).1 hy
    exact hne (hsel a (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, y, Finset.mem_inter.mpr ⟨hyp, hpatch hyp⟩⟩))
  · exact hne hagree

omit [DecidableEq X] [DecidableEq Y] in
private theorem take_mem_prefixes (hp : RuleProperties d C P c₀ cPath)
    {A : Finset (Site R R)} {j : J} {l : List J} {m : ℕ} (hlen : m ≤ l.length)
    (hj : ((d.rules j).patch ∩ A).Nonempty) (hn : (j :: l).Nodup)
    (hc : List.IsChain (squareAdjacent d.rules) (j :: l)) :
    j :: l.take m ∈ prefixes d C P A m := by
  classical
  have hsub : List.Sublist (j :: l.take m) (j :: l) := (List.take_sublist m l).cons_cons j
  have hl : (l.take m).length = m := by simp [List.length_take, Nat.min_eq_left hlen]
  have hwalk : List.IsChain (fun j k => k ∈ labelsNear d (d.rules j).centre
      (8 * patchRadius d C P)) (j :: l.take m) := by
    have ht : List.IsChain (squareAdjacent d.rules) (j :: l.take m) := by
      simpa using hc.take (m + 1)
    refine ht.imp ?_
    intro a b hab
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, square_dist hp hab⟩
  obtain ⟨x, hx⟩ := hj
  obtain ⟨hxj, hxA⟩ := Finset.mem_inter.mp hx
  have hx := patch_dist hp hxj
  rw [siteDist_comm] at hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j, ?_, ?_⟩, hsub.nodup hn, by simp [hl]⟩
  · exact Finset.mem_biUnion.mpr ⟨x, hxA, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by omega⟩⟩
  · simpa only [hl] using mem_walks _ _ _ hwalk

omit [DecidableEq X] [DecidableEq Y] in
/-- The initial part of every discrepancy path is covered by a single finite family,
whose size is controlled by the number of starting blocks and the jump bounds. -/
theorem exists_path_family (hp : RuleProperties d C P c₀ cPath)
    (A : Finset (Site R R)) (s : ℕ) :
    let m := s / (8 * patchRadius d C P)
    ∃ Q : Finset (Finset J), Q.card ≤ A.card * labelBound d C P ^ (m + 1) ∧
      (∀ I ∈ Q, I.card = m + 1) ∧
      ∀ (r r' : State X Y n) (S T F : Finset J),
        d.Agree (Compact.neighbourhood A s) r r' →
        (∀ a ∈ Cal.selectNear d A s, a ∈ S ↔ a ∈ T) →
        (∃ l : List J, l.Nodup ∧ l.IsChain (squareAdjacent d.rules) ∧ (∀ j ∈ l, j ∈ F) ∧
          (∃ j ∈ l.head?, ((d.rules j).patch ∩ A).Nonempty) ∧
          ∃ k ∈ l.getLast?, ∃ a ∈ neighbours d.rules k,
            ¬ (a ∈ S ↔ a ∈ T) ∨ a ∈ S ∧ ¬ d.Agree (d.rules a).patch r r') →
        ∃ I ∈ Q, I ⊆ F := by
  classical
  dsimp only
  let m := s / (8 * patchRadius d C P)
  refine ⟨(prefixes d C P A m).image List.toFinset,
    Finset.card_image_le.trans (card_prefixes hp A m), ?_, ?_⟩
  · intro I hI
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨hn, hlen⟩ := (Finset.mem_filter.mp hl).2
    exact (List.toFinset_card_of_nodup hn).trans hlen
  · rintro r r' S T F hin hsel ⟨l, hn, hc, hF, ⟨j, hj, hA⟩, k, hk, a, ha, hbad⟩
    change l.head? = some j at hj
    obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hj
    obtain ⟨hne, rfl⟩ := List.mem_getLast?_eq_getLast hk
    have hk := List.getLast_mem (h := hne)
    have hlen : m ≤ l.length := by
      by_contra! h
      apply short_path_agreement hp hin hsel hA hc hk ha _ hbad
      exact (Nat.mul_le_mul_left _ (by omega : l.length + 1 ≤ m)).trans
        (Nat.mul_div_le _ _)
    refine ⟨(j :: l.take m).toFinset, Finset.mem_image_of_mem _
      (take_mem_prefixes hp hlen hA hn hc), ?_⟩
    intro b hb
    exact hF b (((List.take_sublist m l).cons_cons j).subset (List.mem_toFinset.mp hb))

end

end SigmaModel.CalPathBound
