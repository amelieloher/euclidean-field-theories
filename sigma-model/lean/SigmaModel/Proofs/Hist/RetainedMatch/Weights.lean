module

public import SigmaModel.Proofs.Hist.RetainedMatch.Corr
public import SigmaModel.Proofs.Hist.RetainedMatch.Jacobian

/-!
# HistoryRetainedMatch: local factors and undoing (P2:L1787–1800, L2176–2179)

Words which carry the same common labels and corresponding marks have equal
local weights, their inverses preserve agreement, and their sites correspond.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel.HistoryRetainedMatch

open Hist Function

noncomputable section

variable {X Y J X' Y' J' K : Type}
  [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype J'] [LinearOrder J']
  {R R' n : ℕ} [NeZero R] [NeZero R']
  {d : StepData X Y (Site R R) J n} {d' : StepData X' Y' (Site R' R') J' n}
  {A : Finset (Site R R)} {A' : Finset (Site R' R')} {l : ℕ} {m : Compact.Match A A' l}
  (P : RulePatchMap d.block d.obsBlock d'.block d'.obsBlock m)

/-- The fine and observation correspondences as one. -/
def T0 : {z : X ⊕ Y // d.blockOf z ∈ Compact.neighbourhood A l} ≃
    {z : X' ⊕ Y' // d'.blockOf z ∈ Compact.neighbourhood A' l} :=
  (Equiv.subtypeSum (p := fun z => d.blockOf z ∈ Compact.neighbourhood A l)).trans
    ((Equiv.sumCongr P.fine P.observation).trans
      (Equiv.subtypeSum (p := fun z => d'.blockOf z ∈ Compact.neighbourhood A' l)).symm)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype J'] [LinearOrder J'] in
theorem blockOf_T0 (z : {z : X ⊕ Y // d.blockOf z ∈ Compact.neighbourhood A l}) :
    d'.blockOf (T0 P z).val = (m.equiv ⟨d.blockOf z.val, z.2⟩).val := by
  obtain ⟨x | y, h⟩ := z
  · exact P.fine_block ⟨x, h⟩
  · exact P.obs_block ⟨y, h⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype J'] [LinearOrder J'] in
theorem agree_iff (r : State X Y n) (r' : State X' Y' n) :
    P.agree r r' ↔ ∀ z, joinState r z.val = joinState r' (T0 P z).val := by
  constructor
  · rintro h ⟨x | y, hz⟩
    · exact h.1 ⟨x, hz⟩
    · exact h.2 ⟨y, hz⟩
  · exact fun h => ⟨fun x => h ⟨Sum.inl x.val, x.2⟩, fun y => h ⟨Sum.inr y.val, y.2⟩⟩

variable {U : Finset (Site R R)} {U' : Finset (Site R' R')}

/-- The local rules agree along the common labels. -/
structure Agrees (c : Corr K d d' U U') : Prop where
  patch : ∀ k, ∀ x : Compact.neighbourhood A l,
    x.val ∈ (d.rules (c.ι k)).patch ↔ (m.equiv x).val ∈ (d'.rules (c.ι' k)).patch
  moving : ∀ k, ∀ x : Compact.neighbourhood A l,
    x.val ∈ (d.rules (c.ι k)).moving ↔ (m.equiv x).val ∈ (d'.rules (c.ι' k)).moving
  sub : ∀ k, (d.rules (c.ι k)).patch ⊆ Compact.neighbourhood A l
  sub' : ∀ k, (d'.rules (c.ι' k)).patch ⊆ Compact.neighbourhood A' l
  maps : ∀ k r r', P.agree r r' →
    (d.rules (c.ι k)).pass r = (d'.rules (c.ι' k)).pass r' ∧
    ∀ mark, (d.rules (c.ι k)).fail (r, mark) =
        (d'.rules (c.ι' k)).fail (r', c.mark k mark) ∧
      P.agree ((d.rules (c.ι k)).map mark r) ((d'.rules (c.ι' k)).map (c.mark k mark) r') ∧
      P.agree (((d.rules (c.ι k)).map mark).symm r)
        (((d'.rules (c.ι' k)).map (c.mark k mark)).symm r')
  cut : ∀ z : {z : X ⊕ Y // d.blockOf z ∈ Compact.neighbourhood A l},
    patchCutoffs d d' P z.val (T0 P z).val

/-- Two words with the same common labels and corresponding marks. -/
structure Twin (c : Corr K d d' U U') (g : d.Word) (g' : d'.Word) : Prop where
  att : ∃ L : List (Σ k : K, Option (d.rules (c.ι k)).Mark),
    g.attempts = L.map (fun a => ⟨c.ι a.1, a.2⟩) ∧
      g'.attempts = L.map (fun a => ⟨c.ι' a.1, a.2.map (c.mark a.1)⟩)
  supp : ∃ S : Finset K, g.1.1 = S.map c.ι ∧ g'.1.1 = S.map c.ι'
  failures : ∃ F : Finset K, g.1.failures = F.map c.ι ∧ g'.1.failures = F.map c.ι'
  count : g.1.count = g'.1.count

variable {P} {c : Corr K d d' U U'} {g : d.Word} {g' : d'.Word}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] in
theorem fold_agree (H : Agrees P c) (L : List (Σ k : K, Option (d.rules (c.ι k)).Mark))
    (r : State X Y n) (r' : State X' Y' n) (h : P.agree r r') :
    P.agree
      ((L.map fun a => (⟨c.ι a.1, a.2⟩ : Attempt d.rules)).foldl
        (fun z a => (attemptMap a).symm z) r)
      ((L.map fun a => (⟨c.ι' a.1, a.2.map (c.mark a.1)⟩ : Attempt d'.rules)).foldl
        (fun z a => (attemptMap a).symm z) r') := by
  induction L generalizing r r' with
  | nil => exact h
  | cons a L ih =>
    obtain ⟨k, _ | mark⟩ := a
    · exact ih _ _ h
    · exact ih _ _ ((H.maps k r r' h).2 mark).2.2

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] in
theorem undo_agree (H : Agrees P c) (t : Twin c g g') (r : State X Y n)
    (r' : State X' Y' n) (h : P.agree r r') : P.agree (g.undo r) (g'.undo r') := by
  obtain ⟨L, h1, h2⟩ := t.att
  unfold Word.undo
  rw [h1, h2, ← List.map_reverse, ← List.map_reverse]
  exact fold_agree H L.reverse r r' h

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] in
theorem preTest_agree (H : Agrees P c) (t : Twin c g g') (r : State X Y n)
    (r' : State X' Y' n) (h : P.agree r r') (i : ℕ) :
    P.agree (d.preTest g r i) (d'.preTest g' r' i) := by
  obtain ⟨L, h1, h2⟩ := t.att
  unfold StepData.preTest
  rw [h1, h2, ← List.map_drop, ← List.map_drop, ← List.map_reverse, ← List.map_reverse]
  exact fold_agree H _ r r' h

omit [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] [NeZero R] [NeZero R'] in
theorem twin_length (t : Twin c g g') : g.1.2.1.val = g'.1.2.1.val := by
  obtain ⟨L, h1, h2⟩ := t.att
  have e1 := congrArg List.length h1
  have e2 := congrArg List.length h2
  simp only [Word.attempts, List.length_ofFn, List.length_map] at e1 e2
  exact e1.trans e2.symm

omit [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] [NeZero R] [NeZero R'] in
theorem twin_attempt (t : Twin c g g') (h : g.1.2.1.val = g'.1.2.1.val)
    (i : Fin g.1.2.1.val) :
    ∃ (k : K) (o : Option (d.rules (c.ι k)).Mark), g.attempt i = ⟨c.ι k, o⟩ ∧
      g'.attempt (finCongr h i) = ⟨c.ι' k, o.map (c.mark k)⟩ := by
  obtain ⟨L, h1, h2⟩ := t.att
  have hL : i.val < L.length := by
    have e1 := congrArg List.length h1
    simp only [Word.attempts, List.length_ofFn, List.length_map] at e1
    exact e1 ▸ i.isLt
  refine ⟨(getElem L i.val hL).1, (getElem L i.val hL).2, ?_, ?_⟩
  · have e := congrArg (fun M : List (Attempt d.rules) => M[i.val]?) h1
    simp only [Word.attempts, List.getElem?_ofFn, List.getElem?_map,
      List.getElem?_eq_getElem hL, Option.map_some] at e
    rw [dite_eq_left i.isLt] at e
    exact Option.some.inj e
  · have e := congrArg (fun M : List (Attempt d'.rules) => M[i.val]?) h2
    simp only [Word.attempts, List.getElem?_ofFn, List.getElem?_map,
      List.getElem?_eq_getElem hL, Option.map_some] at e
    rw [dite_eq_left (show i.val < g'.1.2.1.val from h ▸ i.isLt)] at e
    exact Option.some.inj e

section Factors

variable {C c₀ cPath : ℝ} {Q : ℕ} (hd : RuleProperties d C Q c₀ cPath)
  (hd' : RuleProperties d' C Q c₀ cPath) (hs : RuleSmooth d C Q) (hs' : RuleSmooth d' C Q)

omit [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype J] [LinearOrder J]
  [NeZero R'] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem symm_fixed {j : J} (hloc : (d.rules j).Local) (mark : (d.rules j).Mark)
    (r : Config (X ⊕ Y) n) (z : X ⊕ Y) (hz : d.blockOf z ∉ (d.rules j).moving) :
    stateMap ((d.rules j).map mark).symm r z = r z := by
  set u := ((d.rules j).map mark).symm (splitState r) with hu
  have hv : (d.rules j).map mark u = splitState r := Equiv.apply_symm_apply _ _
  change joinState u z = r z
  cases z with
  | inl x =>
    have h := hloc.2.1 u mark x hz
    rw [hv] at h
    exact h.symm
  | inr y =>
    have h := hloc.2.2.1 u mark y hz
    rw [hv] at h
    exact h.symm

include hd hd' hs hs' in
/-- The inverse area Jacobians of corresponding marks agree. -/
theorem invJac_agree (H : Agrees P c) (k : K) (mark : (d.rules (c.ι k)).Mark)
    (r : State X Y n) (r' : State X' Y' n) (h : P.agree r r') :
    d.invJac (c.ι k) mark r = d'.invJac (c.ι' k) (c.mark k mark) r' := by
  classical
  have hmem : ∀ z, d.blockOf z ∈ (d.rules (c.ι k)).moving →
      d.blockOf z ∈ Compact.neighbourhood A l := fun z hz =>
    H.sub k ((hd.locality _).1 hz)
  have hmem' : ∀ z, d'.blockOf z ∈ (d'.rules (c.ι' k)).moving →
      d'.blockOf z ∈ Compact.neighbourhood A' l := fun z hz =>
    H.sub' k ((hd'.locality _).1 hz)
  have hiff : ∀ z : {z : X ⊕ Y // d.blockOf z ∈ Compact.neighbourhood A l},
      d.blockOf z.val ∈ (d.rules (c.ι k)).moving ↔
        d'.blockOf (T0 P z).val ∈ (d'.rules (c.ι' k)).moving := by
    intro z
    rw [blockOf_T0]
    exact H.moving k ⟨_, z.2⟩
  let τ : {z : X ⊕ Y // d.blockOf z ∈ (d.rules (c.ι k)).moving} ≃
      {z : X' ⊕ Y' // d'.blockOf z ∈ (d'.rules (c.ι' k)).moving} :=
    { toFun := fun z => ⟨(T0 P ⟨z.val, hmem _ z.2⟩).val, (hiff _).1 z.2⟩
      invFun := fun z => ⟨((T0 P).symm ⟨z.val, hmem' _ z.2⟩).val, (hiff _).2 (by
        rw [(T0 P).apply_symm_apply]
        exact z.2)⟩
      left_inv := fun z => by
        refine Subtype.ext ?_
        change ((T0 P).symm (T0 P ⟨z.val, hmem _ z.2⟩)).val = z.val
        rw [(T0 P).symm_apply_apply]
      right_inv := fun z => by
        refine Subtype.ext ?_
        change (T0 P ((T0 P).symm ⟨z.val, hmem' _ z.2⟩)).val = z.val
        rw [(T0 P).apply_symm_apply] }
  have hag := (agree_iff P r r').1 h
  refine areaJac_eq_of_local (fun z => d.blockOf z ∈ (d.rules (c.ι k)).moving)
    (fun z => d'.blockOf z ∈ (d'.rules (c.ι' k)).moving) τ
    (fun z => hs.maps _ mark z _ (Or.inr rfl))
    (fun z => hs'.maps _ (c.mark k mark) z _ (Or.inr rfl))
    (fun r z hz => symm_fixed (hd.locality _) mark r z hz)
    (fun r z hz => symm_fixed (hd'.locality _) (c.mark k mark) r z hz)
    (joinState r) (joinState r') (fun z => hag ⟨z.val, hmem _ z.2⟩) fun u z => ?_
  set q := glueM (fun z => d.blockOf z ∈ (d.rules (c.ι k)).moving) u (joinState r) with hq
  set q' := glueM (fun z => d'.blockOf z ∈ (d'.rules (c.ι' k)).moving)
    (fun z => u (τ.symm z)) (joinState r') with hq'
  have hjs : ∀ {V W : Type} (s : Config (V ⊕ W) n), joinState (splitState s) = s := by
    intro V W s
    funext z
    cases z <;> rfl
  have hsplit : P.agree (splitState q) (splitState q') := by
    refine (agree_iff P _ _).2 fun w => ?_
    rw [hjs, hjs, hq, hq']
    unfold glueM
    by_cases hw : d.blockOf w.val ∈ (d.rules (c.ι k)).moving
    · rw [dite_eq_left hw, dite_eq_left ((hiff w).1 hw)]
      refine congrArg u (Subtype.ext ?_)
      exact (congrArg Subtype.val ((T0 P).symm_apply_apply w)).symm
    · rw [dite_eq_right hw, dite_eq_right (mt (hiff w).2 hw)]
      exact hag w
  have key := ((H.maps k _ _ hsplit).2 mark).2.2
  exact (agree_iff P _ _).1 key ⟨z.val, hmem _ z.2⟩

/-- The Jacobian factor of one attempt. -/
def jacTerm (d : StepData X Y (Site R R) J n) (a : Attempt d.rules) (z : State X Y n) : ℝ :=
  match a.2 with
  | none => 1
  | some mark => d.invJac a.1 mark z

/-- The probability factor of one attempt. -/
def densTerm (d : StepData X Y (Site R R) J n) (a : Attempt d.rules) (z : State X Y n) : ℝ :=
  match a.2 with
  | none => (d.rules a.1).pass z
  | some mark => (d.rules a.1).fail (z, mark)

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R] in
theorem jacobian_eq (g : d.Word) (r : State X Y n) :
    d.jacobian g r = ∏ i, jacTerm d (g.attempt i) (d.preTest g r (i.val + 1)) := by
  unfold StepData.jacobian
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold jacTerm
  split <;> rename_i h <;> simp only [h]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem attemptDensity_eq (g : d.Word) (r : State X Y n) (i : Fin g.1.2.1.val) :
    d.attemptDensity g r i = densTerm d (g.attempt i) (d.preTest g r i.val) := by
  unfold StepData.attemptDensity densTerm
  split <;> rename_i h <;> simp only [h]

include hd hd' hs hs' in
theorem jacobian_agree (H : Agrees P c) (t : Twin c g g') (r : State X Y n)
    (r' : State X' Y' n) (h : P.agree r r') : d.jacobian g r = d'.jacobian g' r' := by
  have hlen := twin_length t
  rw [jacobian_eq, jacobian_eq]
  refine Fintype.prod_equiv (finCongr hlen) _ _ fun i => ?_
  obtain ⟨k, o, e1, e2⟩ := twin_attempt t hlen i
  have hp := preTest_agree H t r r' h (i.val + 1)
  change _ = jacTerm d' (g'.attempt (finCongr hlen i)) (d'.preTest g' r' (i.val + 1))
  rw [e1, e2]
  cases o with
  | none => rfl
  | some mark => exact invJac_agree hd hd' hs hs' H k mark _ _ hp

omit [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] [NeZero R] [NeZero R'] in
theorem last_iff (t : Twin c g g') (h : g.1.2.1.val = g'.1.2.1.val) (i : Fin g.1.2.1.val) :
    d.last g i ↔ d'.last g' (finCongr h i) := by
  have key : ∀ j : Fin g.1.2.1.val, (g.attempt j).1 = (g.attempt i).1 ↔
      (g'.attempt (finCongr h j)).1 = (g'.attempt (finCongr h i)).1 := by
    intro j
    obtain ⟨k, o, e1, e2⟩ := twin_attempt t h i
    obtain ⟨k₂, o₂, f1, f2⟩ := twin_attempt t h j
    rw [e1, e2, f1, f2]
    exact c.ι.injective.eq_iff.trans c.ι'.injective.eq_iff.symm
  unfold StepData.last
  refine (finCongr h).forall_congr fun j => ?_
  exact imp_congr Iff.rfl (not_congr (key j))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype X'] [Fintype Y']
  [DecidableEq X'] [DecidableEq Y'] in
theorem density_agree (H : Agrees P c) (t : Twin c g g') (r : State X Y n)
    (r' : State X' Y' n) (h : P.agree r r') :
    (∏ i, open Classical in if d.last g i then 1 else d.attemptDensity g r i) =
      ∏ i, open Classical in if d'.last g' i then 1 else d'.attemptDensity g' r' i := by
  classical
  have hlen := twin_length t
  refine Fintype.prod_equiv (finCongr hlen) _ _ fun i => ?_
  refine if_congr (last_iff t hlen i) rfl ?_
  obtain ⟨k, o, e1, e2⟩ := twin_attempt t hlen i
  have hp := preTest_agree H t r r' h i.val
  rw [attemptDensity_eq, attemptDensity_eq]
  change _ = densTerm d' (g'.attempt (finCongr hlen i)) (d'.preTest g' r' i.val)
  rw [e1, e2]
  cases o with
  | none => exact (H.maps k _ _ hp).1
  | some mark => exact ((H.maps k _ _ hp).2 mark).1

include hd hd' in
omit [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y'] in
theorem cutoff_agree (H : Agrees P c) (t : Twin c g g') (r : State X Y n)
    (r' : State X' Y' n) (h : P.agree r r') :
    ∏ z ∈ d.cutoffsFor g, d.cutoff z (g.undo r) =
      ∏ z ∈ d'.cutoffsFor g', d'.cutoff z (g'.undo r') := by
  obtain ⟨F, hF, hF'⟩ := t.failures
  have hu := undo_agree H t r r' h
  have mem : ∀ z, z ∈ d.cutoffsFor g ↔
      ∃ k ∈ F, (d.cutoffPatch z ∩ (d.rules (c.ι k)).moving).Nonempty := by
    intro z
    simp only [StepData.cutoffsFor, Word.moving, hF, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨hy1, hy2⟩ := Finset.mem_inter.1 hy
      obtain ⟨j, hj, hy3⟩ := Finset.mem_biUnion.1 hy2
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hj
      exact ⟨k, hk, y, Finset.mem_inter.2 ⟨hy1, hy3⟩⟩
    · rintro ⟨k, hk, y, hy⟩
      obtain ⟨hy1, hy2⟩ := Finset.mem_inter.1 hy
      exact ⟨y, Finset.mem_inter.2 ⟨hy1, Finset.mem_biUnion.2
        ⟨_, Finset.mem_map_of_mem _ hk, hy2⟩⟩⟩
  have mem' : ∀ z, z ∈ d'.cutoffsFor g' ↔
      ∃ k ∈ F, (d'.cutoffPatch z ∩ (d'.rules (c.ι' k)).moving).Nonempty := by
    intro z
    simp only [StepData.cutoffsFor, Word.moving, hF', Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨hy1, hy2⟩ := Finset.mem_inter.1 hy
      obtain ⟨j, hj, hy3⟩ := Finset.mem_biUnion.1 hy2
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hj
      exact ⟨k, hk, y, Finset.mem_inter.2 ⟨hy1, hy3⟩⟩
    · rintro ⟨k, hk, y, hy⟩
      obtain ⟨hy1, hy2⟩ := Finset.mem_inter.1 hy
      exact ⟨y, Finset.mem_inter.2 ⟨hy1, Finset.mem_biUnion.2
        ⟨_, Finset.mem_map_of_mem _ hk, hy2⟩⟩⟩
  have inside : ∀ z ∈ d.cutoffsFor g, d.blockOf z ∈ Compact.neighbourhood A l ∧
      d.cutoffPatch z ⊆ Compact.neighbourhood A l := by
    intro z hz
    obtain ⟨k, -, hk⟩ := (mem z).1 hz
    have hsub := (hd.cutoffPatch z _ hk).trans (H.sub k)
    exact ⟨hsub (hd.cutoffCentre z), hsub⟩
  have inside' : ∀ z ∈ d'.cutoffsFor g', d'.blockOf z ∈ Compact.neighbourhood A' l ∧
      d'.cutoffPatch z ⊆ Compact.neighbourhood A' l := by
    intro z hz
    obtain ⟨k, -, hk⟩ := (mem' z).1 hz
    have hsub := (hd'.cutoffPatch z _ hk).trans (H.sub' k)
    exact ⟨hsub (hd'.cutoffCentre z), hsub⟩
  refine Finset.prod_bij (fun z hz => (T0 P ⟨z, (inside z hz).1⟩).val) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨k, hk, y, hy⟩ := (mem z).1 hz
    obtain ⟨hy1, hy2⟩ := Finset.mem_inter.1 hy
    obtain ⟨-, -, corr, -⟩ := H.cut ⟨z, (inside z hz).1⟩ (Or.inl (inside z hz).2)
    have hyn := (inside z hz).2 hy1
    exact (mem' _).2 ⟨k, hk, _, Finset.mem_inter.2
      ⟨(corr ⟨y, hyn⟩).1 hy1, (H.moving k ⟨y, hyn⟩).1 hy2⟩⟩
  · intro a ha b hb e
    exact congrArg Subtype.val ((T0 P).injective (Subtype.ext e))
  · intro z' hz'
    obtain ⟨k, hk, y', hy⟩ := (mem' z').1 hz'
    obtain ⟨hy1, hy2⟩ := Finset.mem_inter.1 hy
    set z := (T0 P).symm ⟨z', (inside' z' hz').1⟩ with hz
    have hTz : (T0 P z).val = z' := by
      rw [hz, (T0 P).apply_symm_apply]
    obtain ⟨-, -, corr, -⟩ := H.cut z (Or.inr (hTz.symm ▸ (inside' z' hz').2))
    have hyn := (inside' z' hz').2 hy1
    set y := m.equiv.symm ⟨y', hyn⟩ with hy_def
    have hmy : (m.equiv y).val = y' := by
      rw [hy_def, m.equiv.apply_symm_apply]
    have hmem : z.val ∈ d.cutoffsFor g := by
      refine (mem _).2 ⟨k, hk, y.val, Finset.mem_inter.2 ⟨(corr y).2 ?_,
        (H.moving k y).2 (hmy.symm ▸ hy2)⟩⟩
      rw [hmy, hTz]
      exact hy1
    exact ⟨z.val, hmem, hTz⟩
  · intro z hz
    obtain ⟨-, -, -, val⟩ := H.cut ⟨z, (inside z hz).1⟩ (Or.inl (inside z hz).2)
    exact val _ _ hu

include hd hd' hs hs' in
/-- Corresponding words have equal local weights. -/
theorem weight_agree (H : Agrees P c) (t : Twin c g g') (r : State X Y n)
    (r' : State X' Y' n) (h : P.agree r r') :
    d.localWeight g r = d'.localWeight g' r' := by
  unfold StepData.localWeight
  rw [jacobian_agree hd hd' hs hs' H t r r' h, density_agree H t r r' h,
    cutoff_agree hd hd' H t r r' h]

end Factors

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] in
theorem sites_agree (H : Agrees P c) (t : Twin c g g') (x : Compact.neighbourhood A l) :
    x.val ∈ g.sites ↔ (m.equiv x).val ∈ g'.sites := by
  obtain ⟨S, h1, h2⟩ := t.supp
  unfold Word.sites
  rw [h1, h2]
  simp only [Finset.mem_biUnion, Finset.mem_map]
  constructor
  · rintro ⟨j, ⟨k, hk, rfl⟩, hx⟩
    exact ⟨_, ⟨k, hk, rfl⟩, (H.patch k x).1 hx⟩
  · rintro ⟨j, ⟨k, hk, rfl⟩, hx⟩
    exact ⟨_, ⟨k, hk, rfl⟩, (H.patch k x).2 hx⟩

end
end SigmaModel.HistoryRetainedMatch
