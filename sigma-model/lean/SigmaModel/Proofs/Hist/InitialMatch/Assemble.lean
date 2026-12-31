module

public import SigmaModel.Statements.Hist.Matches
import SigmaModel.Proofs.Ends.Geometry
import SigmaModel.Proofs.Hist.PatchMatch.Proof
import SigmaModel.Proofs.Hist.PatchMatch.RulesExtend

/-!
# Matched rules from facts on the test patches, the passes and the cutoffs (P2:L1769, L2139–2150)

General step for `HistoryInitialMatch.Stmt` (and the other match statements). The match
statements of p.cpt.moves compare the rules label by label near the test patch. Here they give one
`MatchedRules`: the label equivalence, the rules, marks, maps, inverse maps and paths follow from
the agreement near each label, `Local` and `PathMaps`. What is left are facts on literal
functions: a correspondence `Rel` of the labels which carries the test patches, the agreement of
the rules near related labels, and the cutoffs.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryInitialMatch

variable {X Y J X' Y' J' : Type} {R R' n : ℕ} [NeZero R] [NeZero R']

/-- Restriction of a patch map to a smaller match. -/
private def restrict {block : X → Site R R} {obs : Y → Site R R}
    {block' : X' → Site R' R'} {obs' : Y' → Site R' R'}
    {A F : Finset (Site R R)} {A' F' : Finset (Site R' R')} {l s : ℕ}
    {m : Match A A' l} {m₁ : Match F F' s} (P : RulePatchMap block obs block' obs' m)
    (hsub : neighbourhood F s ⊆ neighbourhood A l)
    (key : ∀ x : neighbourhood A l,
      x.val ∈ neighbourhood F s ↔ (m.equiv x).val ∈ neighbourhood F' s)
    (hsub' : neighbourhood F' s ⊆ neighbourhood A' l)
    (hm : ∀ (x : neighbourhood F s) (h : x.val ∈ neighbourhood A l),
      (m₁.equiv x).val = (m.equiv ⟨x.val, h⟩).val) :
    RulePatchMap block obs block' obs' m₁ where
  fine :=
    { toFun := fun x => ⟨(P.fine ⟨x.val, hsub x.property⟩).val, by
        rw [P.fine_block]; exact (key _).mp x.property⟩
      invFun := fun y => ⟨(P.fine.symm ⟨y.val, hsub' y.property⟩).val, by
        have h := P.fine_block (P.fine.symm ⟨y.val, hsub' y.property⟩)
        rw [Equiv.apply_symm_apply] at h
        refine (key ⟨_, (P.fine.symm ⟨y.val, hsub' y.property⟩).property⟩).mpr ?_
        rw [← h]; exact y.property⟩
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  observation :=
    { toFun := fun x => ⟨(P.observation ⟨x.val, hsub x.property⟩).val, by
        rw [P.obs_block]; exact (key _).mp x.property⟩
      invFun := fun y => ⟨(P.observation.symm ⟨y.val, hsub' y.property⟩).val, by
        have h := P.obs_block (P.observation.symm ⟨y.val, hsub' y.property⟩)
        rw [Equiv.apply_symm_apply] at h
        refine (key ⟨_, (P.observation.symm ⟨y.val, hsub' y.property⟩).property⟩).mpr ?_
        rw [← h]; exact y.property⟩
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  fine_block x := by
    have := P.fine_block ⟨x.val, hsub x.property⟩
    exact this.trans (hm ⟨block x.val, x.property⟩ (hsub x.property)).symm
  obs_block x := by
    have := P.obs_block ⟨x.val, hsub x.property⟩
    exact this.trans (hm ⟨obs x.val, x.property⟩ (hsub x.property)).symm

/-- Agreement of the rules along the whole match, from the agreement along every match about the
test patches which restricts the given one. -/
private theorem rulesAgree_of_near [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    {block : X → Site R R} {obs : Y → Site R R}
    {block' : X' → Site R' R'} {obs' : Y' → Site R' R'}
    {A F : Finset (Site R R)} {A' F' : Finset (Site R' R')} {l s : ℕ} {m : Match A A' l}
    (P : RulePatchMap block obs block' obs' m)
    {j : MoveRule X Y (Site R R) block obs n} {j' : MoveRule X' Y' (Site R' R') block' obs' n}
    {paths : Bool} {B : ℝ} (hj : j.Local) (hj' : j'.Local)
    (hp : paths = true → j.PathMaps B) (hp' : paths = true → j'.PathMaps B)
    (hls : l / 2 + s ≤ l)
    (hF : F ⊆ neighbourhood A (l / 2)) (hF' : F' ⊆ neighbourhood A' (l / 2))
    (hFF : ∀ x : neighbourhood A l, x.val ∈ F ↔ (m.equiv x).val ∈ F')
    (hM : ∀ m₁ : Match F F' s, m₁.sameGrid = m.sameGrid →
      ∀ P₁ : RulePatchMap block obs block' obs' m₁, m₁.sign = m.sign →
        (∀ (x : {x : X // block x ∈ neighbourhood F s}) (h : block x.val ∈ neighbourhood A l),
          (P₁.fine x).val = (P.fine ⟨x.val, h⟩).val) →
        (∀ (y : {y : Y // obs y ∈ neighbourhood F s}) (h : obs y.val ∈ neighbourhood A l),
          (P₁.observation y).val = (P.observation ⟨y.val, h⟩).val) →
        P₁.rulesAgree j j' paths) :
    P.rulesAgree j j' paths := by
  obtain ⟨G, m₁, hG, g1, g2, -, h1, h2, h3⟩ :=
    HistoryPatchMatch.proof R R' A A' l m F s hF hls
  have hsubA : F ⊆ neighbourhood A l := hF.trans (nbhd_mono (Nat.div_le_self l 2))
  have hsubA' : F' ⊆ neighbourhood A' l := hF'.trans (nbhd_mono (Nat.div_le_self l 2))
  have hself : ∀ {S : ℕ} [NeZero S] (E : Finset (Site S S)), ∀ x ∈ E, x ∈ neighbourhood E s :=
    fun E x hx => mem_nbhd.mpr ⟨x, hx, by simp [siteDist]⟩
  obtain rfl : G = F' := by
    ext y
    constructor
    · intro hy
      have hc := m₁.changed (m₁.equiv.symm ⟨y, hself G y hy⟩)
      rw [Equiv.apply_symm_apply] at hc
      have hx := hc.mpr hy
      have := h3 (m₁.equiv.symm ⟨y, hself G y hy⟩) (hsubA hx)
      rw [Equiv.apply_symm_apply] at this
      have hy' := (hFF ⟨_, hsubA hx⟩).mp hx
      rwa [← this] at hy'
    · intro hy
      have hx := (hFF (m.equiv.symm ⟨y, hsubA' hy⟩)).mpr
        (by rw [Equiv.apply_symm_apply]; exact hy)
      have hc := (m₁.changed ⟨_, hself _ _ hx⟩).mp hx
      rw [h3 _ (hsubA hx)] at hc
      simpa using hc
  have key : ∀ x : neighbourhood A l,
      x.val ∈ neighbourhood F s ↔ (m.equiv x).val ∈ neighbourhood G s := by
    intro x
    constructor
    · intro hx
      have := h3 ⟨x.val, hx⟩ x.property
      rw [Subtype.coe_eta] at this
      rw [← this]
      exact (m₁.equiv ⟨x.val, hx⟩).property
    · intro hx
      have h8 := h3 (m₁.equiv.symm ⟨_, hx⟩) (h1 (m₁.equiv.symm ⟨_, hx⟩).property)
      rw [Equiv.apply_symm_apply] at h8
      have h9 := m.equiv.injective (Subtype.ext h8)
      rw [h9]
      exact (m₁.equiv.symm ⟨_, hx⟩).property
  exact HistoryPatchMatch.rulesAgree_extend P (restrict P h1 key h2 h3) h1 h2 h3
    (fun _ => rfl) (fun _ => rfl) hj hj' hp hp'
    (hM m₁ g1 _ g2 (fun _ _ => rfl) (fun _ _ => rfl))

/-- `MatchedRules` from a correspondence `Rel` of the labels which carries the test patches of
the inner halves, the agreement of the rules near related labels, and the cutoffs. -/
theorem matchedRules_of
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
    [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype J']
    (d : StepData X Y (Site R R) J n) (d' : StepData X' Y' (Site R' R') J' n)
    {A : Finset (Site R R)} {A' : Finset (Site R' R')} {l s : ℕ} {m : Match A A' l}
    (P : RulePatchMap d.block d.obsBlock d'.block d'.obsBlock m)
    (patch : J → Finset (Site R R)) (patch' : J' → Finset (Site R' R'))
    {B : ℝ} (hloc : ∀ j, (d.rules j).Local) (hloc' : ∀ j, (d'.rules j).Local)
    (hpm : d.hasPaths = true →
      (∀ j, (d.rules j).PathMaps B) ∧ ∀ j, (d'.rules j).PathMaps B)
    (hsub : ∀ j, patch j ⊆ (d.rules j).patch) (hsub' : ∀ j, patch' j ⊆ (d'.rules j).patch)
    (hls : l / 2 + s ≤ l)
    (Rel : J → J' → Prop)
    (hRel : ∀ j j', Rel j j' →
      patch j ⊆ neighbourhood A (l / 2) ∧ patch' j' ⊆ neighbourhood A' (l / 2) ∧
      ∀ x : neighbourhood A l, x.val ∈ patch j ↔ (m.equiv x).val ∈ patch' j')
    (r1 : ∀ j, patch j ⊆ neighbourhood A (l / 2) → ∃ j', Rel j j')
    (r2 : ∀ j', patch' j' ⊆ neighbourhood A' (l / 2) → ∃ j, Rel j j')
    (u1 : ∀ j j' k', Rel j j' → Rel j k' → j' = k')
    (u2 : ∀ j k j', Rel j j' → Rel k j' → j = k)
    (hM : ∀ j j', Rel j j' → ∀ m₁ : Match (patch j) (patch' j') s, m₁.sameGrid = m.sameGrid →
      ∀ P₁ : RulePatchMap d.block d.obsBlock d'.block d'.obsBlock m₁, m₁.sign = m.sign →
        (∀ (x : {x : X // d.block x ∈ neighbourhood (patch j) s})
          (h : d.block x.val ∈ neighbourhood A l),
          (P₁.fine x).val = (P.fine ⟨x.val, h⟩).val) →
        (∀ (y : {y : Y // d.obsBlock y ∈ neighbourhood (patch j) s})
          (h : d.obsBlock y.val ∈ neighbourhood A l),
          (P₁.observation y).val = (P.observation ⟨y.val, h⟩).val) →
        P₁.rulesAgree (d.rules j) (d'.rules j') d.hasPaths)
    (hf : ∀ x, patchCutoffs d d' P (Sum.inl x.val) (Sum.inl (P.fine x).val))
    (ho : ∀ y, patchCutoffs d d' P (Sum.inr y.val) (Sum.inr (P.observation y).val)) :
    Nonempty (MatchedRules d d' P) := by
  classical
  have agree : ∀ j j', Rel j j' → P.rulesAgree (d.rules j) (d'.rules j') d.hasPaths := by
    intro j j' hj
    obtain ⟨a, b, c⟩ := hRel j j' hj
    exact rulesAgree_of_near P (hloc j) (hloc' j') (fun h => (hpm h).1 j)
      (fun h => (hpm h).2 j') hls a b c (hM j j' hj)
  have half : ∀ x : neighbourhood A l,
      x.val ∈ neighbourhood A (l / 2) ↔ (m.equiv x).val ∈ neighbourhood A' (l / 2) :=
    fun x => match_nbhd_iff m (Nat.div_le_self l 2) x
  -- the patches of related rules lie in the inner halves together
  have together : ∀ j j', Rel j j' →
      ((d.rules j).patch ⊆ neighbourhood A (l / 2) ↔
        (d'.rules j').patch ⊆ neighbourhood A' (l / 2)) := by
    intro j j' hj
    obtain ⟨a1, a2, a3, -⟩ := agree j j' hj
    constructor
    · intro h y hy
      have hx := (a3 (m.equiv.symm ⟨y, a2 hy⟩)).mpr
        (by rw [Equiv.apply_symm_apply]; exact hy)
      have := (half _).mp (h hx)
      rwa [Equiv.apply_symm_apply] at this
    · intro h x hx
      exact (half ⟨x, a1 hx⟩).mpr (h ((a3 ⟨x, a1 hx⟩).mp hx))
  choose f hfR using r1
  choose g hgR using r2
  have in1 : ∀ j, (d.rules j).patch ⊆ neighbourhood A (l / 2) →
      patch j ⊆ neighbourhood A (l / 2) := fun j h => (hsub j).trans h
  have in2 : ∀ j, (d'.rules j).patch ⊆ neighbourhood A' (l / 2) →
      patch' j ⊆ neighbourhood A' (l / 2) := fun j h => (hsub' j).trans h
  refine ⟨{
    labels :=
      { toFun := fun j => ⟨f j.val (in1 _ j.property),
          (together _ _ (hfR _ _)).mp j.property⟩
        invFun := fun j => ⟨g j.val (in2 _ j.property),
          (together _ _ (hgR _ _)).mpr j.property⟩
        left_inv := fun j => Subtype.ext (u2 _ _ _ (hgR _ _) (hfR _ _))
        right_inv := fun j => Subtype.ext (u1 _ _ _ (hfR _ _) (hgR _ _)) }
    rules := fun j => agree _ _ (hfR _ _)
    fineCutoffs := hf
    noiseCutoffs := ho }⟩

end SigmaModel.HistoryInitialMatch
