module

public import SigmaModel.Proofs.Hist.PatchMatch.Proof
public import SigmaModel.Proofs.Hist.PatchMatch.RulesExtend
public import SigmaModel.Proofs.Ends.Geometry

/-!
# Assembling matched history rules

P2:L1769, P2:L2139–2150 and P2:L2176.

-/

public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryObservationMatch

variable {X Y J X' Y' J' : Type}
  [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype J']
  {R R' n : ℕ} [NeZero R] [NeZero R']

/-- Restriction of a patch map to a smaller match. -/
def restrict {block : X → Site R R} {obs : Y → Site R R}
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

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [DecidableEq X'] [DecidableEq Y']
  [Fintype J'] in
/-- Assemble `MatchedRules` from the prescribed passes, test patches and cutoffs.
The comparison near a label extends to the whole patch by `Local` and `PathMaps`. -/
theorem assemble
    (d : StepData X Y (Site R R) J n) (d' : StepData X' Y' (Site R' R') J' n)
    {A : Finset (Site R R)} {A' : Finset (Site R' R')} {l s : ℕ} {m : Match A A' l}
    (P : RulePatchMap d.block d.obsBlock d'.block d'.obsBlock m)
    (p : PassData X Y (Site R R) J n) (p' : PassData X' Y' (Site R' R') J' n)
    {B : ℝ} (hloc : ∀ j, (d.rules j).Local) (hloc' : ∀ j, (d'.rules j).Local)
    (hpm : d.hasPaths = true → (∀ j, (d.rules j).PathMaps B) ∧ ∀ j, (d'.rules j).PathMaps B)
    (hsub : ∀ j, p.patch j ⊆ (d.rules j).patch) (hsub' : ∀ j, p'.patch j ⊆ (d'.rules j).patch)
    (hls : l / 2 + s ≤ l)
    (Rel : J → J' → Prop)
    (r1 : ∀ j, p.patch j ⊆ neighbourhood A (l / 2) → ∃ j', Rel j j')
    (r2 : ∀ j', p'.patch j' ⊆ neighbourhood A' (l / 2) → ∃ j, Rel j j')
    (u1 : ∀ j j' k', Rel j j' → Rel j k' → j' = k') (u2 : ∀ j k j', Rel j j' → Rel k j' → j = k)
    (hpatch : ∀ j j', Rel j j' →
      (p.patch j ⊆ neighbourhood A (l / 2) ∨ p'.patch j' ⊆ neighbourhood A' (l / 2)) →
      p.patch j ⊆ neighbourhood A (l / 2) ∧ p'.patch j' ⊆ neighbourhood A' (l / 2) ∧
      ∀ x : neighbourhood A l, x.val ∈ p.patch j ↔ (m.equiv x).val ∈ p'.patch j')
    /- the hypothesis `Matches` or `EndpointMatches`, used at the restriction of `P` -/
    (hM : ∀ j j', Rel j j' → p.patch j ⊆ neighbourhood A (l / 2) →
      ∀ (m₁ : Match (p.patch j) (p'.patch j') s) (P₁ : RulePatchMap d.block d.obsBlock
        d'.block d'.obsBlock m₁), m₁.sameGrid = m.sameGrid → m₁.sign = m.sign →
        (∀ (x : _) (h : d.block x.val ∈ neighbourhood A l),
          (P₁.fine x).val = (P.fine ⟨x.val, h⟩).val) →
        (∀ (x : _) (h : d.obsBlock x.val ∈ neighbourhood A l),
          (P₁.observation x).val = (P.observation ⟨x.val, h⟩).val) →
        P₁.rulesAgree (d.rules j) (d'.rules j') d.hasPaths)
    (hf : ∀ x, patchCutoffs d d' P (Sum.inl x.val) (Sum.inl (P.fine x).val))
    (ho : ∀ y, patchCutoffs d d' P (Sum.inr y.val) (Sum.inr (P.observation y).val)) :
    Nonempty (MatchedRules d d' P) := by
  classical
  -- the rules agree on the whole match
  have agree : ∀ j j', Rel j j' → p.patch j ⊆ neighbourhood A (l / 2) →
      P.rulesAgree (d.rules j) (d'.rules j') d.hasPaths := by
    intro j j' hj hp
    obtain ⟨F', m₁, hF', g1, g2, -, h1, h2, h3⟩ :=
      HistoryPatchMatch.proof R R' A A' l m (p.patch j) s hp hls
    have hAl : ∀ x ∈ p.patch j, x ∈ neighbourhood A l := fun x hx => by
      obtain ⟨-, a, ha, hd⟩ := Finset.mem_filter.mp (hp hx)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, by omega⟩
    have hAl' : ∀ x ∈ F', x ∈ neighbourhood A' l := fun x hx => by
      obtain ⟨-, a, ha, hd⟩ := Finset.mem_filter.mp (hF' hx)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, by omega⟩
    have hself : ∀ {S : ℕ} [NeZero S] (F : Finset (Site S S)), ∀ x ∈ F, x ∈ neighbourhood F s :=
      fun F x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, by simp [siteDist]⟩
    have ht := (hpatch j j' hj (Or.inl hp)).2.2
    have hlt := (hpatch j j' hj (Or.inl hp)).2.1
    have hFF : F' = p'.patch j' := by
      ext y
      constructor
      · intro hy
        have hc := m₁.changed (m₁.equiv.symm ⟨y, hself F' y hy⟩)
        rw [Equiv.apply_symm_apply] at hc
        have hx := hc.mpr hy
        have := h3 (m₁.equiv.symm ⟨y, hself F' y hy⟩) (hAl _ hx)
        rw [Equiv.apply_symm_apply] at this
        have hy' := (ht ⟨_, hAl _ hx⟩).mp hx
        rwa [← this] at hy'
      · intro hy
        have hyl : y ∈ neighbourhood A' l := by
          obtain ⟨-, a, ha, hd⟩ := Finset.mem_filter.mp (hlt hy)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, by omega⟩
        have hx := (ht (m.equiv.symm ⟨y, hyl⟩)).mpr (by rw [Equiv.apply_symm_apply]; exact hy)
        have hc := (m₁.changed ⟨_, hself _ _ hx⟩).mp hx
        rw [h3 _ (hAl _ hx)] at hc
        simpa using hc
    subst hFF
    have key : ∀ x : neighbourhood A l, x.val ∈ neighbourhood (p.patch j) s ↔
        (m.equiv x).val ∈ neighbourhood (p'.patch j') s := by
      intro x
      constructor
      · intro hx
        have := h3 ⟨x.val, hx⟩ x.property
        have e : (⟨x.val, x.property⟩ : neighbourhood A l) = x := rfl
        rw [e] at this
        rw [← this]; exact (m₁.equiv ⟨x.val, hx⟩).property
      · intro hx
        have h8 := h3 (m₁.equiv.symm ⟨_, hx⟩) (h1 (m₁.equiv.symm ⟨_, hx⟩).property)
        rw [Equiv.apply_symm_apply] at h8
        have h9 := m.equiv.injective (Subtype.ext h8)
        rw [h9]; exact (m₁.equiv.symm ⟨_, hx⟩).property
    exact HistoryPatchMatch.rulesAgree_extend P (restrict P h1 key h2 h3) h1 h2 h3
      (fun _ => rfl) (fun _ => rfl)
      (hloc j) (hloc' j') (fun h => (hpm h).1 j) (fun h => (hpm h).2 j')
      (hM j j' hj hp m₁ _ g1 g2 (fun _ _ => rfl) (fun _ _ => rfl))
  have half := match_nbhd_iff m (t := l / 2) (by omega)
  -- the patches of related rules lie in the inner halves together
  have together : ∀ j j', Rel j j' → p.patch j ⊆ neighbourhood A (l / 2) →
      ((d.rules j).patch ⊆ neighbourhood A (l / 2) ↔
        (d'.rules j').patch ⊆ neighbourhood A' (l / 2)) := by
    intro j j' hj hp
    obtain ⟨a1, a2, a3, -⟩ := agree j j' hj hp
    constructor
    · intro h y hy
      have hx := (a3 (m.equiv.symm ⟨y, a2 hy⟩)).mpr (by rw [Equiv.apply_symm_apply]; exact hy)
      have := (half _).mp (h hx)
      rwa [Equiv.apply_symm_apply] at this
    · intro h x hx
      exact (half ⟨x, a1 hx⟩).mpr (h ((a3 ⟨x, a1 hx⟩).mp hx))
  choose f hfR using r1
  choose g hgR using r2
  have in1 : ∀ j, (d.rules j).patch ⊆ neighbourhood A (l / 2) →
      p.patch j ⊆ neighbourhood A (l / 2) :=
    fun j h => (hsub j).trans h
  have in2 : ∀ j, (d'.rules j).patch ⊆ neighbourhood A' (l / 2) →
      p'.patch j ⊆ neighbourhood A' (l / 2) := fun j h => (hsub' j).trans h
  refine ⟨{
    labels :=
      { toFun := fun j => ⟨f j.val (in1 _ j.property),
          (together _ _ (hfR _ _) (in1 _ j.property)).mp j.property⟩
        invFun := fun j => ⟨g j.val (in2 _ j.property),
          (together _ _ (hgR _ _) (hpatch _ _ (hgR _ _) (Or.inr (in2 _ j.property))).1).mpr
            j.property⟩
        left_inv := fun j => Subtype.ext (u2 _ _ _ (hgR _ _) (hfR _ _))
        right_inv := fun j => Subtype.ext (u1 _ _ _ (hfR _ _) (hgR _ _)) }
    rules := fun j => agree _ _ (hfR _ _) (in1 _ j.property)
    fineCutoffs := hf
    noiseCutoffs := ho }⟩
end SigmaModel.HistoryObservationMatch
