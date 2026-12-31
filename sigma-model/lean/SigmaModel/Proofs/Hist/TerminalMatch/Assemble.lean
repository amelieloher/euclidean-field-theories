module

public import SigmaModel.Proofs.Hist.TerminalMatch.PatchRestrict

/-!
# `MatchedRules` from facts without rules, P2:L1769, L2139–2150

The agreement of two rules near one label, together with `Local` and `PathMaps`, gives their
agreement on the whole match. So `MatchedRules` follows from facts on the labels, the test
patches, the prescribed passes and the cutoffs. Used for HistoryTerminalMatch.


-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryTerminalMatch

/-- Agreement near the label extends to the whole match once the paths are local. -/
theorem rulesAgree_extend {X Y X' Y' : Type*} {R R' n : ℕ} [NeZero R] [NeZero R']
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    {block : X → Site R R} {obs : Y → Site R R}
    {block' : X' → Site R' R'} {obs' : Y' → Site R' R'}
    {A F : Finset (Site R R)} {A' F' : Finset (Site R' R')} {l s : ℕ}
    {m : Match A A' l} {m₁ : Match F F' s}
    (p : RulePatchMap block obs block' obs' m) (p₁ : RulePatchMap block obs block' obs' m₁)
    (hsub : neighbourhood F s ⊆ neighbourhood A l)
    (hsub' : neighbourhood F' s ⊆ neighbourhood A' l)
    (hm : ∀ (x : neighbourhood F s) (h : x.val ∈ neighbourhood A l),
      (m₁.equiv x).val = (m.equiv ⟨x.val, h⟩).val)
    (hf : ∀ x, (p₁.fine x).val = (p.fine ⟨x.val, hsub x.property⟩).val)
    (ho : ∀ y, (p₁.observation y).val = (p.observation ⟨y.val, hsub y.property⟩).val)
    {j : MoveRule X Y (Site R R) block obs n} {j' : MoveRule X' Y' (Site R' R') block' obs' n}
    {paths : Bool} {B : ℝ} (hj : j.Local) (hj' : j'.Local)
    (hp : paths = true → j.PathMaps B) (hp' : paths = true → j'.PathMaps B)
    (h : p₁.rulesAgree j j' paths) : p.rulesAgree j j' paths := by
  obtain ⟨h1, h2, h3, h4, e, h5, h6, h7⟩ := h
  -- the smaller neighbourhoods correspond
  have hback : ∀ x : neighbourhood A l, (m.equiv x).val ∈ neighbourhood F' s →
      x.val ∈ neighbourhood F s := by
    intro x hx
    have h8 := hm (m₁.equiv.symm ⟨_, hx⟩) (hsub (m₁.equiv.symm ⟨_, hx⟩).property)
    rw [Equiv.apply_symm_apply] at h8
    have h9 := m.equiv.injective (Subtype.ext h8)
    rw [h9]; exact (m₁.equiv.symm ⟨_, hx⟩).property
  have hset : ∀ (Q : Finset (Site R R)) (Q' : Finset (Site R' R')), Q ⊆ neighbourhood F s →
      Q' ⊆ neighbourhood F' s →
      (∀ x : neighbourhood F s, x.val ∈ Q ↔ (m₁.equiv x).val ∈ Q') →
      ∀ x : neighbourhood A l, x.val ∈ Q ↔ (m.equiv x).val ∈ Q' := by
    intro Q Q' hQ hQ' hQQ x
    constructor
    · intro hx
      have := (hQQ ⟨x.val, hQ hx⟩).mp hx
      rwa [hm _ x.property] at this
    · intro hx
      have hx' := hback x (hQ' hx)
      refine (hQQ ⟨x.val, hx'⟩).mpr ?_
      rwa [hm _ x.property]
  have hmov := hset j.moving j'.moving (hj.1.trans h1) (hj'.1.trans h2) h4
  have hres : ∀ (r : Config X n × Config Y n) (r' : Config X' n × Config Y' n),
      p.agree r r' → p₁.agree r r' := fun r r' hr =>
    ⟨fun x => by rw [hf]; exact hr.1 ⟨x.val, hsub x.property⟩,
      fun y => by rw [ho]; exact hr.2 ⟨y.val, hsub y.property⟩⟩
  -- maps which are the identity outside the moving sets
  have hext : ∀ (r r₁ : Config X n × Config Y n) (r' r₁' : Config X' n × Config Y' n),
      p.agree r r' → p₁.agree r₁ r₁' →
      (∀ x, block x ∉ j.moving → r₁.1 x = r.1 x) → (∀ y, obs y ∉ j.moving → r₁.2 y = r.2 y) →
      (∀ x, block' x ∉ j'.moving → r₁'.1 x = r'.1 x) →
      (∀ y, obs' y ∉ j'.moving → r₁'.2 y = r'.2 y) → p.agree r₁ r₁' := by
    intro r r₁ r' r₁' hr hr₁ a1 a2 a3 a4
    refine ⟨fun x => ?_, fun y => ?_⟩
    · by_cases hx : block x.val ∈ neighbourhood F s
      · have := hr₁.1 ⟨x.val, hx⟩
        rwa [hf] at this
      · have b1 : block x.val ∉ j.moving := fun h => hx (h1 (hj.1 h))
        have b2 : block' (p.fine x).val ∉ j'.moving := by
          rw [p.fine_block]
          exact fun h => b1 ((hmov ⟨block x.val, x.property⟩).mpr h)
        rw [a1 _ b1, a3 _ b2]
        exact hr.1 x
    · by_cases hy : obs y.val ∈ neighbourhood F s
      · have := hr₁.2 ⟨y.val, hy⟩
        rwa [ho] at this
      · have b1 : obs y.val ∉ j.moving := fun h => hy (h1 (hj.1 h))
        have b2 : obs' (p.observation y).val ∉ j'.moving := by
          rw [p.obs_block]
          exact fun h => b1 ((hmov ⟨obs y.val, y.property⟩).mpr h)
        rw [a2 _ b1, a4 _ b2]
        exact hr.2 y
  refine ⟨h1.trans hsub, h2.trans hsub', hset _ _ h1 h2 h3, hmov, e, h5, h6, fun r r' hr => ?_⟩
  obtain ⟨c1, c2⟩ := h7 r r' (hres r r' hr)
  refine ⟨c1, fun mark => ?_⟩
  obtain ⟨c3, c4, c5, c6⟩ := c2 mark
  have inv1 : ∀ x, block x ∉ j.moving → ((j.map mark).symm r).1 x = r.1 x := fun x hx => by
    have := hj.2.1 ((j.map mark).symm r) mark x hx
    rw [Equiv.apply_symm_apply] at this; exact this.symm
  have inv2 : ∀ y, obs y ∉ j.moving → ((j.map mark).symm r).2 y = r.2 y := fun y hy => by
    have := hj.2.2.1 ((j.map mark).symm r) mark y hy
    rw [Equiv.apply_symm_apply] at this; exact this.symm
  have inv3 : ∀ x, block' x ∉ j'.moving → ((j'.map (e mark)).symm r').1 x = r'.1 x :=
    fun x hx => by
      have := hj'.2.1 ((j'.map (e mark)).symm r') (e mark) x hx
      rw [Equiv.apply_symm_apply] at this; exact this.symm
  have inv4 : ∀ y, obs' y ∉ j'.moving → ((j'.map (e mark)).symm r').2 y = r'.2 y :=
    fun y hy => by
      have := hj'.2.2.1 ((j'.map (e mark)).symm r') (e mark) y hy
      rw [Equiv.apply_symm_apply] at this; exact this.symm
  refine ⟨c3, hext r _ r' _ hr c4 (hj.2.1 r mark) (hj.2.2.1 r mark) (hj'.2.1 r' (e mark))
    (hj'.2.2.1 r' (e mark)), hext r _ r' _ hr c5 inv1 inv2 inv3 inv4, fun hpt t h0 h1' => ?_⟩
  obtain ⟨f, g, hfg, -⟩ := (hp hpt).2.1 mark t h0 h1'
  obtain ⟨f', g', hfg', -⟩ := (hp' hpt).2.1 (e mark) t h0 h1'
  exact hext r _ r' _ hr (c6 hpt t h0 h1') (hfg r).2.2.1 (hfg r).2.2.2 (hfg' r').2.2.1
    (hfg' r').2.2.2

section

variable {X Y J X' Y' J' : Type} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
  {R R' n : ℕ} [NeZero R] [NeZero R']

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

/-- Rules which agree near one label, with test patch in the inner half, agree on the whole
match. -/
private theorem agree_of_near
    (d : StepData X Y (Site R R) J n) (d' : StepData X' Y' (Site R' R') J' n)
    {A : Finset (Site R R)} {A' : Finset (Site R' R')} {l s : ℕ} {m : Match A A' l}
    (P : RulePatchMap d.block d.obsBlock d'.block d'.obsBlock m)
    {B : ℝ} (hloc : ∀ j, (d.rules j).Local) (hloc' : ∀ j, (d'.rules j).Local)
    (hpm : d.hasPaths = true → (∀ j, (d.rules j).PathMaps B) ∧ ∀ j, (d'.rules j).PathMaps B)
    (hls : l / 2 + s ≤ l) {F : Finset (Site R R)} {G : Finset (Site R' R')} (j : J) (j' : J')
    (hF : F ⊆ neighbourhood A (l / 2)) (hG : G ⊆ neighbourhood A' (l / 2))
    (ht : ∀ x : neighbourhood A l, x.val ∈ F ↔ (m.equiv x).val ∈ G)
    (hM : ∀ (m₁ : Match F G s) (P₁ : RulePatchMap d.block d.obsBlock d'.block d'.obsBlock m₁),
      m₁.sameGrid = m.sameGrid → m₁.sign = m.sign →
      (∀ (x : _) (h : d.block x.val ∈ neighbourhood A l),
        (P₁.fine x).val = (P.fine ⟨x.val, h⟩).val) →
      (∀ (x : _) (h : d.obsBlock x.val ∈ neighbourhood A l),
        (P₁.observation x).val = (P.observation ⟨x.val, h⟩).val) →
      P₁.rulesAgree (d.rules j) (d'.rules j') d.hasPaths) :
    P.rulesAgree (d.rules j) (d'.rules j') d.hasPaths := by
  classical
  obtain ⟨F', m₁, hF', g1, g2, -, h1, h2, h3⟩ := patchMatch R R' A A' l m F s hF hls
  have hAl : ∀ x ∈ F, x ∈ neighbourhood A l := fun x hx => nbhd_mono (by omega) (hF hx)
  have hself : ∀ {S : ℕ} [NeZero S] (F : Finset (Site S S)), ∀ x ∈ F, x ∈ neighbourhood F s :=
    fun F x hx => mem_nbhd.mpr ⟨x, hx, by simp [siteDist]⟩
  have hFF : F' = G := by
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
      have hyl : y ∈ neighbourhood A' l := nbhd_mono (by omega) (hG hy)
      have hx := (ht (m.equiv.symm ⟨y, hyl⟩)).mpr (by rw [Equiv.apply_symm_apply]; exact hy)
      have hc := (m₁.changed ⟨_, hself _ _ hx⟩).mp hx
      rw [h3 _ (hAl _ hx)] at hc
      simpa using hc
  subst hFF
  have key : ∀ x : neighbourhood A l, x.val ∈ neighbourhood F s ↔
      (m.equiv x).val ∈ neighbourhood F' s := by
    intro x
    constructor
    · intro hx
      have := h3 ⟨x.val, hx⟩ x.property
      rw [Subtype.coe_eta] at this
      rw [← this]; exact (m₁.equiv ⟨x.val, hx⟩).property
    · intro hx
      have h8 := h3 (m₁.equiv.symm ⟨_, hx⟩) (h1 (m₁.equiv.symm ⟨_, hx⟩).property)
      rw [Equiv.apply_symm_apply] at h8
      have h9 := m.equiv.injective (Subtype.ext h8)
      rw [h9]; exact (m₁.equiv.symm ⟨_, hx⟩).property
  exact rulesAgree_extend P (restrict P h1 key h2 h3) h1 h2 h3 (fun _ => rfl) (fun _ => rfl)
    (hloc j) (hloc' j') (fun h => (hpm h).1 j) (fun h => (hpm h).2 j')
    (hM m₁ _ g1 g2 (fun _ _ => rfl) (fun _ _ => rfl))

/-- The whole of `MatchedRules` from facts on the prescribed passes, the test patches and the
cutoffs, which are literal functions. -/
theorem assemble
    (d : StepData X Y (Site R R) J n) (d' : StepData X' Y' (Site R' R') J' n)
    {A : Finset (Site R R)} {A' : Finset (Site R' R')} {l s : ℕ} {m : Match A A' l}
    (P : RulePatchMap d.block d.obsBlock d'.block d'.obsBlock m)
    (patch : J → Finset (Site R R)) (patch' : J' → Finset (Site R' R'))
    {B : ℝ} (hloc : ∀ j, (d.rules j).Local) (hloc' : ∀ j, (d'.rules j).Local)
    (hpm : d.hasPaths = true → (∀ j, (d.rules j).PathMaps B) ∧ ∀ j, (d'.rules j).PathMaps B)
    (hsub : ∀ j, patch j ⊆ (d.rules j).patch) (hsub' : ∀ j, patch' j ⊆ (d'.rules j).patch)
    (hls : l / 2 + s ≤ l)
    (Rel : J → J' → Prop)
    (r1 : ∀ j, patch j ⊆ neighbourhood A (l / 2) → ∃ j', Rel j j')
    (r2 : ∀ j', patch' j' ⊆ neighbourhood A' (l / 2) → ∃ j, Rel j j')
    (u1 : ∀ j j' k', Rel j j' → Rel j k' → j' = k') (u2 : ∀ j k j', Rel j j' → Rel k j' → j = k)
    (hpatch : ∀ j j', Rel j j' →
      (patch j ⊆ neighbourhood A (l / 2) ∨ patch' j' ⊆ neighbourhood A' (l / 2)) →
      patch j ⊆ neighbourhood A (l / 2) ∧ patch' j' ⊆ neighbourhood A' (l / 2) ∧
      ∀ x : neighbourhood A l, x.val ∈ patch j ↔ (m.equiv x).val ∈ patch' j')
    (hM : ∀ j j', Rel j j' → patch j ⊆ neighbourhood A (l / 2) →
      ∀ (m₁ : Match (patch j) (patch' j') s) (P₁ : RulePatchMap d.block d.obsBlock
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
  have agree : ∀ j j', Rel j j' → patch j ⊆ neighbourhood A (l / 2) →
      P.rulesAgree (d.rules j) (d'.rules j') d.hasPaths := fun j j' hj hp =>
    agree_of_near d d' P hloc hloc' hpm hls j j' hp (hpatch j j' hj (Or.inl hp)).2.1
      (hpatch j j' hj (Or.inl hp)).2.2 (hM j j' hj hp)
  have half : ∀ x : neighbourhood A l, x.val ∈ neighbourhood A (l / 2) ↔
      (m.equiv x).val ∈ neighbourhood A' (l / 2) :=
    fun x => match_nbhd_iff m (Nat.div_le_self l 2) x
  -- the patches of related rules lie in the inner halves together
  have together : ∀ j j', Rel j j' → patch j ⊆ neighbourhood A (l / 2) →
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
      patch j ⊆ neighbourhood A (l / 2) := fun j h => (hsub j).trans h
  have in2 : ∀ j, (d'.rules j).patch ⊆ neighbourhood A' (l / 2) →
      patch' j ⊆ neighbourhood A' (l / 2) := fun j h => (hsub' j).trans h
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

end

end SigmaModel.HistoryTerminalMatch

end
