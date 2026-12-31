module

public import SigmaModel.Statements.Hist.Matches

/-!
# Agreement of rules near a label extends to the whole match

Companion of `HistoryPatchMatch` for the matched rules of the histories (Paper 2, P2:L1769,
L2139–2150). If two rules agree along a match about a smaller set, both are local and, when paths
are compared, their paths are the identity outside the moving sets, then they agree along the
whole match.
-/

public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel.HistoryPatchMatch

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

end SigmaModel.HistoryPatchMatch
