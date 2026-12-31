module

public import SigmaModel.Proofs.Replace.Filling.CellGeometry
public import SigmaModel.Proofs.Replace.Filling.Arc

/-! Compatible samples on all mesh segments and compatible cell fillings
(P2:L1387–1393). -/

public section

open SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel.ReplaceFilling

private theorem seg_bond_sites (s : MeshSegment) {e : Bond 0} (he : e ∈ s.bonds) :
    e.1 ∈ s.sites ∧ e.tip ∈ s.sites := by
  simp only [MeshSegment.bonds, Finset.mem_image, Finset.mem_range] at he
  obtain ⟨t,ht,rfl⟩ := he
  simp only [MeshSegment.sites, Finset.mem_image, Finset.mem_range]
  refine ⟨⟨t,by omega,rfl⟩,⟨t+1,by omega,?_⟩⟩
  simp [Bond.tip, add_smul, add_assoc]

private theorem path_chord {q : Config (Site 0 0) 3} {A : Finset (Bond 0)}
    {x y : Site 0 0} (h : ArcJoins A x y) :
    ‖(q x : Amb 3) - q y‖ ≤ ∑ e ∈ A, chord q e := by
  classical
  obtain ⟨k,f,hf,h₀,hk,hedges⟩ := h
  choose es hes hends using hedges
  have hinj : Function.Injective es := by
    intro i j hij
    rcases hends i with h | h <;> rcases hends j with h' | h'
    · have he : f i.castSucc = f j.castSucc := by rw [← h.1, ← h'.1, hij]
      exact Fin.castSucc_injective _ (hf he)
    · have he₁ : f i.castSucc = f j.succ := by rw [← h.1, ← h'.2, hij]
      have he₂ : f i.succ = f j.castSucc := by rw [← h.2, ← h'.1, hij]
      have h₁ := congrArg Fin.val (hf he₁)
      have h₂ := congrArg Fin.val (hf he₂)
      simp at h₁ h₂
      omega
    · have he₁ : f i.castSucc = f j.succ := by rw [← h.1, ← h'.2, hij]
      have he₂ : f i.succ = f j.castSucc := by rw [← h.2, ← h'.1, hij]
      have h₁ := congrArg Fin.val (hf he₁)
      have h₂ := congrArg Fin.val (hf he₂)
      simp at h₁ h₂
      omega
    · have he : f i.castSucc = f j.castSucc := by rw [← h.1, ← h'.1, hij]
      exact Fin.castSucc_injective _ (hf he)
  have hsum : ‖(q (f 0) : Amb 3) - q (f (Fin.last k))‖ ≤
      ∑ i : Fin k, ‖(q (f i.castSucc) : Amb 3) - q (f i.succ)‖ := by
    have general (k : ℕ) (g : Fin (k+1) → Amb 3) :
        ‖g 0 - g (Fin.last k)‖ ≤ ∑ i : Fin k, ‖g i.castSucc - g i.succ‖ := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        have h := ih (fun i => g i.castSucc)
        have ht := dist_triangle (g 0) (g (Fin.last k).castSucc) (g (Fin.last (k+1)))
        simp only [dist_eq_norm] at ht
        simp only [Fin.castSucc_zero] at h
        convert (ht.trans (add_le_add h (le_refl _))) using 1
        congr 2
    exact general k (fun i => q (f i))
  rw [← h₀, ← hk]
  refine hsum.trans ?_
  calc
    _ = ∑ i : Fin k, chord q (es i) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases hends i with h | h
      · rw [chord,h.1,h.2]
      · rw [chord,h.1,h.2,norm_sub_rev]
    _ = ∑ e ∈ Finset.univ.image es, chord q e := by
      rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
      intro e he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      exact hes i) (fun e _ _ => norm_nonneg _)

private theorem choose_segment_samples {N : ℕ} (G : Mesh N) {C : ℝ}
    (hG : G.Valid C) (q : Config (Site 0 0) 3) :
    ∃ w : MeshSegment → Config (Site 0 0) 3,
      (∀ c ∈ G.cells, ∀ s ∈ G.segments c,
        w s s.start = q (G.projection s.start) ∧ w s s.tip = q (G.projection s.tip)) ∧
      ∀ c ∈ G.cells, ∀ s ∈ G.segments c, ∀ e ∈ s.bonds,
        chord (w s) e ≤
          min Real.pi (Real.pi/2 * ‖(q (G.projection s.start) : Amb 3) -
            q (G.projection s.tip)‖) / s.len := by
  classical
  let used (s : MeshSegment) : Prop := ∃ c ∈ G.cells, s ∈ G.segments c
  have exists_sample (s : MeshSegment) : used s → ∃ w : Config (Site 0 0) 3,
      w s.start = q (G.projection s.start) ∧ w s.tip = q (G.projection s.tip) ∧
      ∀ e ∈ s.bonds, chord w e ≤
        min Real.pi (Real.pi/2 * ‖(q (G.projection s.start) : Amb 3) -
          q (G.projection s.tip)‖) / s.len := by
    rintro ⟨c,hc,hs⟩
    exact CompactReplaceArc.proof s (hG.1.2.2.2.1 c hc s hs).1 _ _
  let w (s : MeshSegment) : Config (Site 0 0) 3 :=
    if h : used s then Classical.choose (exists_sample s h) else q
  have hw (c) (hc : c ∈ G.cells) (s) (hs : s ∈ G.segments c) :=
    Classical.choose_spec (exists_sample s (show used s from ⟨c,hc,hs⟩))
  refine ⟨w, ?_, ?_⟩
  · intro c hc s hs
    simpa only [w,dite_eq_left (show used s from ⟨c,hc,hs⟩)] using
      And.intro (hw c hc s hs).1 (hw c hc s hs).2.1
  · intro c hc s hs e he
    simpa only [w,dite_eq_left (show used s from ⟨c,hc,hs⟩)] using (hw c hc s hs).2.2 e he

private theorem segment_cost {a b T h l : ℝ} (ha : a ≤ min Real.pi (Real.pi/2*b)/l)
    (hb : b ≤ T) (hT : 0 ≤ T) (hh : 0 < h) (hl : 0 < l) (hhl : h ≤ 2*l) :
    a ≤ 2*Real.pi/h ∧ a ≤ Real.pi*T/h := by
  constructor
  · refine ha.trans ((div_le_div_of_nonneg_right (min_le_left _ _) hl.le).trans ?_)
    apply (div_le_div_iff₀ hl hh).mpr
    nlinarith [Real.pi_pos]
  · refine ha.trans ((div_le_div_of_nonneg_right (min_le_right _ _) hl.le).trans ?_)
    apply (div_le_div_iff₀ hl hh).mpr
    calc
      _ ≤ (Real.pi/2*T)*h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb (by positivity)) hh.le
      _ ≤ (Real.pi/2*T)*(2*l) := mul_le_mul_of_nonneg_left hhl (by positivity)
      _ = _ := by ring

/-- A single global configuration agrees with every segment sample. -/
theorem mesh_segment_gluing {N : ℕ} (G : Mesh N) {C : ℝ}
    (hG : G.Valid C) (q : Config (Site 0 0) 3) :
    ∃ u : Config (Site 0 0) 3,
      (∀ x ∉ (MeshCell.mk 0 N).sites \ (MeshCell.mk 0 N).boundary, u x = q x) ∧
      ∀ c ∈ G.cells, ∀ e ∈ insideBonds c.boundary,
        chord u e ≤ 2*Real.pi/c.side ∧
        chord u e ≤ Real.pi*(∑ b ∈ G.arcs c, chord q b)/c.side := by
  classical
  obtain ⟨w,hw,hbound⟩ := choose_segment_samples G hG q
  let used (x : Site 0 0) : Prop :=
    ∃ s : MeshSegment, (∃ c ∈ G.cells, s ∈ G.segments c) ∧ x ∈ s.sites
  let u (x : Site 0 0) : Sph 3 :=
    if h : used x then w (Classical.choose h) x else q x
  have agree (c) (hc : c ∈ G.cells) (s) (hs : s ∈ G.segments c)
      (c') (hc' : c' ∈ G.cells) (t) (ht : t ∈ G.segments c')
      (x) (hx : x ∈ s.sites) (hx' : x ∈ t.sites) : w s x = w t x := by
    by_cases hst : s = t
    · subst t; rfl
    · obtain ⟨h₁,h₂⟩ := hG.1.2.2.2.2.2.2.1 c hc c' hc' s hs t ht hst x
        (Finset.mem_inter.mpr ⟨hx,hx'⟩)
      have hleft : w s x = q (G.projection x) := by
        rcases h₁ with rfl | rfl
        · exact (hw c hc s hs).1
        · exact (hw c hc s hs).2
      have hright : w t x = q (G.projection x) := by
        rcases h₂ with rfl | rfl
        · exact (hw c' hc' t ht).1
        · exact (hw c' hc' t ht).2
      exact hleft.trans hright.symm
  have hu (c) (hc : c ∈ G.cells) (s) (hs : s ∈ G.segments c)
      (x) (hx : x ∈ s.sites) : u x = w s x := by
    have h : used x := ⟨s,⟨c,hc,hs⟩,hx⟩
    obtain ⟨⟨c',hc',ht⟩,hx'⟩ := Classical.choose_spec h
    dsimp only [u]
    rw [dite_eq_left h]
    exact agree c' hc' _ ht c hc s hs x hx' hx
  refine ⟨u, ?_, ?_⟩
  · intro x hx
    by_cases h : used x
    · obtain ⟨s,⟨c,hc,hs⟩,hxs⟩ := h
      have houter : x ∈ (MeshCell.mk 0 N).sites :=
        (hG.1.1 c hc).1 ((mem_cell_boundary c x).mp
          ((hG.1.2.2.2.1 c hc s hs).2.2.2 hxs)).1
      have hb : x ∈ (MeshCell.mk 0 N).boundary := by
        by_contra h; exact hx (Finset.mem_sdiff.mpr ⟨houter,h⟩)
      have hEnds := hG.1.2.2.2.2.2.2.2.1 c hc s hs x (Finset.mem_inter.mpr ⟨hxs,hb⟩)
      rw [hu c hc s hs x hxs]
      have he : w s x = q (G.projection x) := by
        rcases hEnds with rfl | rfl
        · exact (hw c hc s hs).1
        · exact (hw c hc s hs).2
      rw [he, hG.2.2.2.1 x hb]
    · simp [u,h]
  · intro c hc e he
    obtain ⟨s,hs,hse⟩ := hG.1.2.2.2.2.1 c hc e he
    obtain ⟨hstart,htip⟩ := seg_bond_sites s hse
    have hchord : chord u e = chord (w s) e := by
      simp only [chord, hu c hc s hs _ hstart, hu c hc s hs _ htip]
    obtain ⟨hlen,hside,_,_⟩ := hG.1.2.2.2.1 c hc s hs
    have hside' : (c.side : ℝ) ≤ 2*(s.len : ℝ) := by exact_mod_cast hside
    have hlen' : (0 : ℝ) < s.len := by exact_mod_cast hlen
    have hpos : (0 : ℝ) < c.side := by
      obtain ⟨k,hk⟩ := (hG.1.1 c hc).2.1
      rw [hk]
      positivity
    have hpath := path_chord (q := q) (hG.2.2.1 c hc s hs).2.2
    rw [hchord]
    have hT : 0 ≤ ∑ b ∈ G.arcs c, chord q b := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    exact segment_cost (hbound c hc s hs e hse) hpath hT hpos hlen' hside'

/-- Cell fillings that agree with the common segment data outside their
interiors can be glued without altering any of their bonds. -/
theorem mesh_cell_gluing {N : ℕ} (G : Mesh N) {C : ℝ} (hG : G.ValidGeometry C)
    (u : Config (Site 0 0) 3) (w : MeshCell → Config (Site 0 0) 3)
    (hw : ∀ c ∈ G.cells, ∀ x ∉ c.sites \ c.boundary, w c x = u x) :
    ∃ v : Config (Site 0 0) 3,
      (∀ x ∉ (MeshCell.mk 0 N).sites \ (MeshCell.mk 0 N).boundary, v x = u x) ∧
      ∀ c ∈ G.cells, ∀ x ∈ c.sites, v x = w c x := by
  classical
  let changed (x : Site 0 0) := ∃ c ∈ G.cells, x ∈ c.sites \ c.boundary
  let v (x : Site 0 0) := if h : changed x then w (Classical.choose h) x else u x
  have unique (x) (c) (hc : c ∈ G.cells) (hx : x ∈ c.sites \ c.boundary)
      (c') (hc' : c' ∈ G.cells) (hx' : x ∈ c'.sites) : c = c' := by
    by_contra hne
    have h := hG.2.2.1 c hc c' hc' hne
      (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx).1,hx'⟩)
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp h).1
  refine ⟨v, ?_, ?_⟩
  · intro x hx
    by_cases h : changed x
    · obtain ⟨hc,hxc⟩ := Classical.choose_spec h
      let c := Classical.choose h
      have hs := (Finset.mem_sdiff.mp hxc).1
      have ho : x ∈ (MeshCell.mk 0 N).sites := (hG.1 c hc).1 hs
      have hb : x ∈ (MeshCell.mk 0 N).boundary := by
        by_contra hf; exact hx (Finset.mem_sdiff.mpr ⟨ho,hf⟩)
      obtain ⟨hxs,hxb⟩ := (mem_cell_boundary _ x).mp hb
      have hcell : x ∈ c.boundary := by
        obtain ⟨h₁,h₂,h₃,h₄⟩ := (mem_cell_sites c x).mp hs
        have hl := (hG.1 c hc).1 ((cellPoint_mem c 0 0).mpr (by simp))
        have hu := (hG.1 c hc).1 ((cellPoint_mem c c.side c.side).mpr (by simp))
        have hl' := (mem_cell_sites (MeshCell.mk 0 N) _).mp hl
        have hu' := (mem_cell_sites (MeshCell.mk 0 N) _).mp hu
        have hxl := cellPoint_x c 0 0
        have hyl := cellPoint_y c 0 0
        have hxu := cellPoint_x c c.side c.side
        have hyu := cellPoint_y c c.side c.side
        apply (mem_cell_boundary c x).mpr
        refine ⟨hs,?_⟩
        rcases hxb with hxb | hxb | hxb | hxb <;> omega
      exact ((Finset.mem_sdiff.mp hxc).2 hcell).elim
    · simp [v,h]
  · intro c hc x hx
    by_cases h : changed x
    · obtain ⟨hc',hxc'⟩ := Classical.choose_spec h
      have he := unique x _ hc' hxc' c hc hx
      dsimp only [v]
      rw [dite_eq_left h,he]
    · have hnot : x ∉ c.sites \ c.boundary := fun hx' => h ⟨c,hc,hx'⟩
      dsimp only [v]
      rw [dite_eq_right h,hw c hc x hnot]

end SigmaModel.ReplaceFilling
