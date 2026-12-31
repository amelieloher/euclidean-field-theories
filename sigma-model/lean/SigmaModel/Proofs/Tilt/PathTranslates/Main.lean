module

public import SigmaModel.Statements.Tilt.PathParts
public import SigmaModel.Proofs.Compact.LocalCentres.RegularGrid
public import SigmaModel.Proofs.Tilt.PathTranslates.Levels

/-!
# `TiltPathTranslates` (P2:L5565–5573, L5703–5711)

The translation by `L^(J-k)(x-x₀)` at level `k`, with the label permutations of the step
symmetries of the chain, maps the paths of the anchor `x₀` onto those of the anchor `x`. Two
translates of one path share a label of an exceptional set only for `∑ N_l²` anchors, because a
non-empty small patch on the large torus has no period.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt

namespace SigmaModel.TiltPathTranslates

/-- A step symmetry of the reference rules over the translation `d` of the terminal grid. -/
theorem exists_label {s : Schedule} {hs : s.Valid} {D : Chain s hs} (hsym : D.Symmetries)
    (hobs : ∀ l, (D.steps true l).data.block = (s.grid hs true l).index ∧
      (D.steps true l).data.obsBlock = id)
    (l : Fin s.J) (d : s.LevelSite true (Fin.last s.J)) :
    ∃ e : Equiv.Perm (s.grid hs true l).TestLabel,
      (∀ j, ((D.steps true l).data.rules (e j)).patch =
        ((D.steps true l).data.rules j).patch.map (Equiv.addRight
          (atCoarse (hs := hs) (fun k => levelShift s k d) l)).toEmbedding) ∧
      ∀ z : (s.grid hs true l).X,
        (s.grid hs true l).index (z + atFine (fun k => levelShift s k d) l) =
          (s.grid hs true l).index z + atCoarse (fun k => levelShift s k d) l := by
  let := (D.steps true l).order
  obtain ⟨S, hS, ho, hf⟩ := hsym.2.2.2.2 l (atCoarse (fun k => levelShift s k d) l)
  have hblock : ∀ y : (s.grid hs true l).Y,
      S.block y = y + atCoarse (fun k => levelShift s k d) l := by
    intro y
    have h := hS.2.1 y
    rw [(hobs l).2] at h
    exact h.symm.trans (ho y)
  refine ⟨S.label, fun j => ?_, fun z => ?_⟩
  · rw [(hS.2.2.1 j).1]
    congr 1
    ext1 y
    exact hblock y
  · have h := hS.1 z
    rw [(hobs l).1, hf, fine_levelShift hs l d, hblock] at h
    exact h

end SigmaModel.TiltPathTranslates

namespace SigmaModel

open SigmaModel.TiltPathTranslates

open Classical in
/-- Translates of paths, P2:L5565–5573, L5703–5711. -/
theorem TiltPathTranslates.proof : TiltPathTranslates.Stmt := by
  intro r _ s hs D hCI lo hi hlohi m hside x₀
  have hstep := fun l => (hCI.2.2.2.2.2.2.1 true).2.2.1 l
  have hsym : D.Symmetries := hCI.2.2.2.2.2.2.2.2.2.2.1
  have hleg : ∀ l, (s.grid hs true l).Legal := fun l => (hCI.2.2.2.2.2.2.2.2.1 true l).1
  have hobs : ∀ l, (D.steps true l).data.block = (s.grid hs true l).index ∧
      (D.steps true l).data.obsBlock = id := fun l =>
    ⟨(hstep l).2.2.1.1, (hstep l).2.2.1.2.1⟩
  choose e hpatch hindex using exists_label hsym hobs
  let S : s.LevelSite true (Fin.last s.J) → PathShift D lo hi := fun x =>
    { site := fun k => if lo ≤ k ∧ k ≤ hi then levelShift s k (x - x₀) else 0
      label := fun l => e l (x - x₀)
      outside := fun k hk => ite_eq_right hk
      patch := fun l hl j => by
        obtain ⟨h1, h2⟩ := mem_stepsIn.mp hl
        have hc : atCoarse (hs := hs)
              (fun k => if lo ≤ k ∧ k ≤ hi then levelShift s k (x - x₀) else 0) l =
            atCoarse (fun k => levelShift s k (x - x₀)) l :=
          ite_eq_left ⟨h1.trans l.castSucc_lt_succ.le, h2⟩
        exact (hpatch l (x - x₀) j).trans
          (congrArg (fun w => Finset.map (Equiv.addRight w).toEmbedding _) hc.symm)
      index := fun l hl z => by
        obtain ⟨h1, h2⟩ := mem_stepsIn.mp hl
        have hc : atCoarse (hs := hs)
              (fun k => if lo ≤ k ∧ k ≤ hi then levelShift s k (x - x₀) else 0) l =
            atCoarse (fun k => levelShift s k (x - x₀)) l :=
          ite_eq_left ⟨h1.trans l.castSucc_lt_succ.le, h2⟩
        have hf : atFine (hs := hs)
              (fun k => if lo ≤ k ∧ k ≤ hi then levelShift s k (x - x₀) else 0) l =
            atFine (fun k => levelShift s k (x - x₀)) l :=
          ite_eq_left ⟨h1, l.castSucc_lt_succ.le.trans h2⟩
        rw [hc, hf]
        exact hindex l (x - x₀) z }
  have hsite : ∀ x k, lo ≤ k → k ≤ hi → (S x).site k = levelShift s k (x - x₀) :=
    fun x k h1 h2 => ite_eq_left ⟨h1, h2⟩
  refine ⟨fun x => (S x).apply, fun x a => ?_, fun γ hγ => ⟨?_, ?_, ?_, ?_⟩⟩
  · refine (S x).bijOn_pathsFrom ?_
    rw [hsite x hi hlohi le_rfl]
    exact placed_eq_add hs hi x₀ x a
  · exact fun x l => Finset.card_map _
  · intro x k h1 h2 a ha
    change γ.1 k + (S x).site k = _
    rw [hsite x k h1 h2, ha]
    exact placed_eq_add hs k x₀ x a
  · intro x l hl _
    obtain ⟨h1, h2⟩ := mem_stepsIn.mp hl
    have hc : atCoarse (hs := hs) (S x).site l =
        atCoarse (fun k => levelShift s k (x - x₀)) l :=
      hsite x _ (h1.trans l.castSucc_lt_succ.le) h2
    have hf : atFine (hs := hs) (S x).site l = atFine (fun k => levelShift s k (x - x₀)) l :=
      hsite x _ h1 (l.castSucc_lt_succ.le.trans h2)
    change (s.grid hs true l).Q r.φ (atCoarse (hs := hs) γ.1 l + atCoarse (S x).site l)
      (atFine (hs := hs) γ.1 l + atFine (S x).site l) = _
    rw [hc, hf]
    have hr : (s.grid hs true l).remainder = 0 := by
      have h := sideAt_eq_mul s l.val
      have h' := sideAt_eq_mul s (l.val+1)
      have hl' : s.J - l.val = s.J - (l.val+1) + 1 := by have := l.isLt; omega
      rw [hl', pow_succ', mul_assoc, ← h'] at h
      exact Nat.sub_eq_zero_of_le h.le
    have hQ := congrFun (congrFun (CompactLocalCentres.regular_Q_translate (s.grid hs true l)
      r.φ (hleg l) hr (atCoarse (fun k => levelShift s k (x - x₀)) l))
      (atCoarse (hs := hs) γ.1 l)) (atFine (hs := hs) γ.1 l)
    refine Eq.trans ?_ hQ
    exact congrArg (fun w => (s.grid hs true l).Q r.φ
        (atCoarse (hs := hs) γ.1 l + atCoarse (fun k => levelShift s k (x - x₀)) l)
        (atFine (hs := hs) γ.1 l + w))
      (fine_levelShift hs l (x - x₀)).symm
  · intro G x
    let U : Fin s.J → Finset (s.LevelSite true (Fin.last s.J)) := fun l =>
      (γ.2 l ×ˢ γ.2 l).biUnion fun p => G.filter fun x' => e l (x' - x₀) p.2 = e l (x - x₀) p.1
    have hsub : (G.filter fun x' => x ≠ x' ∧
        ∃ l, (((S x).apply γ).2 l ∩ ((S x').apply γ).2 l).Nonempty) ⊆
        (stepsIn s lo hi).biUnion U := by
      intro x' hx'
      obtain ⟨hG, _, l, z, hz⟩ := Finset.mem_filter.mp hx'
      obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hz1
      obtain ⟨q, hq, hpq⟩ := Finset.mem_map.mp hz2
      have hl : l ∈ stepsIn s lo hi := by
        by_contra hl
        rw [hγ.2.1 l hl] at hp
        exact Finset.notMem_empty _ hp
      exact Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_biUnion.mpr
        ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, Finset.mem_filter.mpr ⟨hG, hpq⟩⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum fun l hl => Finset.card_biUnion_le.trans ?_
    calc _ ≤ ∑ _p ∈ γ.2 l ×ˢ γ.2 l, 1 := Finset.sum_le_sum fun p _ => ?_
      _ = _ := by simp [sq]
    refine Finset.card_le_one.mpr fun x₁ h₁ x₂ h₂ => ?_
    have heq : e l (x₁ - x₀) p.2 = e l (x₂ - x₀) p.2 :=
      (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
    let := (D.steps true l).order
    have hR := (hstep l).1
    have hb : (D.steps true l).data.b = D.b l.val := (hstep l).2.2.2.2.1
    have hsmall : 6 * Nat.ceil (Hist.logarithmic r.Cmove r.Pmove (D.steps true l).data.b) <
        (s.grid hs true l).coarse := by
      have h1 := hside l hl
      have h2 : s.sideAt true s.J ≤ (s.grid hs true l).coarse := by
        change _ ≤ s.sideAt true (l.val+1)
        rw [sideAt_eq_mul s (l.val+1)]
        exact Nat.le_mul_of_pos_left _ (pow_pos (by have := hs.2.1; omega) _)
      rw [hb]
      omega
    have hne : ((D.steps true l).data.rules p.2).patch.Nonempty :=
      (hR.moving p.2).1.mono (hR.locality p.2).1
    have hshift := eq_zero_of_add_mem_of_subset_ball hsmall _
      (atCoarse (hs := hs) (fun k => levelShift s k (x₁ - x₀)) l -
        atCoarse (fun k => levelShift s k (x₂ - x₀)) l) _ hne (hR.patch p.2) (by
      intro q hq
      have h : q + atCoarse (fun k => levelShift s k (x₁ - x₀)) l ∈
          ((D.steps true l).data.rules (e l (x₁ - x₀) p.2)).patch := by
        rw [hpatch]
        exact Finset.mem_map_of_mem _ hq
      rw [heq, hpatch] at h
      obtain ⟨q', hq', hqq⟩ := Finset.mem_map.mp h
      have hqq' : q' + atCoarse (fun k => levelShift s k (x₂ - x₀)) l =
          q + atCoarse (fun k => levelShift s k (x₁ - x₀)) l := hqq
      rw [← add_sub_assoc, ← hqq', add_sub_cancel_right]
      exact hq')
    have := levelShift_injective hs l.succ (sub_eq_zero.mp hshift)
    exact sub_left_injective this

end SigmaModel
