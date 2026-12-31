module

public import YMFlow.M1.Proofs.Taylor.QSmooth

/-!
# Counting the coarse links which see a fine link (for Statement 6.5)

`ldist`-free: the set of coarse links `f` such that `e = proj (g + b ℓ(f))` for a link `g` of a finite set
`X` has at most `4 |X|` elements (the coarse point is determined by `g` and `e`, the direction is free).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Taylor

theorem coarse_pt_unique {b : ℕ} (hb : 0 < b) {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (g : Pt ℤ)
    {y y' : Pt (Torus Lc)} (hy : proj Lf (g + coarseZ b (liftPt y)) = proj Lf (g + coarseZ b (liftPt y'))) :
    y = y' := by
  funext k
  have hk := congrFun hy k
  simp only [proj, Pi.add_apply, coarseZ, liftPt] at hk
  push_cast at hk
  have h1 : (((b : ℤ) * ((y k).val : ℤ) : ℤ) : ZMod (Lf : ℕ)) = (((b : ℤ) * ((y' k).val : ℤ) : ℤ) : ZMod (Lf : ℕ)) := by
    have := hk
    push_cast
    exact add_left_cancel this
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, h] at h1
  have h2 : ((b : ℤ) * (Lc : ℕ)) ∣ (b : ℤ) * (((y' k).val : ℤ) - ((y k).val : ℤ)) := by
    have : (((b * (Lc : ℕ) : ℕ)) : ℤ) = (b : ℤ) * (Lc : ℕ) := by push_cast; ring
    rw [this] at h1
    convert h1 using 1; ring
  have h3 : ((Lc : ℕ) : ℤ) ∣ (((y' k).val : ℤ) - ((y k).val : ℤ)) :=
    (Int.mul_dvd_mul_iff_left (by exact_mod_cast hb.ne')).1 h2
  have hlt : (y k).val < (Lc : ℕ) := ZMod.val_lt _
  have hlt' : (y' k).val < (Lc : ℕ) := ZMod.val_lt _
  have h4 : (((y' k).val : ℤ) - ((y k).val : ℤ)) = 0 := by
    obtain ⟨c, hc⟩ := h3
    have : c = 0 := by
      by_contra hne
      have hpos : (0 : ℤ) < (Lc : ℕ) := by exact_mod_cast Lc.pos
      rcases lt_or_gt_of_ne hne with hc0 | hc0
      · nlinarith [(by exact_mod_cast hlt : ((y k).val : ℤ) < (Lc : ℕ)),
          (by exact_mod_cast hlt' : ((y' k).val : ℤ) < (Lc : ℕ))]
      · nlinarith [(by exact_mod_cast hlt : ((y k).val : ℤ) < (Lc : ℕ)),
          (by exact_mod_cast hlt' : ((y' k).val : ℤ) < (Lc : ℕ))]
    rw [hc, this, mul_zero]
  have h5 : (y' k).val = (y k).val := by exact_mod_cast (sub_eq_zero.1 h4)
  exact ZMod.val_injective _ h5.symm

theorem card_seen {b : ℕ} (hb : 0 < b) {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (X : Finset (Link ℤ))
    (e : Link (Torus Lf)) :
    (Finset.univ.filter (fun f : Link (Torus Lc) =>
      ∃ g ∈ X, projLink Lf (g.1 + coarseZ b (liftPt f.1), g.2) = e)).card ≤ 4 * X.card := by
  classical
  have hsub : (Finset.univ.filter (fun f : Link (Torus Lc) =>
      ∃ g ∈ X, projLink Lf (g.1 + coarseZ b (liftPt f.1), g.2) = e)) ⊆
      X.biUnion (fun g => Finset.univ.filter (fun f : Link (Torus Lc) =>
        projLink Lf (g.1 + coarseZ b (liftPt f.1), g.2) = e)) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨g, hg, hgf⟩ := hf
    exact Finset.mem_biUnion.2 ⟨g, hg, by simpa using hgf⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have : ∀ g ∈ X, (Finset.univ.filter (fun f : Link (Torus Lc) =>
      projLink Lf (g.1 + coarseZ b (liftPt f.1), g.2) = e)).card ≤ 4 := by
    intro g _
    have h1 := Finset.card_le_card_of_injOn (f := fun f : Link (Torus Lc) => f.2)
      (s := Finset.univ.filter (fun f : Link (Torus Lc) =>
        projLink Lf (g.1 + coarseZ b (liftPt f.1), g.2) = e)) (t := (Finset.univ : Finset Dir))
      (fun f _ => Finset.mem_univ _) (by
        intro f hf f' hf' hff
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hf hf'
        have hpt : f.1 = f'.1 := by
          refine coarse_pt_unique hb h g.1 ?_
          have a1 := congrArg Prod.fst hf
          have a2 := congrArg Prod.fst hf'
          simp only [projLink] at a1 a2
          rw [a1, a2]
        exact Prod.ext hpt hff)
    simpa using h1
  calc ∑ g ∈ X, (Finset.univ.filter (fun f : Link (Torus Lc) =>
        projLink Lf (g.1 + coarseZ b (liftPt f.1), g.2) = e)).card ≤ ∑ g ∈ X, 4 :=
        Finset.sum_le_sum this
    _ = 4 * X.card := by simp [mul_comm]

end YMFlow.M1.Taylor
