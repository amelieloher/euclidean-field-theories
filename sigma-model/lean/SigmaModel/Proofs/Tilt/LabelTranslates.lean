module

public import SigmaModel.Statements.Tilt.Translates

/-! # x.tilt.translates, P2:L5565–5573: proof of `TiltLabelTranslates` -/

public section

open SigmaModel.Compact SigmaModel.Tilt

namespace SigmaModel

private theorem side_eq (s : Schedule) (hs : s.Valid) (i : Fin s.J) :
    (s.grid hs true i).fine = s.L * (s.grid hs true i).coarse ∧
    (s.grid hs true i).coarse = s.sideAt true s.J * s.L^(s.J-(i.val+1)) := by
  have hi := i.isLt
  have h : s.J - i.val = (s.J-(i.val+1)) + 1 := by omega
  constructor
  · change referenceSide s.L (referenceTerminal s.mesh s.R s.J s.L) s.J i.val =
      s.L * referenceSide s.L (referenceTerminal s.mesh s.R s.J s.L) s.J (i.val+1)
    unfold referenceSide
    rw [h, pow_succ]; ring
  · change referenceSide s.L (referenceTerminal s.mesh s.R s.J s.L) s.J (i.val+1) =
      referenceSide s.L (referenceTerminal s.mesh s.R s.J s.L) s.J s.J * _
    unfold referenceSide
    simp

private theorem cast_val_injective (g : Grid) (hL : 0 < g.L) (hg : g.fine = g.L*g.coarse)
    (a b : ZMod g.coarse)
    (h : ((g.L*a.val : ℕ) : ZMod g.fine) = ((g.L*b.val : ℕ) : ZMod g.fine)) : a = b := by
  have ha : g.L*a.val < g.fine := by rw [hg]; exact Nat.mul_lt_mul_of_pos_left a.val_lt hL
  have hb : g.L*b.val < g.fine := by rw [hg]; exact Nat.mul_lt_mul_of_pos_left b.val_lt hL
  have := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hL this)

private theorem fineShift_right (g : Grid) (hL : 0 < g.L) (hg : g.fine = g.L*g.coarse)
    {a b : g.Y} {x : g.X} (h : fineShift g a x = fineShift g b x) : a = b := by
  simp only [fineShift, Prod.mk.injEq, add_right_inj] at h
  exact Prod.ext (cast_val_injective g hL hg _ _ h.1) (cast_val_injective g hL hg _ _ h.2)

private theorem labelShift_neg (g : Grid) (hg : g.fine = g.L*g.coarse) (a : g.Y)
    (j : g.TestLabel) : labelShift g (-a) (labelShift g a j) = j := by
  have key : ∀ c : ZMod g.coarse,
      ((g.L*(-c).val : ℕ) : ZMod g.fine) + ((g.L*c.val : ℕ) : ZMod g.fine) = 0 := by
    intro c
    rw [← Nat.cast_add, ← mul_add, ZMod.natCast_eq_zero_iff]
    have h : g.coarse ∣ (-c).val + c.val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, neg_add_cancel]
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by rw [hk, hg, mul_assoc]⟩
  have hf : ∀ x : g.X, fineShift g (-a) (fineShift g a x) = x := by
    intro x
    refine Prod.ext ?_ ?_
    · change x.1 + ((g.L*a.1.val : ℕ) : ZMod g.fine) +
        ((g.L*(-a.1).val : ℕ) : ZMod g.fine) = x.1
      rw [add_assoc, add_comm ((g.L*a.1.val : ℕ) : ZMod g.fine), key, add_zero]
    · change x.2 + ((g.L*a.2.val : ℕ) : ZMod g.fine) +
        ((g.L*(-a.2).val : ℕ) : ZMod g.fine) = x.2
      rw [add_assoc, add_comm ((g.L*a.2.val : ℕ) : ZMod g.fine), key, add_zero]
  have hc : ∀ y : g.Y, y + a + -a = y := fun y => add_neg_cancel_right y a
  rcases j with (e|Y)|((e|(e|x))|(Y|x))
  · exact congrArg (fun z => (Sum.inl (Sum.inl (z, e.2)) : g.TestLabel)) (hf e.1)
  · exact congrArg (fun z => (Sum.inl (Sum.inr z) : g.TestLabel)) (hc Y)
  · exact congrArg (fun z => (Sum.inr (Sum.inl (Sum.inl (z, e.2))) : g.TestLabel)) (hc e.1)
  · exact congrArg (fun z => (Sum.inr (Sum.inl (Sum.inr (Sum.inl (z, e.2)))) : g.TestLabel))
      (hc e.1)
  · exact congrArg (fun z => (Sum.inr (Sum.inl (Sum.inr (Sum.inr z))) : g.TestLabel)) (hf x)
  · exact congrArg (fun z => (Sum.inr (Sum.inr (Sum.inl z)) : g.TestLabel)) (hc Y)
  · exact congrArg (fun z => (Sum.inr (Sum.inr (Sum.inr z)) : g.TestLabel)) (hf x)

private theorem labelShift_free (g : Grid) (hL : 0 < g.L) (hg : g.fine = g.L*g.coarse)
    {a b : g.Y} (j : g.TestLabel) (h : labelShift g a j = labelShift g b j) : a = b := by
  rcases j with (e|Y)|((e|(e|x))|(Y|x))
  · change (Sum.inl (Sum.inl (fineShift g a e.1, e.2)) : g.InputChord ⊕
        (Bond g.coarse ⊕ Bond g.coarse ⊕ g.X) ⊕ (g.Y ⊕ g.X)) =
      Sum.inl (Sum.inl (fineShift g b e.1, e.2)) at h
    injection h with h; injection h with h; injection h with h _
    exact fineShift_right g hL hg h
  · change (Sum.inl (Sum.inr (Y+a)) : g.InputChord ⊕
        (Bond g.coarse ⊕ Bond g.coarse ⊕ g.X) ⊕ (g.Y ⊕ g.X)) = Sum.inl (Sum.inr (Y+b)) at h
    injection h with h; injection h with h
    exact add_left_cancel h
  · change (Sum.inr (Sum.inl (Sum.inl (e.1+a, e.2))) : g.InputChord ⊕
        (Bond g.coarse ⊕ Bond g.coarse ⊕ g.X) ⊕ (g.Y ⊕ g.X)) =
      Sum.inr (Sum.inl (Sum.inl (e.1+b, e.2))) at h
    injection h with h; injection h with h; injection h with h; injection h with h _
    exact add_left_cancel h
  · change (Sum.inr (Sum.inl (Sum.inr (Sum.inl (e.1+a, e.2)))) : g.InputChord ⊕
        (Bond g.coarse ⊕ Bond g.coarse ⊕ g.X) ⊕ (g.Y ⊕ g.X)) =
      Sum.inr (Sum.inl (Sum.inr (Sum.inl (e.1+b, e.2)))) at h
    injection h with h; injection h with h; injection h with h; injection h with h
    injection h with h _
    exact add_left_cancel h
  · change (Sum.inr (Sum.inl (Sum.inr (Sum.inr (fineShift g a x)))) : g.InputChord ⊕
        (Bond g.coarse ⊕ Bond g.coarse ⊕ g.X) ⊕ (g.Y ⊕ g.X)) =
      Sum.inr (Sum.inl (Sum.inr (Sum.inr (fineShift g b x)))) at h
    injection h with h; injection h with h; injection h with h; injection h with h
    exact fineShift_right g hL hg h
  · change (Sum.inr (Sum.inr (Sum.inl (Y+a))) : g.InputChord ⊕
        (Bond g.coarse ⊕ Bond g.coarse ⊕ g.X) ⊕ (g.Y ⊕ g.X)) =
      Sum.inr (Sum.inr (Sum.inl (Y+b))) at h
    injection h with h; injection h with h; injection h with h
    exact add_left_cancel h
  · change (Sum.inr (Sum.inr (Sum.inr (fineShift g a x))) : g.InputChord ⊕
        (Bond g.coarse ⊕ Bond g.coarse ⊕ g.X) ⊕ (g.Y ⊕ g.X)) =
      Sum.inr (Sum.inr (Sum.inr (fineShift g b x))) at h
    injection h with h; injection h with h; injection h with h
    exact fineShift_right g hL hg h

private theorem anchor_injective {s : Schedule} (hs : s.Valid) (i : Fin s.J)
    (x y : s.LevelSite true (Fin.last s.J))
    (h : anchorShift hs i x = anchorShift hs i y) : x = y := by
  have hL : 0 < s.L^(s.J-(i.val+1)) := pow_pos (by have := hs.2.1; omega) _
  have hc := (side_eq s hs i).2
  have : NeZero (s.sideAt true (Fin.last s.J : Fin (s.J+1))) := s.levelNeZero hs true _
  have key : ∀ u v : ZMod (s.sideAt true (Fin.last s.J : Fin (s.J+1))),
      ((s.L^(s.J-(i.val+1)) * u.val : ℕ) : ZMod (s.grid hs true i).coarse) =
        ((s.L^(s.J-(i.val+1)) * v.val : ℕ) : ZMod (s.grid hs true i).coarse) → u = v := by
    intro u v huv
    have hlt : ∀ w : ZMod (s.sideAt true (Fin.last s.J : Fin (s.J+1))),
        s.L^(s.J-(i.val+1)) * w.val < (s.grid hs true i).coarse := by
      intro w
      rw [hc, mul_comm (s.sideAt true s.J)]
      exact Nat.mul_lt_mul_of_pos_left w.val_lt hL
    have := congrArg ZMod.val huv
    rw [ZMod.val_natCast_of_lt (hlt u), ZMod.val_natCast_of_lt (hlt v)] at this
    exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hL this)
  unfold anchorShift at h
  rw [Prod.mk.injEq] at h
  exact Prod.ext (key _ _ h.1) (key _ _ h.2)

/-- x.tilt.translates, P2:L5565–5573. -/
theorem tiltLabelTranslates : TiltLabelTranslates.Stmt := by
  intro s hs
  have hL : ∀ i : Fin s.J, 0 < (s.grid hs true i).L := fun i => by
    change 0 < s.L
    have := hs.2.1; omega
  have hfree : ∀ (i : Fin s.J) (x y : s.LevelSite true (Fin.last s.J))
      (j : (s.grid hs true i).TestLabel),
      labelShift (s.grid hs true i) (anchorShift hs i x) j =
        labelShift (s.grid hs true i) (anchorShift hs i y) j → x = y := fun i x y j h =>
    anchor_injective hs i x y (labelShift_free _ (hL i) (side_eq s hs i).1 j h)
  refine ⟨fun i a => Function.LeftInverse.injective
    (g := labelShift (s.grid hs true i) (-a)) (labelShift_neg _ (side_eq s hs i).1 a), hfree, ?_⟩
  intro I A S x
  classical
  let sh := fun (i : Fin s.J) (z : A) => labelShift (s.grid hs true i) (anchorShift hs i z.val)
  let U : Fin s.J → Finset A := fun i => (S i ×ˢ S i).biUnion fun p =>
    Finset.univ.filter fun y : A => sh i y p.2 = sh i x p.1
  have hsub : (Finset.univ.filter fun y : A =>
      x ≠ y ∧ ∃ i ∈ I, ((S i).image (sh i x) ∩ (S i).image (sh i y)).Nonempty) ⊆
      I.biUnion U := by
    intro y hy
    obtain ⟨_, i, hi, z, hz⟩ := (Finset.mem_filter.mp hy).2
    obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨q, hq, hpq⟩ := Finset.mem_image.mp hz2
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr
      ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, by simpa using hpq⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine Finset.sum_le_sum fun i _ => Finset.card_biUnion_le.trans ?_
  calc _ ≤ ∑ _p ∈ S i ×ˢ S i, 1 := Finset.sum_le_sum fun p _ => by
        refine Finset.card_le_one.mpr fun y hy y' hy' => Subtype.ext ?_
        have h := (Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hy').2.symm
        exact hfree i _ _ _ h
    _ = _ := by simp [sq]

end SigmaModel
