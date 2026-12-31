module

public import SigmaModel.Proofs.Exp.Energy.Regional

/-! Summation and absorption of the mark gains in EnergyLowerAt (L1294–L1297). -/

public section

namespace SigmaModel.EnergyLowerAt

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
  (s : StepState n G G') (A : G' → Option Lattice)

open Classical in
private noncomputable def fineMarked : Finset (X.edges s.B) :=
  (fineAssigned X s).filter fun e => Sum.inl e.val ∈ s.m

open Classical in
private noncomputable def blockMarked : Finset s.B :=
  (blockAssigned X s).filter fun Y => Sum.inr (Sum.inl Y.val) ∈ s.m

open Classical in
private noncomputable def coarseMarked : Finset (X.T'.bondsIn s.B) :=
  (coarseAssigned X s).filter fun f => Sum.inr (Sum.inr f.val) ∈ s.m

private theorem mark_count (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hP : X.IsPlaced s) (hM : (X.g.side : ℝ) + 1 ≤ X.M) :
    s.m.card ≤ (fineMarked X s).card + (blockMarked X s).card + (coarseMarked X s).card := by
  classical
  let F : Finset (Mark G G') := (fineMarked X s).image fun e => Sum.inl e.val
  let Y : Finset (Mark G G') := (blockMarked X s).image fun Y => Sum.inr (Sum.inl Y.val)
  let E : Finset (Mark G G') := (coarseMarked X s).image fun f => Sum.inr (Sum.inr f.val)
  have hsub : s.m ⊆ F ∪ Y ∪ E := by
    intro k hk
    rcases k with e | y | f
    · obtain ⟨e', he', hval⟩ := selected_fine_mark X s hg hc hP hM hk
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨e', Finset.mem_filter.mpr ⟨he', ?_⟩, ?_⟩
      · rwa [hval]
      · rw [hval]
    · obtain ⟨y', hy', hval⟩ := selected_block_mark X s hg hc hP hk
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨y', Finset.mem_filter.mpr ⟨hy', ?_⟩, ?_⟩
      · rwa [hval]
      · rw [hval]
    · obtain ⟨f', hf', hval⟩ := selected_coarse_mark X s hg hc hP (by linarith) hk
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨f', Finset.mem_filter.mpr ⟨hf', ?_⟩, ?_⟩
      · rwa [hval]
      · rw [hval]
  calc
    _ ≤ (F ∪ Y ∪ E).card := Finset.card_le_card hsub
    _ ≤ (F.card + Y.card) + E.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
      Finset.card_image_le

open Classical in
private theorem longAssigned_eq (h : X.IsMarked s A) (hu : 0 ≤ X.u) :
    (fineAssigned X s).filter (fun e : X.edges s.B => X.u < ‖X.T.diff s.q e‖) = longMarked X s := by
  classical
  ext e
  simp only [fineAssigned, longMarked, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨hne, hl⟩
    have hne' := near_mono (X := X) (s := s) (show (5 / 2 : ℝ) ≤ 14 by norm_num) _ hne
    exact ⟨fine_marked_of_long X s A h hu e hne' hl, hl⟩
  · rintro ⟨hm, hl⟩
    refine ⟨⟨Sum.inl e.val, hm, ?_⟩, hl⟩
    change X.T.placeDist (X.T.bondPlace e) (X.T.bondPlace e) ≤ _
    rw [place_self]
    positivity

open Classical in
/-- All residual terms, with the distances actually used in the unselected sum. -/
@[expose] noncomputable def assignedResidual : ℝ :=
  ∑ f ∈ coarseAssigned X s, ((data X s A).U f + (data X s A).Z f)

open Classical in
theorem unselected_ge_parts :
    (∑ e ∈ fineAssigned X s, (data X s A).F e) +
      (∑ Y ∈ blockAssigned X s, (data X s A).B Y) +
      (∑ f ∈ coarseAssigned X s, (data X s A).C f) +
      assignedResidual X s A ≤ X.unselected s A := by
  unfold StepOn.unselected StepOn.within assignedResidual data
  rw [fineAssigned, blockAssigned, coarseAssigned]
  simp only [Finset.sum_filter]
  have hN (f : X.T'.bondsIn s.B) :
      0 ≤ ∑ i, (X.energyIn s.B (decide (hasOutput s.m)) s.q s.V (X.chosen A s.q)).N
        (Sum.inl (i, f)) := by
    apply Finset.sum_nonneg
    intro i _
    unfold EnergyData.N
    positivity
  have hP : 0 ≤ ∑ Y : X.T'.plaquettesIn s.B,
      if X.Near s.m 5 (X.g.plaquettePlace (X.T'.lift Y.val)) then
        (X.energyIn s.B (decide (hasOutput s.m)) s.q s.V (X.chosen A s.q)).N
          (Sum.inr Y) else 0 := by
    apply Finset.sum_nonneg
    intro Y _
    split
    · unfold EnergyData.N
      positivity
    · norm_num
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (X.T'.bondsIn s.B)))
    (f := fun f => (if X.Near s.m 5 (X.g.coarsePlace (X.T'.lift f.val.1, f.val.2)) then
      (X.energyIn s.B (decide (hasOutput s.m)) s.q s.V (X.chosen A s.q)).C f else 0) +
        if X.Near s.m 5 (X.g.coarsePlace (X.T'.lift f.val.1, f.val.2)) then
          (X.energyIn s.B (decide (hasOutput s.m)) s.q s.V (X.chosen A s.q)).U f +
            (X.energyIn s.B (decide (hasOutput s.m)) s.q s.V (X.chosen A s.q)).Z f else 0)
    (g := fun f => if X.Near s.m 5 (X.g.coarsePlace (X.T'.lift f.val.1, f.val.2)) then
      (X.energyIn s.B (decide (hasOutput s.m)) s.q s.V (X.chosen A s.q)).C f +
        (X.energyIn s.B (decide (hasOutput s.m)) s.q s.V (X.chosen A s.q)).U f +
        (X.energyIn s.B (decide (hasOutput s.m)) s.q s.V (X.chosen A s.q)).Z f +
        ∑ i, (X.energyIn s.B (decide (hasOutput s.m)) s.q s.V (X.chosen A s.q)).N
          (Sum.inl (i, f)) else 0)
    (fun f _ => by split_ifs <;> linarith [hN f])
  rw [Finset.sum_add_distrib] at h
  linarith only [h, hP]

open Classical in
private theorem summed_fine_gain {t a : ℝ} (hc : 0 ≤ X.S.c₀) (hd : 0 ≤ X.S.dStar)
    (hu : 0 ≤ X.u) (ha : a ≤ √X.S.c₀ / 8) (had : a * √X.S.c₀ ≤ X.S.dStar / 4)
    (ht : t ≤ min (X.S.c₀ / 128) (X.S.dStar / 4)) (h : X.IsMarked s A)
    (hshift : ∀ e ∈ fineAssigned X s, ‖(data X s A).zw (Sum.inl (0, e))‖ ≤ a * X.u) :
    t * X.u ^ 2 * (fineMarked X s).card +
      X.S.dStar / 2 * X.u * ∑ f ∈ longMarked X s, ‖X.T.diff s.q f‖ -
      (∑ e ∈ fineAssigned X s, if (data X s A).mask e = 0 then
        ‖(data X s A).zw (Sum.inl (1, e))‖ * ‖(data X s A).X (1, e)‖ else 0) ≤
      ∑ e ∈ fineAssigned X s, (data X s A).F e := by
  have hpt (e : X.edges s.B) (he : e ∈ fineAssigned X s) :=
    fine_ge (data X s A) e hc hd hu ha had ht (decide (Sum.inl e.val ∈ s.m))
      (fun hm => h.fine e.val (of_decide_eq_true hm)) (hshift e he)
      (mask_binary X.T s.q X.u X.S.rStar e)
  have hs := Finset.sum_le_sum (fun e he => hpt e he)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, decide_eq_true_eq] at hs
  change (∑ e ∈ fineAssigned X s, (if Sum.inl e.val ∈ s.m then t * X.u ^ 2 else 0)) +
      (∑ e ∈ fineAssigned X s, (if X.u < ‖X.T.diff s.q e‖ then
        X.S.dStar / 2 * (X.u * ‖X.T.diff s.q e‖) else 0)) - _ ≤ _ at hs
  rw [← Finset.sum_filter, ← Finset.sum_filter, longAssigned_eq X s A h hu] at hs
  change (∑ e ∈ fineMarked X s, t * X.u ^ 2) +
      (∑ e ∈ longMarked X s, X.S.dStar / 2 * (X.u * ‖X.T.diff s.q e‖)) - _ ≤ _ at hs
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
  convert hs using 1
  ring

open Classical in
private theorem summed_block_gain {t w : ℝ} (hu : 0 ≤ X.u) (ht : t ≤ 1 / 2)
    (hW : w + 1 ≤ X.W) (h : X.IsMarked s A)
    (hshift : ∀ Y ∈ blockAssigned X s, ‖(data X s A).zw (Sum.inr Y)‖ ≤ w * X.u) :
    t * X.u ^ 2 * (blockMarked X s).card ≤ ∑ Y ∈ blockAssigned X s, (data X s A).B Y := by
  have hpt (Y : s.B) (hY : Y ∈ blockAssigned X s) :=
    block_ge (data X s A) Y hu ht (decide (Sum.inr (Sum.inl Y.val) ∈ s.m))
      (fun hm => (mul_le_mul_of_nonneg_right hW hu).trans
        (h.block Y.val (of_decide_eq_true hm))) (hshift Y hY)
  have hs := Finset.sum_le_sum (fun Y hY => hpt Y hY)
  simp only [decide_eq_true_eq] at hs
  change (∑ Y ∈ blockAssigned X s, if Sum.inr (Sum.inl Y.val) ∈ s.m then
    t * X.u ^ 2 else 0) ≤ _ at hs
  rw [← Finset.sum_filter] at hs
  change (∑ Y ∈ blockMarked X s, t * X.u ^ 2) ≤ _ at hs
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  simpa only [mul_comm ((blockMarked X s).card : ℝ)] using hs

open Classical in
private theorem summed_output_gain {t : ℝ} (hu : 0 ≤ X.u) (hu' : X.u ≤ X.u')
    (ht : 0 ≤ t) (hd : 0 ≤ X.S.dStar) (hc : t ≤ X.S.c₀ / 2 - X.S.dStar)
    (h : X.IsMarked s A) :
    t * X.u ^ 2 * (coarseMarked X s).card ≤ ∑ f ∈ coarseAssigned X s, (data X s A).C f := by
  have hpt (f : X.T'.bondsIn s.B) (hf : f ∈ coarseAssigned X s) :
      (if Sum.inr (Sum.inr f.val) ∈ s.m then t * X.u ^ 2 else 0) ≤ (data X s A).C f := by
    have hlong (hm : decide (Sum.inr (Sum.inr f.val) ∈ s.m) = true) :
        (data X s A).Long f := by
      have hm' := of_decide_eq_true hm
      have hout : hasOutput s.m := ⟨f.val, hm'⟩
      have hn : X.Near s.m 5 (X.g.coarsePlace (X.T'.lift f.val.1, f.val.2)) :=
        (Finset.mem_filter.mp hf).2
      have hn' := near_mono (X := X) (s := s) (by norm_num : (5 : ℝ) ≤ 14) _ hn
      have hh := h.output f.val f.property hn'
      rw [ite_eq_left hout] at hh
      exact ⟨by simp [data, StepOn.energyIn, hout], hh.mp hm'⟩
    change (if Sum.inr (Sum.inr f.val) ∈ s.m then t * (data X s A).u ^ 2 else 0) ≤ _
    simpa only [decide_eq_true_eq] using
      output_ge (data X s A) f hu hu' ht hd hc (decide (Sum.inr (Sum.inr f.val) ∈ s.m)) hlong
  have hs := Finset.sum_le_sum hpt
  rw [← Finset.sum_filter] at hs
  change (∑ f ∈ coarseMarked X s, t * X.u ^ 2) ≤ _ at hs
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  simpa only [mul_comm ((coarseMarked X s).card : ℝ)] using hs

open Classical in
/-- Absorb the estimated losses into the fine long-chord reserve and the mark gains. -/
theorem absorb_mark_gains (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hP : X.IsPlaced s) (h : X.IsMarked s A) (hM : (X.g.side : ℝ) + 1 ≤ X.M)
    (hc₀ : 0 ≤ X.S.c₀) (hd : 0 ≤ X.S.dStar) (hu : 0 ≤ X.u) (hu' : X.u ≤ X.u')
    {t a w b c : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ min (X.S.c₀ / 128) (X.S.dStar / 4))
    (ht' : t ≤ 1 / 2) (ht'' : t ≤ X.S.c₀ / 2 - X.S.dStar)
    (ha : a ≤ √X.S.c₀ / 8) (had : a * √X.S.c₀ ≤ X.S.dStar / 4) (hW : w + 1 ≤ X.W)
    (hshift : ∀ e ∈ fineAssigned X s, ‖(data X s A).zw (Sum.inl (0, e))‖ ≤ a * X.u)
    (hshift' : ∀ Y ∈ blockAssigned X s, ‖(data X s A).zw (Sum.inr Y)‖ ≤ w * X.u)
    (hmask : ∑ e ∈ fineAssigned X s, (if (data X s A).mask e = 0 then
        ‖(data X s A).zw (Sum.inl (1, e))‖ * ‖(data X s A).X (1, e)‖ else 0) ≤
      b * X.u * ∑ f ∈ longMarked X s, ‖X.T.diff s.q f‖)
    (hresid : -(c * X.u * ∑ f ∈ longMarked X s, ‖X.T.diff s.q f‖) -
      (t / 2) * X.u ^ 2 * s.m.card ≤ assignedResidual X s A)
    (hloss : b + c ≤ X.S.dStar / 2) :
    t / 2 * X.u ^ 2 * s.m.card ≤ X.unselected s A := by
  have hcount : (s.m.card : ℝ) ≤ (fineMarked X s).card +
      (blockMarked X s).card + (coarseMarked X s).card :=
    by exact_mod_cast mark_count X s hg hc hP hM
  have hcount' := mul_le_mul_of_nonneg_left hcount (mul_nonneg ht₀ (sq_nonneg X.u))
  have h₁ := summed_fine_gain X s A hc₀ hd hu ha had ht h hshift
  have h₂ := summed_block_gain X s A hu ht' hW h hshift'
  have h₃ := summed_output_gain X s A hu hu' ht₀ hd ht'' h
  have h₄ := unselected_ge_parts X s A
  have hn : 0 ≤ ∑ f ∈ longMarked X s, ‖X.T.diff s.q f‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hlong := mul_le_mul_of_nonneg_right hloss (mul_nonneg hu hn)
  nlinarith only [hcount', h₁, h₂, h₃, h₄, hmask, hresid, hlong]

end SigmaModel.EnergyLowerAt
