module

public import SigmaModel.Statements.Exp.Terms

/-!
# Counting grounded displacement pairs in the kinetic tail (L1636–L1640)

For a fixed pair of displacements and a root, the retained block key is unique.
-/

public section

namespace SigmaModel.ExpTail

open Classical Finset

variable {G E D : Type}

/-- Group a positive pair envelope by its retained block key and anchor. -/
@[expose] noncomputable def pairBudget (roots : Finset G → Finset E) (key : E → D → Finset G)
    (a : D → ℝ) (o : G) (P : Finset G) : ℝ :=
  ∑ e ∈ roots P, ∑' d, if key e d = P ∧ o ∈ P then a d else 0

theorem pairBudget_nonneg (roots : Finset G → Finset E) (key : E → D → Finset G)
    (a : D → ℝ) (ha : ∀ d, 0 ≤ a d) (o : G) (P : Finset G) :
    0 ≤ pairBudget roots key a o P := by
  apply Finset.sum_nonneg
  intro e _
  apply tsum_nonneg
  intro d
  split_ifs <;> simp [ha]

theorem pairBudget_zero (roots : Finset G → Finset E) (key : E → D → Finset G)
    (a : D → ℝ) (o : G) (P : Finset G)
    (h : ¬ o ∈ P ∨ ∀ e, ∀ d, key e d ≠ P) :
    pairBudget roots key a o P = 0 := by
  unfold pairBudget
  apply Finset.sum_eq_zero
  intro e _
  refine (tsum_congr fun d => ?_).trans tsum_zero
  rcases h with ho | hk
  · simp [ho]
  · simp [hk e d]

theorem summable_keyed (key : E → D → Finset G) (a : D → ℝ)
    (ha : ∀ d, 0 ≤ a d) (hs : Summable a) (e : E) (o : G) (P : Finset G) :
    Summable fun d => if key e d = P ∧ o ∈ P then a d else 0 :=
  hs.of_nonneg_of_le (fun _ => by split_ifs <;> simp [ha])
    (fun _ => by split_ifs <;> simp [ha])

/-- Site summation reduces to a finite root count for each displacement pair. -/
theorem count_budget (roots : Finset G → Finset E) (key : E → D → Finset G)
    (a : D → ℝ) (ha : ∀ d, 0 ≤ a d) (hs : Summable a)
    (w : Finset G → ℝ) (hw : ∀ P, 0 ≤ w P) (Y : Finset (G × Finset G))
    (Q : D → Finset E) (W N : D → ℝ)
    (hW : ∀ d, 0 ≤ W d) (hN : ∀ d, 0 ≤ N d)
    (hroot : ∀ d p e, p ∈ Y → e ∈ roots p.2 →
      key e d = p.2 → p.1 ∈ p.2 → e ∈ Q d)
    (hweight : ∀ d p e, p ∈ Y → e ∈ roots p.2 →
      key e d = p.2 → p.1 ∈ p.2 → w p.2 ≤ W d ∧ (p.2.card:ℝ) ≤ N d)
    (hmajor : Summable fun d => (Q d).card * (N d * (W d * a d))) :
    ∑ p ∈ Y, w p.2 * pairBudget roots key a p.1 p.2 ≤
      ∑' d, (Q d).card * (N d * (W d * a d)) := by
  classical
  let f (p : G × Finset G) (e : E) (d : D) :=
    if key e d = p.2 ∧ p.1 ∈ p.2 then w p.2 * a d else 0
  have hf (p : G × Finset G) (e : E) : Summable (f p e) :=
    (hs.mul_left (w p.2)).of_nonneg_of_le
      (fun d => by dsimp [f]; split_ifs; exact mul_nonneg (hw _) (ha _); exact le_rfl)
      (fun d => by dsimp [f]; split_ifs; exact le_rfl; exact mul_nonneg (hw _) (ha _))
  have heq (p : G × Finset G) :
      w p.2 * pairBudget roots key a p.1 p.2 = ∑ e ∈ roots p.2, ∑' d, f p e d := by
    rw [pairBudget, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [← tsum_mul_left]
    apply tsum_congr
    intro d
    simp only [f]
    split_ifs <;> ring
  simp_rw [heq]
  have hsum (p : G × Finset G) : Summable fun d => ∑ e ∈ roots p.2, f p e d :=
    summable_sum (fun e _ => hf p e)
  simp_rw [← Summable.tsum_finsetSum (fun e _ => hf _ e)]
  rw [← Summable.tsum_finsetSum (fun p _ => hsum p)]
  refine (summable_sum (fun p _ => hsum p)).tsum_le_tsum
    (fun d => ?_) hmajor
  let R := Y.biUnion fun p => roots p.2
  have hswap : (∑ p ∈ Y, ∑ e ∈ roots p.2, f p e d) =
      ∑ e ∈ R, ∑ p ∈ Y, if e ∈ roots p.2 then f p e d else 0 := by
    rw [Finset.sum_comm (s := R) (t := Y)]
    apply Finset.sum_congr rfl
    intro p hp
    have heq : roots p.2 = R.filter (fun e => e ∈ roots p.2) := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun he => ⟨Finset.mem_biUnion.mpr ⟨p,hp,he⟩,he⟩,And.right⟩
    calc
      _ = ∑ e ∈ R.filter (fun e => e ∈ roots p.2), f p e d :=
        congrArg (fun S : Finset E => ∑ e ∈ S, f p e d) heq
      _ = _ := Finset.sum_filter ..
  rw [hswap]
  have hzero (e : E) (he : e ∉ Q d) :
      (∑ p ∈ Y, if e ∈ roots p.2 then f p e d else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    dsimp [f]
    split_ifs with hr hk
    · exact (he (hroot d p e hp hr hk.1 hk.2)).elim
    · rfl
    · rfl
  have hrow (e : E) :
      (∑ p ∈ Y, if e ∈ roots p.2 then f p e d else 0) ≤ N d * (W d * a d) := by
    let S := Y.filter fun p => e ∈ roots p.2 ∧ key e d = p.2 ∧ p.1 ∈ p.2
    have he : (∑ p ∈ Y, if e ∈ roots p.2 then f p e d else 0) =
        ∑ p ∈ S, w p.2 * a d := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      dsimp [f]
      split_ifs <;> simp_all
    rw [he]
    by_cases hS : S.Nonempty
    · obtain ⟨p,hp⟩ := hS
      obtain ⟨hpY,hr,hk,ho⟩ := Finset.mem_filter.mp hp
      have hb := hweight d p e hpY hr hk ho
      have hcard : (S.card : ℝ) ≤ N d := by
        have hinj : Set.InjOn Prod.fst (S : Set (G × Finset G)) := by
          intro p₁ hp₁ p₂ hp₂ he
          have ha := (Finset.mem_filter.mp hp₁).2.2.1
          have hb := (Finset.mem_filter.mp hp₂).2.2.1
          exact Prod.ext he (ha.symm.trans hb)
        have hsub : S.image Prod.fst ⊆ key e d := by
          intro o ho
          obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ho
          obtain ⟨_,_,hh,hq⟩ := Finset.mem_filter.mp hq
          rwa [hh]
        have hh := Finset.card_le_card hsub
        rw [Finset.card_image_of_injOn hinj,hk] at hh
        exact (Nat.cast_le.mpr hh).trans hb.2
      calc
        _ ≤ ∑ _ ∈ S, W d * a d := Finset.sum_le_sum fun q hq => by
          obtain ⟨hqY,hr,hk,ho⟩ := Finset.mem_filter.mp hq
          exact mul_le_mul_of_nonneg_right (hweight d q e hqY hr hk ho).1 (ha d)
        _ = S.card * (W d * a d) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard (mul_nonneg (hW d) (ha d))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.sum_empty]
      exact mul_nonneg (hN d) (mul_nonneg (hW d) (ha d))
  calc
    _ = ∑ e ∈ R.filter (· ∈ Q d), ∑ p ∈ Y,
        if e ∈ roots p.2 then f p e d else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs with he
      · rfl
      · exact hzero e he
    _ ≤ ∑ _ ∈ R.filter (· ∈ Q d), N d * (W d * a d) :=
      Finset.sum_le_sum fun e _ => hrow e
    _ = (R.filter (· ∈ Q d)).card * (N d * (W d * a d)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card fun e he => (Finset.mem_filter.mp he).2))
      (mul_nonneg (hN d) (mul_nonneg (hW d) (ha d)))

end SigmaModel.ExpTail
