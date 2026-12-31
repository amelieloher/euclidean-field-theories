module

public import SigmaModel.Proofs.Bg.Polymer.Tree.Rooted

/-! The constant-one bound on finite sums of rooted trees (L1703–1710, L2924–2930). -/

public section

noncomputable section

open scoped Classical

namespace SigmaModel.Bg.Polymer.Joining

open Finset SimpleGraph

variable {P : Type*} {G : SimpleGraph P} {κ a : P → ℝ}

/-- The finite form of the KP test used in the induction. -/
@[expose] def FiniteTest (G : SimpleGraph P) (κ a : P → ℝ) : Prop :=
  ∀ p (s : Finset P), (∀ q ∈ s, G.Adj p q) → ∑ q ∈ s, κ q * Real.exp (a q) ≤ a p

private theorem sum_group_root (s : Finset (Rooted G)) (w : Rooted G → ℝ) :
    (∑ t ∈ s, w t) =
      ∑ p ∈ s.image Rooted.root, ∑ t ∈ s.filter (fun t => t.root = p), w t :=
  (sum_fiberwise_of_maps_to (fun _ ht => mem_image_of_mem _ ht) w).symm

private theorem sum_forests_le {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (F : Finset (Finset ι)) :
    (∑ f ∈ F, ∏ i ∈ f, w i) ≤ Real.exp (∑ i ∈ F.biUnion id, w i) := by
  calc
    _ ≤ ∑ f ∈ (F.biUnion id).powerset, ∏ i ∈ f, w i :=
      sum_le_sum_of_subset_of_nonneg
        (fun f hf => mem_powerset.mpr (subset_biUnion_of_mem id hf))
        (fun f _ _ => prod_nonneg (fun i _ => hw i))
    _ = ∏ i ∈ F.biUnion id, (1 + w i) := (prod_one_add _).symm
    _ ≤ _ := Real.prod_one_add_le_exp_sum _ hw

private theorem rooted_bounded_card (hκ : ∀ p, 0 ≤ κ p) (hKP : FiniteTest G κ a) :
    ∀ (n : ℕ) (p : P) (S : Finset (Rooted G)),
      (∀ t ∈ S, t.root = p ∧ t.verts.card ≤ n) →
      ∑ t ∈ S, t.weight κ ≤ κ p * Real.exp (a p) := by
  intro n
  induction n with
  | zero =>
    intro p S hS
    have he : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun t ht =>
      (not_le_of_gt (card_pos.mpr ⟨t.root, t.root_mem⟩)) (hS t ht).2)
    rw [he, sum_empty]
    exact mul_nonneg (hκ p) (Real.exp_pos _).le
  | succ n ih =>
    intro p S hS
    let F := S.image Rooted.forest
    let U := F.biUnion id
    have hb (t : Rooted G) (ht : t ∈ U) : G.Adj p t.root ∧ t.verts.card ≤ n := by
      obtain ⟨B, hB, htB⟩ := mem_biUnion.mp ht
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hB
      obtain ⟨x, rfl⟩ := (u.mem_forest _).mp htB
      exact ⟨(hS u hu).1 ▸ u.branch_le x,
        Nat.lt_succ_iff.mp ((u.branch_card_lt x).trans_le (hS u hu).2)⟩
    have hsum : (∑ t ∈ U, t.weight κ) ≤ a p := by
      rw [sum_group_root]
      refine le_trans (sum_le_sum (fun q _ => ih q _ (fun t ht => ?_))) (hKP p _ ?_)
      · exact ⟨(mem_filter.mp ht).2, (hb t (mem_filter.mp ht).1).2⟩
      · intro q hq
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hq
        exact (hb t ht).1
    calc
      _ = ∑ t ∈ S, κ p * ∏ b ∈ t.forest, b.weight κ :=
        sum_congr rfl (fun t ht => by rw [t.weight_forest, (hS t ht).1])
      _ = κ p * ∑ B ∈ F, ∏ b ∈ B, b.weight κ := by
        rw [mul_sum, sum_image]
        exact fun t ht u hu h => Rooted.eq_of_root_forest
          ((hS t ht).1.trans (hS u hu).1.symm) h
      _ ≤ κ p * Real.exp (∑ t ∈ U, t.weight κ) :=
        mul_le_mul_of_nonneg_left (sum_forests_le (Rooted.weight_nonneg κ hκ) F) (hκ p)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) (hκ p)

theorem rooted_sum_bound (hκ : ∀ p, 0 ≤ κ p) (hKP : FiniteTest G κ a)
    (p : P) (S : Finset (Rooted G)) (hS : ∀ t ∈ S, t.root = p) :
    ∑ t ∈ S, t.weight κ ≤ κ p * Real.exp (a p) :=
  rooted_bounded_card hκ hKP (S.sup (fun t => t.verts.card)) p S
    (fun t ht => ⟨hS t ht, le_sup (f := fun u : Rooted G => u.verts.card) ht⟩)

theorem rooted_focus_bound (hκ : ∀ p, 0 ≤ κ p) (hKP : FiniteTest G κ a)
    (focus : P → Prop) (S : Finset (Rooted G)) (hS : ∀ t ∈ S, focus t.root) :
    ∑ t ∈ S, t.weight κ ≤ ∑ p ∈ S.image Rooted.root, if focus p then κ p * Real.exp (a p)
      else 0 := by
  rw [sum_group_root]
  refine sum_le_sum (fun p hp => ?_)
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
  rw [ite_eq_left (hS t ht)]
  exact rooted_sum_bound hκ hKP t.root _ (fun u hu => (mem_filter.mp hu).2)

end SigmaModel.Bg.Polymer.Joining
