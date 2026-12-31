module

public import SigmaModel.Proofs.Bg.Gauss2.Wick.PartitionSum

/-!
# Partitions closed under a collection of groups

Factorization across closed groups for WickConnected at L2050 and L3693,
and across all groups for WickOrdered at L2548.
-/

public section

open Classical Finset

namespace SigmaModel.Bg.WickPairings

variable {ι α R : Type*} [DecidableEq ι] [DecidableEq α] [CommSemiring R]

/-- A block is wholly inside or wholly outside each specified group. -/
@[expose] def ClosedGroups (g : ι → α) (J : Finset α) (b : Finset ι) : Prop :=
  ∀ j ∈ J, (∀ i ∈ b, g i = j) ∨ (∀ i ∈ b, g i ≠ j)

theorem factor_closed (g : ι → α) (w : Finset ι → R) (s : Finset ι) (J : Finset α) :
    partitionSum (fun b => if ClosedGroups g J b then w b else 0) s =
      (∏ j ∈ J, partitionSum w (s.filter (fun i => g i = j))) *
        partitionSum w (s.filter (fun i => g i ∉ J)) := by
  induction J using Finset.induction_on generalizing s with
  | empty => simp [ClosedGroups]
  | insert j J hj ih =>
    let t := s.filter (fun i => g i = j)
    let v := fun b => if ClosedGroups g J b then w b else 0
    have ht : t ⊆ s := filter_subset _ _
    have hl (b : Finset ι) (hb : b ⊆ s) :
        (∀ i ∈ b, g i = j) ↔ b ⊆ t := by
      simp only [t, subset_iff, mem_filter]
      exact ⟨fun h i hi => ⟨hb hi, h i hi⟩, fun h i hi => (h hi).2⟩
    have hr (b : Finset ι) (hb : b ⊆ s) :
        (∀ i ∈ b, g i ≠ j) ↔ b ⊆ s \ t := by
      simp only [t, subset_iff, mem_sdiff, mem_filter]
      exact ⟨fun h i hi => ⟨hb hi, fun he => h i hi he.2⟩,
        fun h i hi he => (h hi).2 ⟨hb hi, he⟩⟩
    calc
      _ = partitionSum (fun b => (if b ⊆ t then w b else 0) +
            (if b ⊆ s \ t then v b else 0)) s := by
          apply partitionSum_congr
          intro b hb hn
          have he : ClosedGroups g (insert j J) b ↔
              ((∀ i ∈ b, g i = j) ∨ (∀ i ∈ b, g i ≠ j)) ∧ ClosedGroups g J b := by
            simp [ClosedGroups]
          by_cases h₁ : b ⊆ t
          · have h₂ : ¬ b ⊆ s \ t := by
              obtain ⟨i, hi⟩ := hn
              exact fun h => (mem_sdiff.mp (h hi)).2 (h₁ hi)
            have hv : ClosedGroups g J b := fun k hk => Or.inr fun i hi heq =>
              hj (heq.symm.trans ((hl b hb).mpr h₁ i hi) ▸ hk)
            rw [ite_eq_left (he.mpr ⟨Or.inl ((hl b hb).mpr h₁), hv⟩),
              ite_eq_left h₁, ite_eq_right h₂, add_zero]
          · by_cases h₂ : b ⊆ s \ t
            · have hh := he.trans (and_iff_right
                (Or.inr ((hr b hb).mpr h₂) :
                  (∀ i ∈ b, g i = j) ∨ (∀ i ∈ b, g i ≠ j)))
              rw [hh, ite_eq_right h₁, ite_eq_left h₂, zero_add]
            · simp [he, (hl b hb).not.mpr h₁, (hr b hb).not.mpr h₂, h₁, h₂]
      _ = partitionSum w t * partitionSum v (s \ t) := partitionSum_split w v ht
      _ = _ := by
        have hfilter (k : α) (hk : k ∈ J) :
            (s \ t).filter (fun i => g i = k) = s.filter (fun i => g i = k) := by
          ext i
          simp only [mem_filter, mem_sdiff, t]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
            ⟨⟨h.1, fun he => hj (h.2.symm.trans he.2 ▸ hk)⟩, h.2⟩⟩
        have hrest : (s \ t).filter (fun i => g i ∉ J) =
            s.filter (fun i => g i ∉ insert j J) := by
          ext i
          simp only [mem_filter, mem_sdiff, mem_insert, not_or, t]
          tauto
        rw [show partitionSum v (s \ t) = _ from ih (s \ t), hrest, prod_insert hj, mul_assoc]
        congr 2
        exact prod_congr rfl fun k hk => congrArg (partitionSum w) (hfilter k hk)

omit [DecidableEq ι] in
theorem prod_fibers (g : ι → α) (f : ι → R) (s : Finset ι) (J : Finset α) :
    (∏ j ∈ J, ∏ i ∈ s.filter (fun i => g i = j), f i) =
      ∏ i ∈ s.filter (fun i => g i ∈ J), f i := by
  rw [← prod_fiberwise_of_maps_to (fun i hi => (mem_filter.mp hi).2) f]
  exact prod_congr rfl fun j hj => prod_congr (by ext i; simp; aesop) fun _ _ => rfl

end SigmaModel.Bg.WickPairings
