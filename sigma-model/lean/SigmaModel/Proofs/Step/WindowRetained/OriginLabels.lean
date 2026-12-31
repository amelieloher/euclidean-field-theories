module

public import SigmaModel.Proofs.Step.WindowRetained.OriginGrouping

/-! Identify the ordinary exponent labels in a fixed region by their order and origin,
LowWindowRetainedBound, L2012–L2024. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G')

/-- The kinds of retained first powers at each order. -/
@[expose] def ordinaryKinds (j : Fin 2) : Finset TermKind :=
  if j = 0 then {.loc, .mat 0, .poly 0} else {.mat 1, .poly 1}

theorem ordinaryKinds_mem (j : Fin 2) (k : TermKind) :
    k ∈ ordinaryKinds j ↔ k.order = 2 * (j.val + 1) ∧ k ≠ .smooth := by
  fin_cases j
  · change k ∈ ordinaryKinds 0 ↔ k.order = 2 ∧ k ≠ .smooth
    rw [show ordinaryKinds 0 = {.loc, .mat 0, .poly 0} by rfl]
    simp only [mem_insert, mem_singleton]
    rw [order_two_kind_iff]
    constructor
    · intro h
      exact ⟨h, by rcases h with rfl | rfl | rfl <;> decide⟩
    · exact And.left
  · simpa [ordinaryKinds] using (order_four_kind_iff k).symm

/-- The finite region determines each retained block-set index independently of its kind. -/
@[expose] noncomputable def retainedBlockSets (P : Finset G') (o : G') : Finset (Finset G') :=
  P.powerset.filter fun R => wide X.g X.T' X.M 20 (insert o R) ⊆ P

theorem term_support_iff (P : Finset G') (o : G') (R : Finset G') (k : TermKind) :
    X.supp (.term k o R 0) ⊆ P ↔ R ∈ retainedBlockSets X P o := by
  unfold retainedBlockSets
  simp only [mem_filter, mem_powerset]
  have he : X.supp (.term k o R 0) = wide X.g X.T' X.M 20 (insert o R) := by
    simp [StepOn.supp,StepLabel.IsMark,StepOn.place]
  rw [← he]
  exact ⟨fun hs => ⟨(term_blocks_subset X k o R 0).trans hs, hs⟩, And.right⟩

/-- The labels of a specified ordinary order and origin are exactly a Cartesian index set. -/
theorem retained_origin_labels (P : Finset G') (o : G') (j : Fin 2)
    (L : Finset (StepLabel G G')) (hL : ∀ a, a ∈ L ↔ a.order < 6 ∧ X.supp a ⊆ P) :
    L.filter (fun a => ∃ k ∈ ordinaryKinds j, ∃ R, a = .term k o R 0) =
      ((retainedBlockSets X P o) ×ˢ ordinaryKinds j).image
        (fun p => StepLabel.term p.2 o p.1 0) := by
  ext a
  simp only [mem_filter, mem_image, mem_product]
  constructor
  · rintro ⟨ha, k, hk, R, rfl⟩
    exact ⟨(R,k), ⟨(term_support_iff X P o R k).mp ((hL _).mp ha).2, hk⟩, rfl⟩
  · rintro ⟨⟨R,k⟩, ⟨hR,hk⟩, rfl⟩
    have hkind := (ordinaryKinds_mem j k).mp hk
    have ho : (StepLabel.term k o R (0 : Fin 3) : StepLabel G G').order < 6 := by
      simp only [StepLabel.order, hkind.1, Fin.val_zero, zero_add]
      omega
    exact ⟨(hL _).mpr ⟨ho, (term_support_iff X P o R k).mpr hR⟩, k,hk,R,rfl⟩

/-- With attachment cutoffs equal to one, the masked ordinary sum at a given order
is the deterministic exponent sum on the admitted support sets. -/
theorem retained_origin_sum (P : Finset G') (o : G') (j : Fin 2)
    (s : StepState n G G') (L : Finset (StepLabel G G'))
    (hL : ∀ a, a ∈ L ↔ a.order < 6 ∧ X.supp a ⊆ P)
    (hatt : ∀ k ∈ ordinaryKinds j, ∀ R ∈ retainedBlockSets X P o,
      X.att s (insert o R) = 1) :
    (∑ a ∈ L.filter (fun a => ∃ k ∈ ordinaryKinds j, ∃ R, a = .term k o R 0),
      X.factor s a) = restrictedExpo X s j P o := by
  rw [retained_origin_labels X P o j L hL,
    sum_image (fun a _ b _ h => by
      rcases a with ⟨R,k⟩
      rcases b with ⟨S,l⟩
      cases h
      rfl),
    sum_product]
  unfold restrictedExpo
  apply sum_congr rfl
  intro R hR
  have h (k : TermKind) (hk : k ∈ ordinaryKinds j) :
      X.factor s (.term k o R 0) = X.expo s k o R := by
    simp [StepOn.factor, StepOn.place, StepOn.powerPart, hatt k hk R hR]
  rw [sum_congr rfl h]
  fin_cases j
  · simp [ordinaryKinds,add_assoc]
  · simp [ordinaryKinds]

end SigmaModel.WindowRetained
