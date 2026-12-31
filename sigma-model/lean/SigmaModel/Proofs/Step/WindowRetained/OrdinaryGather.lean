module

public import SigmaModel.Proofs.Step.WindowRetained.SmoothGather
public import SigmaModel.Proofs.Step.WindowRetained.Labels

/-! The cancellation of the old smooth singletons in LowWindowRetainedBound, L2008–L2012. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset Bg.Polymer

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G')

/-- The block set of an ordinary exponent is contained in its support. -/
theorem term_blocks_subset (k : TermKind) (o : G') (R : Finset G') (r : Fin 3) :
    R ⊆ X.supp (.term k o R r) := by
  intro y hy
  unfold StepOn.supp wide
  refine mem_biUnion.mpr ⟨y, by simp [StepOn.place, hy], mem_image.mpr
    ⟨X.T'.lift y, ?_, X.T'.proj_lift y⟩⟩
  unfold planeBall
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i
    simp
  · intro i
    simp
  · rw [sub_self]
    simp [euclNorm]
    positivity

/-- The indexed smooth singletons at a fixed support are precisely the corresponding labels
in the retained list. -/
theorem smooth_key_sum (Y : G') (P Q : Finset G') (V : Config G' n)
    (L : Finset (StepLabel G G'))
    (hL : ∀ a, a ∈ L ↔ a.order < 6 ∧ X.supp a ⊆ P)
    (hQ : Q ⊆ P) :
    (∑ R ∈ Q.powerset.filter (fun R => X.supp (.term .smooth Y R 0) = Q),
      X.weightIn Q {StepLabel.term .smooth Y R 0} V) =
      ∑ a ∈ L, if (∃ R, a = .term .smooth Y R 0) ∧ X.supp a = Q then
        singleValue X.selections Y V a else 0 := by
  classical
  let S := Q.powerset.filter fun R => X.supp (.term .smooth Y R 0) = Q
  let f : Finset G' → StepLabel G G' := fun R => .term .smooth Y R 0
  have hS : S.image f =
      L.filter (fun a => (∃ R, a = .term .smooth Y R 0) ∧ X.supp a = Q) := by
    ext a
    simp only [mem_image, mem_filter, S, mem_powerset, f]
    constructor
    · rintro ⟨R, ⟨_, hs⟩, rfl⟩
      exact ⟨(hL _).mpr ⟨by simp [StepLabel.order, TermKind.order], hs ▸ hQ⟩,
        ⟨R, rfl⟩, hs⟩
    · rintro ⟨_, ⟨R, rfl⟩, hs⟩
      exact ⟨R, ⟨hs ▸ term_blocks_subset X .smooth Y R 0, hs⟩, rfl⟩
  rw [← sum_filter, ← hS, sum_image (fun R _ R' _ h => by simpa [f] using h)]
  apply sum_congr rfl
  intro R hR
  have hs : X.supp (f R) = Q := (mem_filter.mp hR).2
  have hw : X.selections.weight {f R} V = X.weightIn Q {f R} V := by
    change X.weightIn (supportUnion X.supp {f R}) {f R} V = _
    simp [supportUnion, hs]
  rw [singleValue, ite_eq_left (base_term_single X .smooth Y R 0), hw]
  simp [StepOn.selections, StepOn.anchor, f]

/-- Every smooth low singleton is removed by the separately retained smooth family. -/
theorem smooth_sum_labels (Y : G') (P : Finset G') (V : Config G' n)
    (L : Finset (StepLabel G G'))
    (hL : ∀ a, a ∈ L ↔ a.order < 6 ∧ X.supp a ⊆ P)
    (hV : ∀ e ∈ X.T'.bondsIn P, ‖X.T'.diff V e‖ < 4 * X.u') :
    -(∑ Q ∈ P.powerset, ∑ E ∈ (X.T'.bondsIn P).powerset, X.smoothSingles Y Q E V) =
      ∑ a ∈ L, if ∃ R, a = .term .smooth Y R 0 then singleValue X.selections Y V a else 0 := by
  rw [smooth_singletons_sum X Y P V hV]
  have hs : (∑ Q ∈ P.powerset,
      ∑ R ∈ Q.powerset.filter (fun R => X.supp (.term .smooth Y R 0) = Q),
        X.weightIn Q {StepLabel.term .smooth Y R 0} V) =
      ∑ Q ∈ P.powerset, ∑ a ∈ L,
        if (∃ R, a = .term .smooth Y R 0) ∧ X.supp a = Q then
          singleValue X.selections Y V a else 0 := by
    apply sum_congr rfl
    intro Q hQ
    exact smooth_key_sum X Y P Q V L hL (mem_powerset.mp hQ)
  rw [hs]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  have hmem := mem_powerset.mpr (hL a |>.mp ha).2
  rw [sum_eq_single (X.supp a)]
  · simp
  · intro Q _ hne
    simp [Ne.symm hne]
  · exact fun h => (h hmem).elim

private theorem bondsIn_subset {P Q : Finset G'} (h : P ⊆ Q) :
    X.T'.bondsIn P ⊆ X.T'.bondsIn Q := by
  intro e he
  simp only [Periods.bondsIn, mem_filter, mem_product] at he ⊢
  exact ⟨⟨h he.1.1, he.1.2⟩, h he.2⟩

/-- The low logarithm after subtracting the separately transferred smooth factors. -/
theorem gather_ordinary (Y : G') (V : Config G' n)
    (L : Finset (StepLabel G G'))
    (hL : ∀ a, a ∈ L ↔ a.order < 6 ∧ X.supp a ⊆ X.T'.ball X.M' Y)
    (hV : ∀ e ∈ X.T'.bondsIn (X.T'.ball X.M' Y), ‖X.T'.diff V e‖ < 4 * X.u') :
    let P := X.T'.ball X.M' Y;
    let E := X.T'.bondsIn P;
    -((X.lowOut - X.smoothSingles).gather X.T' X.M' Y P E V) =
      (∑ a ∈ L, if ∃ R, a = .term .smooth Y R 0 then 0 else
        singleValue X.selections Y V a) +
      (2 : 𝕜)⁻¹ * (∑ p ∈ L ×ˢ L, pairValue X.selections Y V p) := by
  classical
  dsimp only
  let P := X.T'.ball X.M' Y
  let E := X.T'.bondsIn P
  have h1 : ∀ a ∈ L, X.T'.bondsIn (X.selections.supp a) ⊆ E :=
    fun a ha => bondsIn_subset X ((hL a).mp ha).2
  have h2 : ∀ p ∈ L ×ˢ L, pairGraph X.selections X.T' p ⊆ E := by
    intro p hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    exact union_subset (h1 _ ha) (h1 _ hb)
  have hg := gather_lowOrder X.selections X.T' Y V X.u' P E L hL
    label_order_ge_two hV
  have hs := smooth_sum_labels X Y P V L hL hV
  change -((X.lowOut - X.smoothSingles).gather X.T' X.M' Y P E V) = _
  rw [TermFamily.gather, ite_eq_left ⟨Subset.rfl, Subset.rfl⟩,
    ite_eq_left ⟨rfl, rfl⟩]
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, neg_sub]
  rw [show (∑ Q ∈ P.powerset, ∑ H ∈ E.powerset, X.smoothSingles Y Q H V) -
      ∑ Q ∈ P.powerset, ∑ H ∈ E.powerset, X.lowOut Y Q H V =
      -(∑ Q ∈ P.powerset, ∑ H ∈ E.powerset, X.lowOut Y Q H V) -
        -(∑ Q ∈ P.powerset, ∑ H ∈ E.powerset, X.smoothSingles Y Q H V) by abel]
  rw [show -(∑ Q ∈ P.powerset, ∑ H ∈ E.powerset, X.lowOut Y Q H V) = _ from hg, hs]
  rw [Finset.sum_congr rfl (fun a ha => ite_eq_left (h1 a ha)),
    Finset.sum_congr rfl (fun p hp => ite_eq_left (h2 p hp)), add_sub_right_comm,
    ← Finset.sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro a _
  split_ifs <;> simp_all

end SigmaModel.WindowRetained


