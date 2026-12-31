module

public import Phi44.Proofs.Foundations.GPPS.Switch.Collision
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Independent and collision-free endpoint assignments -/

open Filter
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPS.Switch

variable {X I J : Type} [Fintype X] [DecidableEq X]

/-- An assignment of exterior labels that avoids its own marks. -/
public def GoodAssignment (S : Finset X) (f : I → X) : Prop :=
  Function.Injective f ∧ ∀ i, f i ∉ S

/-- Two assignments with distinct exterior slots that avoid both mark sets. -/
public def SafeAssignment (S T : Finset X) (f : I → X) (g : J → X) : Prop :=
  GoodAssignment (S ∪ T) (Sum.elim f g)

private def goodEquiv (S : Finset X) : {f : I → X // GoodAssignment S f} ≃ Placement I S where
  toFun f := ⟨fun i => ⟨f.val i, Finset.mem_compl.mpr (f.property.2 i)⟩,
    fun _ _ h => f.property.1 (congrArg Subtype.val h)⟩
  invFun f := ⟨fun i => (f i).val,
    ⟨fun _ _ h => f.injective (Subtype.ext h), fun i => Finset.mem_compl.mp (f i).property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Count the choices for one colour. -/
public theorem card_good_assignment [Fintype I] (S : Finset X) :
    Nat.card {f : I → X // GoodAssignment S f} =
      (Fintype.card X - S.card).descFactorial (Fintype.card I) :=
  (Nat.card_congr (goodEquiv S)).trans (card_placement S)

private def safeEquiv (S T : Finset X) :
    {p : (I → X) × (J → X) // SafeAssignment S T p.1 p.2} ≃
      {f : I ⊕ J → X // GoodAssignment (S ∪ T) f} where
  toFun p := ⟨Sum.elim p.val.1 p.val.2, p.property⟩
  invFun f := ⟨(f.val ∘ Sum.inl, f.val ∘ Sum.inr), by
    have he : Sum.elim (f.val ∘ Sum.inl) (f.val ∘ Sum.inr) = f.val := by
      funext a
      cases a <;> rfl
    unfold SafeAssignment
    rw [he]
    exact f.property⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (funext fun a => by cases a <;> rfl)

/-- Count the jointly collision-free choices for both colours. -/
public theorem card_safe_assignment [Fintype I] [Fintype J] (S T : Finset X) (hST : Disjoint S T) :
    Nat.card {p : (I → X) × (J → X) // SafeAssignment S T p.1 p.2} =
      (Fintype.card X - (S.card + T.card)).descFactorial (Fintype.card I + Fintype.card J) := by
  rw [Nat.card_congr (safeEquiv S T), card_good_assignment, Finset.card_union_of_disjoint hST,
    Fintype.card_sum]

omit [Fintype X] in
/-- A safe assignment is individually good for each colour. -/
public theorem safeAssignment_good {S T : Finset X} {f : I → X} {g : J → X}
    (h : SafeAssignment S T f g) : GoodAssignment S f ∧ GoodAssignment T g := by
  exact ⟨⟨fun _ _ he => Sum.inl.inj (h.1 he),
    fun i hi => h.2 (.inl i) (Finset.mem_union_left _ hi)⟩,
    ⟨fun _ _ he => Sum.inr.inj (h.1 he), fun i hi => h.2 (.inr i) (Finset.mem_union_right _ hi)⟩⟩

omit [Fintype X] [DecidableEq X] in
private theorem sum_elim_inj_iff {K : Type} (f : I → X) (g : K → X) :
    Function.Injective (Sum.elim f g) ↔
      Function.Injective f ∧ Function.Injective g ∧ ∀ i j, f i ≠ g j := by
  constructor
  · intro h
    exact ⟨fun _ _ he => Sum.inl.inj (h he), fun _ _ he => Sum.inr.inj (h he),
      fun i j he => by have hh : Sum.inl i = Sum.inr j := h he; contradiction⟩
  · rintro ⟨hf, hg, hdis⟩ (i | j) (i' | j') he
    · exact congrArg Sum.inl (hf he)
    · exact (hdis i j' he).elim
    · exact (hdis i' j he.symm).elim
    · exact congrArg Sum.inr (hg he)

omit [Fintype X] [DecidableEq X] in
/-- Adding an injective list of fixed marks to exterior labels yields an
injection exactly when the exterior labels are distinct and avoid those marks. -/
public theorem injective_sum_good_iff {K : Type} (S : Finset X) (f : I → X)
    (g : K ↪ X) (hg : ∀ x, x ∈ S ↔ ∃ j, g j = x) :
    Function.Injective (Sum.elim f g) ↔ GoodAssignment S f := by
  rw [sum_elim_inj_iff]
  exact ⟨fun ⟨hf, _, hdis⟩ => ⟨hf, fun i h => by
      obtain ⟨j, hj⟩ := (hg _).mp h
      exact hdis i j hj.symm⟩,
    fun ⟨hf, h⟩ => ⟨hf, g.injective, fun i j he => h i ((hg _).mpr ⟨j, he.symm⟩)⟩⟩

omit [Fintype X] in
/-- Separate the two families of exterior labels from the two fixed lists of
moment marks. -/
public theorem injective_double_sum_iff {K L : Type} (S T : Finset X) (f : I → X) (g : J → X)
    (a : K ↪ X) (b : L ↪ X) (hab : ∀ i j, a i ≠ b j)
    (hS : ∀ x, x ∈ S ↔ ∃ i, a i = x) (hT : ∀ x, x ∈ T ↔ ∃ i, b i = x) :
    Function.Injective (Sum.elim (Sum.elim f a) (Sum.elim g b)) ↔ SafeAssignment S T f g := by
  let e := Equiv.sumSumSumComm I K J L
  let d : (K ⊕ L) ↪ X := ⟨Sum.elim a b, (sum_elim_inj_iff a b).mpr ⟨a.injective, b.injective, hab⟩⟩
  have he : Sum.elim (Sum.elim f a) (Sum.elim g b) =
      (Sum.elim (Sum.elim f g) d) ∘ e := by
    funext j
    rcases j with (i | k) | (j | l) <;> rfl
  rw [he, e.injective_comp]
  apply injective_sum_good_iff
  intro x
  rw [Finset.mem_union, hS, hT]
  exact ⟨fun h => h.elim (fun ⟨i, hi⟩ => ⟨.inl i, hi⟩) (fun ⟨i, hi⟩ => ⟨.inr i, hi⟩),
    fun ⟨i, hi⟩ => by cases i; exact Or.inl ⟨_, hi⟩; exact Or.inr ⟨_, hi⟩⟩

end Phi44.Proofs.GPPS.Switch
