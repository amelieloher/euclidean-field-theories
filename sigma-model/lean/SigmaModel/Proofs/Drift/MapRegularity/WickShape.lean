module

public import SigmaModel.Proofs.Drift.MapRegularity.WickJet
public import SigmaModel.Proofs.Drift.MapRegularity.DiagramFamily
public import SigmaModel.Proofs.Drift.MapRegularity.WickGraphWeight

/-!
# Position-independent Wick shapes for `DriftMapRegularity`

L2300 and L2343. A shape specifies a subset of contracted slots, a pairing
on that subset, and a bijection from the remaining slots to the external
directions. These are finite sets of occurrence indices.
-/

@[expose] public section

open Finset

namespace SigmaModel.DriftMapRegularity

open Bg Bg.WickPairings

noncomputable section

abbrev PairingChoices {J : Type*} [DecidableEq J] (U : Finset J)
    (allowed : Finpartition U → Prop) [DecidablePred allowed] :
    Finset (Finpartition U) :=
  @Finset.filter _ (fun p => IsPairing p ∧ allowed p) (Classical.decPred _) univ

abbrev FixedWickChoices {J : Type*} [DecidableEq J] {m : ℕ} (D U : Finset J)
    (allowed : Finpartition U → Prop) [DecidablePred allowed] :=
  ({ _h : Unit // D.card = m}) × PairingChoices U allowed × Equiv.Perm (Fin m)

def FixedWickChoices.legSlot {J : Type*} [DecidableEq J] {m : ℕ} {D U : Finset J}
    {allowed : Finpartition U → Prop} [DecidablePred allowed]
    (s : FixedWickChoices (m := m) D U allowed) (i : Fin m) : J :=
  let e : D ≃ Fin m :=
    (Fintype.equivFin D).trans (finCongr (by simpa using s.1.property))
  e.symm (s.2.2.symm i)

abbrev FixedWickChoices.Pairs {J : Type*} [DecidableEq J] {m : ℕ} {D U : Finset J}
    {allowed : Finpartition U → Prop} [DecidablePred allowed]
    (s : FixedWickChoices (m := m) D U allowed) :=
  s.2.1.val.parts

theorem FixedWickChoices.pair_card {J : Type*} [DecidableEq J] {m : ℕ} {D U : Finset J}
    {allowed : Finpartition U → Prop} [DecidablePred allowed]
    (s : FixedWickChoices (m := m) D U allowed) (p : s.Pairs) : p.val.card = 2 :=
  by
    classical
    have h := (@Finset.mem_filter _ (fun p => IsPairing p ∧ allowed p)
      (Classical.decPred _) univ s.2.1.val).mp s.2.1.property
    exact h.2.1 p.val p.property

def FixedWickChoices.endpoints {J : Type*} [LinearOrder J] {m : ℕ} {D U : Finset J}
    {allowed : Finpartition U → Prop} [DecidablePred allowed]
    (s : FixedWickChoices (m := m) D U allowed) (p : s.Pairs) : J × J :=
  let h : p.val.Nonempty := card_pos.mp (by rw [s.pair_card p]; decide)
  (p.val.min' h, p.val.max' h)

theorem FixedWickChoices.pair_weight {J K : Type*} [LinearOrder J] {m : ℕ}
    {D U : Finset J} {allowed : Finpartition U → Prop} [DecidablePred allowed]
    (s : FixedWickChoices (m := m) D U allowed) (C : Matrix K K ℝ) (f : J → K) :
    pairingWeight C f s.2.1.val =
      ∏ p : s.Pairs, C (f (s.endpoints p).1) (f (s.endpoints p).2) := by
  classical
  unfold pairingWeight
  rw [← prod_coe_sort]
  apply prod_congr rfl
  intro p _
  have h : p.val.Nonempty := card_pos.mp (by rw [s.pair_card p]; decide)
  change blockWeight C f p.val = C (f (p.val.min' h)) (f (p.val.max' h))
  simp only [blockWeight, dite_eq_left h]

theorem fixed_wick_shapes_sum {J K E : Type*} [LinearOrder J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} (D U : Finset J)
    (allowed : Finpartition U → Prop) [DecidablePred allowed]
    (C : Matrix K K ℝ) (f : J → K) (L : J → E →L[ℝ] ℝ) (w : Fin m → E) :
    (∑ π ∈ PairingChoices U allowed, pairingWeight C f π) * slotJet D L w =
      ∑ s : FixedWickChoices (m := m) D U allowed,
        (∏ i, L (s.legSlot i) (w i)) *
          ∏ p : s.Pairs, C (f (s.endpoints p).1) (f (s.endpoints p).2) := by
  classical
  by_cases h : D.card = m
  · rw [slotJet, dite_eq_left h, Fintype.sum_prod_type]
    let u : {h : Unit // D.card = m} := ⟨(), h⟩
    have he : (univ : Finset { _h : Unit // D.card = m}) = {u} :=
      eq_singleton_iff_unique_mem.mpr ⟨mem_univ u, fun a _ => Subsingleton.elim a u⟩
    rw [he, sum_singleton, Fintype.sum_prod_type, ← sum_coe_sort, sum_mul]
    apply sum_congr rfl
    intro π _
    rw [mul_sum]
    apply sum_congr rfl
    intro σ _
    rw [← FixedWickChoices.pair_weight (s := ⟨u, π, σ⟩), mul_comm]
    let e : D ≃ Fin m := (Fintype.equivFin D).trans (finCongr (by simpa using h))
    let f (i : Fin m) := L (e.symm (σ.symm i)) (w i)
    have he := Equiv.prod_comp σ f
    congr 1
    simpa only [f, Equiv.symm_apply_apply, FixedWickChoices.legSlot, e] using he
  · have : IsEmpty (FixedWickChoices (m := m) D U allowed) := ⟨fun s => h s.1.property⟩
    simp [slotJet, h]

end

end SigmaModel.DriftMapRegularity



