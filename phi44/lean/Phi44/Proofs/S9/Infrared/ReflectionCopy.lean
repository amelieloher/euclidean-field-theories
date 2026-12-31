module

public import Phi44.Proofs.S9.Infrared.ReflectionGeometry
import Mathlib.Tactic.Ring

/-! # Splitting the labels and copying a bond shift by reflection -/

public section

open scoped BigOperators

namespace Phi44.Proofs.Infrared

variable {N : ℕ} [NeZero N]

/-- The bonds contained in the given half of the cut torus. -/
@[expose] def interior (i : Fin 4) (a : ZMod N) (side : Bool)
    (b : Bond N) : Prop :=
  (inPositiveHalf i a b.1 ↔ side = true) ∧
    (inPositiveHalf i a (bondHead b) ↔ side = true)

/-- The bonds across either plane of the cut torus. -/
@[expose] def crossing (i : Fin 4) (a : ZMod N) (b : Bond N) : Prop :=
  ¬ (inPositiveHalf i a b.1 ↔ inPositiveHalf i a (bondHead b))

noncomputable instance (i : Fin 4) (a : ZMod N) (s : Bool) :
    DecidablePred (interior i a s) := fun _ => Classical.propDecidable _

noncomputable instance (i : Fin 4) (a : ZMod N) :
    DecidablePred (crossing i a) := fun _ => Classical.propDecidable _

theorem interior_reflectBond (i : Fin 4) (a : ZMod N) (hi : Even N)
    (s : Bool) (b : Bond N) :
    interior i a s (reflectBond i a b) ↔ interior i a (!s) b := by
  have h := reflectBond_endpoints i a b
  unfold interior
  by_cases hs : b.2 = i
  · rw [ite_eq_left hs] at h
    have hf := congrArg Prod.fst h
    have hs' := congrArg Prod.snd h
    dsimp only at hf hs'
    rw [hf, hs']
    simp only [inPositiveHalf_reflectSite i a hi]
    cases s <;> simp <;> tauto
  · rw [ite_eq_right hs] at h
    have hf := congrArg Prod.fst h
    have hs' := congrArg Prod.snd h
    dsimp only at hf hs'
    rw [hf, hs']
    simp only [inPositiveHalf_reflectSite i a hi]
    cases s <;> simp

/-- Copy the shifts from one half to the other and set crossing shifts to zero. -/
@[expose] noncomputable def copyShift (i : Fin 4) (a : ZMod N) (s : Bool)
    (h : Bond N → ℝ) (b : Bond N) : ℝ :=
  if interior i a s b then h b
  else if interior i a (!s) b then reflectSign i b * h (reflectBond i a b)
  else 0

omit [NeZero N] in
theorem copyShift_of_interior (i : Fin 4) (a : ZMod N) (s : Bool)
    (h : Bond N → ℝ) {b : Bond N} (hb : interior i a s b) :
    copyShift i a s h b = h b := ite_eq_left hb

omit [NeZero N] in
private theorem not_interior_other (i : Fin 4) (a : ZMod N) (s : Bool)
    {b : Bond N} (h : interior i a (!s) b) : ¬ interior i a s b := by
  intro h'
  have hf := h'.1.symm.trans h.1
  cases s <;> simp at hf

omit [NeZero N] in
theorem copyShift_of_other (i : Fin 4) (a : ZMod N) (s : Bool)
    (h : Bond N → ℝ) {b : Bond N} (hb : interior i a (!s) b) :
    copyShift i a s h b = reflectSign i b * h (reflectBond i a b) := by
  unfold copyShift
  rw [ite_eq_right (not_interior_other i a s hb), ite_eq_left hb]

omit [NeZero N] in
theorem copyShift_of_crossing (i : Fin 4) (a : ZMod N) (s : Bool)
    (h : Bond N → ℝ) {b : Bond N} (hb : crossing i a b) :
    copyShift i a s h b = 0 := by
  have hn (t : Bool) : ¬ interior i a t b := fun h' => hb (h'.1.trans h'.2.symm)
  unfold copyShift
  rw [ite_eq_right (hn s), ite_eq_right (hn (!s))]

theorem sum_bonds_by_cut (i : Fin 4) (a : ZMod N) {M : Type*} [AddCommMonoid M]
    (f : Bond N → M) :
    (∑ b, f b) =
      (∑ b : {b // interior i a true b}, f b.val) +
      (∑ b : {b // interior i a false b}, f b.val) +
      ∑ b : {b // crossing i a b}, f b.val := by
  classical
  have hs (p : Bond N → Prop) [DecidablePred p] [Fintype (Subtype p)] :
      (∑ b : Subtype p, f b.val) = ∑ b ∈ Finset.univ.filter p, f b :=
    (Finset.sum_subtype _ (by simp) f).symm
  rw [hs (interior i a true), hs (interior i a false), hs (crossing i a)]
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hx : inPositiveHalf i a b.1 <;> by_cases hy : inPositiveHalf i a (bondHead b) <;>
    simp [interior, crossing, hx, hy]

/-- Reflection identifies the two interior label types, preserving multiplicity. -/
@[expose] noncomputable def reflectInterior (i : Fin 4) (a : ZMod N) (hi : Even N) :
    {b : Bond N // interior i a true b} ≃
      {b : Bond N // interior i a false b} where
  toFun b := ⟨reflectBond i a b, (interior_reflectBond i a hi false b).2 b.property⟩
  invFun b := ⟨reflectBond i a b, (interior_reflectBond i a hi true b).2 b.property⟩
  left_inv b := Subtype.ext (reflectBond_involutive i a b)
  right_inv b := Subtype.ext (reflectBond_involutive i a b)

private noncomputable def nonzeroIndicator (x : ℝ) : ℕ := if x ≠ 0 then 1 else 0

private theorem support_card_eq_sum (h : Bond N → ℝ) :
    (Finset.univ.filter fun b => h b ≠ 0).card = ∑ b, nonzeroIndicator (h b) := by
  classical
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rfl

omit [NeZero N] in
private theorem nonzeroIndicator_reflect (i : Fin 4) (b : Bond N) (r : ℝ) :
    nonzeroIndicator (reflectSign i b * r) = nonzeroIndicator r := by
  simp [nonzeroIndicator, reflectSign_ne_zero]

/-- Erasing a nonzero crossing shift and copying the smaller half reduces the support. -/
theorem exists_copyShift_support_lt (i : Fin 4) (a : ZMod N) (hi : Even N)
    (h : Bond N → ℝ) {b : Bond N} (hb : crossing i a b) (hn : h b ≠ 0) :
    ∃ s : Bool, (Finset.univ.filter fun e => copyShift i a s h e ≠ 0).card <
      (Finset.univ.filter fun e => h e ≠ 0).card := by
  classical
  let U : ℕ := ∑ e : {e // interior i a true e}, nonzeroIndicator (h e.val)
  let V : ℕ := ∑ e : {e // interior i a false e}, nonzeroIndicator (h e.val)
  let C : ℕ := ∑ e : {e // crossing i a e}, nonzeroIndicator (h e.val)
  have hC : 1 ≤ C := by
    have he : nonzeroIndicator (h b) = 1 := ite_eq_left hn
    rw [← he]
    exact Finset.single_le_sum (f := fun e : {e // crossing i a e} => nonzeroIndicator (h e.val))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨b, hb⟩)
  have hs : (Finset.univ.filter fun b => h b ≠ 0).card = U + V + C := by
    rw [support_card_eq_sum, sum_bonds_by_cut i a]
  let e := reflectInterior i a hi
  have ht : (Finset.univ.filter fun b => copyShift i a true h b ≠ 0).card = U + U := by
    rw [support_card_eq_sum, sum_bonds_by_cut i a]
    have he₁ (b : {b // interior i a true b}) : copyShift i a true h b.val = h b.val :=
      copyShift_of_interior i a true h b.property
    have he₂ (b : {b // interior i a false b}) :
        copyShift i a true h b.val = reflectSign i b.val * h (e.symm b).val :=
      copyShift_of_other i a true h b.property
    have he₃ (b : {b // crossing i a b}) : copyShift i a true h b.val = 0 :=
      copyShift_of_crossing i a true h b.property
    have hzero : nonzeroIndicator 0 = 0 := ite_eq_right (not_not_intro rfl)
    simp only [he₁, he₂, he₃, nonzeroIndicator_reflect, hzero, Finset.sum_const_zero, add_zero]
    rw [e.symm.sum_comp (fun b => nonzeroIndicator (h b.val))]
  have hf : (Finset.univ.filter fun b => copyShift i a false h b ≠ 0).card = V + V := by
    rw [support_card_eq_sum, sum_bonds_by_cut i a]
    have he₁ (b : {b // interior i a false b}) : copyShift i a false h b.val = h b.val :=
      copyShift_of_interior i a false h b.property
    have he₂ (b : {b // interior i a true b}) :
        copyShift i a false h b.val = reflectSign i b.val * h (e b).val :=
      copyShift_of_other i a false h b.property
    have he₃ (b : {b // crossing i a b}) : copyShift i a false h b.val = 0 :=
      copyShift_of_crossing i a false h b.property
    have hzero : nonzeroIndicator 0 = 0 := ite_eq_right (not_not_intro rfl)
    simp only [he₁, he₂, he₃, nonzeroIndicator_reflect, hzero, Finset.sum_const_zero, add_zero]
    rw [e.sum_comp (fun b => nonzeroIndicator (h b.val))]
  by_cases huv : U ≤ V
  · exact ⟨true, by rw [ht, hs]; omega⟩
  · exact ⟨false, by rw [hf, hs]; omega⟩

end Phi44.Proofs.Infrared
