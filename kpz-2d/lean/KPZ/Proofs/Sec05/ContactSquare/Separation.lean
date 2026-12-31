module

public import KPZ.Proofs.Sec05.ContactSquare.Coordinates
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Common.Lattice

/-!
# Separated centers in the contact cylinder

The distance between positions in different groups exceeds the interaction
cutoff throughout the cylinder, as used in Step 2 of the proof of Proposition 5.13.
-/

open Metric
open scoped ENNReal

namespace KPZ.ContactSquare

public theorem torusNorm_eq_norm_of_short {l : ℝ≥0∞} {z : Plane}
    (hz : 2 * ‖z‖ ≤ l.toReal) : torusNorm l z = ‖z‖ := by
  apply le_antisymm
  · simpa only [torusNorm, dist_zero_right] using
      (Metric.infDist_le_dist_of_mem (x := z) (WeightAux.zero_mem_lattice l))
  · by_contra! hh
    obtain ⟨b, hb, hd⟩ := (Metric.infDist_lt_iff ⟨0, WeightAux.zero_mem_lattice l⟩).mp hh
    by_cases h : b = 0
    · simp [h] at hd
    · have hbn := KPZ.lattice_norm_le_of_ne_zero hb h
      rw [dist_eq_norm] at hd
      have H := norm_sub_le z (z - b)
      rw [sub_sub_cancel] at H
      linarith

/-- The center index of a particle is shared by the two members of each contact. -/
@[expose] public def contactCenterIndex {m n : ℕ} (e : ContactLabels m ≃ Fin n) (i : Fin n) :
    Fin (2 + m) :=
  match e.symm i with
  | .inl j => Fin.castAdd m j
  | .inr (.inl j) => Fin.castAdd m j
  | .inr (.inr j) => Fin.natAdd 2 j

public theorem positions_close_to_center {m n : ℕ} (e : ContactLabels m ≃ Fin n)
    (y : Fin (2 + m) → Plane) (z : Fin 2 → Plane) {r : ℝ}
    (hz : ∀ j, ‖z j‖ < r) (i : Fin n) :
    ‖contactPositions e y z i - y (contactCenterIndex e i)‖ ≤ r / 2 := by
  obtain ⟨a, rfl⟩ := e.surjective i
  have hs (j : Fin 2) : ‖(1 / 2 : ℝ) • z j‖ ≤ r / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [hz j]
  have hr : 0 ≤ r / 2 := by linarith [norm_nonneg (z 0), hz 0]
  cases a with
  | inl j =>
    simp only [contactPositions, contactCenterIndex, Equiv.symm_apply_apply, add_sub_cancel_left]
    exact hs j
  | inr a =>
    cases a with
    | inl j =>
      simp only [contactPositions, contactCenterIndex, Equiv.symm_apply_apply, sub_sub_cancel_left,
        norm_neg]
      exact hs j
    | inr j =>
      simpa only [contactPositions, contactCenterIndex, Equiv.symm_apply_apply, sub_self,
        norm_zero] using hr

public theorem centers_distinct_of_other {m n : ℕ} (e : ContactLabels m ≃ Fin n)
    (he : ∀ j : Fin 2, e (.inl j) < e (.inr (.inl j))) {i j : Fin n} (hij : i < j)
    (h₀ : (i, j) ≠ (e (.inl 0), e (.inr (.inl 0))))
    (h₁ : (i, j) ≠ (e (.inl 1), e (.inr (.inl 1)))) :
    contactCenterIndex e i ≠ contactCenterIndex e j := by
  obtain ⟨a, rfl⟩ := e.surjective i
  obtain ⟨b, rfl⟩ := e.surjective j
  intro hh
  have hs (j : Fin 2) (k : Fin m) : Fin.castAdd m j ≠ Fin.natAdd 2 k := by
    intro h
    have H := congrArg Fin.val h
    have := j.isLt
    simp only [Fin.val_castAdd, Fin.val_natAdd] at H
    omega
  -- Same group forces the two members of a prescribed contact.
  rcases a with a | (a | a) <;> rcases b with b | (b | b) <;>
    simp only [contactCenterIndex, Equiv.symm_apply_apply] at hh
  · have := Fin.castAdd_injective 2 m hh
    subst b
    exact (lt_irrefl _ hij)
  · have := Fin.castAdd_injective 2 m hh
    subst b
    fin_cases a
    · exact h₀ rfl
    · exact h₁ rfl
  · exact hs a b hh
  · have := Fin.castAdd_injective 2 m hh
    subst b
    exact (not_lt_of_ge (he a).le hij)
  · have := Fin.castAdd_injective 2 m hh
    subst b
    exact lt_irrefl _ hij
  · exact hs a b hh
  · exact hs b a hh.symm
  · exact hs b a hh.symm
  · have := Fin.natAdd_injective m 2 hh
    subst b
    exact lt_irrefl _ hij

public theorem contact_cylinder_separated {m n : ℕ} (e : ContactLabels m ≃ Fin n)
    (he : ∀ j : Fin 2, e (.inl j) < e (.inr (.inl j))) (l : ℝ≥0∞)
    {r : ℝ} (hr : 0 < r) {y₀ y : Fin (2 + m) → Plane} {z : Fin 2 → Plane}
    (hy : ∀ i, ‖y i - y₀ i‖ < r) (hz : ∀ j, ‖z j‖ < r)
    (hsep : ∀ i j, i ≠ j → 10 * r < torusNorm l (y₀ i - y₀ j))
    {i j : Fin n} (hij : i < j)
    (h₀ : (i, j) ≠ (e (.inl 0), e (.inr (.inl 0))))
    (h₁ : (i, j) ≠ (e (.inl 1), e (.inr (.inl 1)))) :
    r < torusNorm l (contactPositions e y z i - contactPositions e y z j) := by
  let g := contactCenterIndex e
  let X := contactPositions e y z
  have H (a : Fin n) : ‖X a - y₀ (g a)‖ ≤ 3 * r / 2 := by
    rw [← sub_add_sub_cancel (X a) (y (g a)) (y₀ (g a))]
    have h := norm_add_le (X a - y (g a)) (y (g a) - y₀ (g a))
    have h' := positions_close_to_center e y z hz a
    linarith [hy (g a)]
  have hdist : dist (y₀ (g i) - y₀ (g j)) (X i - X j) ≤ 3 * r := by
    rw [dist_eq_norm, sub_sub_sub_comm]
    have h := norm_sub_le (y₀ (g i) - X i) (y₀ (g j) - X j)
    rw [norm_sub_rev (y₀ (g i)), norm_sub_rev (y₀ (g j))] at h
    linarith [H i, H j]
  have h := Metric.infDist_le_infDist_add_dist (s := lattice l)
    (x := y₀ (g i) - y₀ (g j)) (y := X i - X j)
  exact (show r < torusNorm l (X i - X j) from by
    change torusNorm l (y₀ (g i) - y₀ (g j)) ≤ torusNorm l (X i - X j) +
      dist (y₀ (g i) - y₀ (g j)) (X i - X j) at h
    linarith [hsep (g i) (g j) (centers_distinct_of_other e he hij h₀ h₁)])

/-- The shift from a center is independent of the center configuration. -/
public theorem contactPositions_eq_center_add {m n : ℕ} (e : ContactLabels m ≃ Fin n)
    (y : Fin (2 + m) → Plane) (z : Fin 2 → Plane) (i : Fin n) :
    contactPositions e y z i = y (contactCenterIndex e i) + contactPositions e 0 z i := by
  obtain ⟨i, rfl⟩ := e.surjective i
  rcases i with j | (j | j) <;>
    simp only [contactPositions, contactCenterIndex, Equiv.symm_apply_apply, Pi.zero_apply,
      zero_add, sub_eq_add_neg, add_zero]

end KPZ.ContactSquare
