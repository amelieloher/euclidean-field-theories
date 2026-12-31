module

public import SigmaModel.Proofs.Gap.VertexGeometry.Axis
public import SigmaModel.Proofs.Gap.VertexGeometry.CyclicRectangle
public import SigmaModel.Defs.Gap.Last

/-!
# The incident faces for GapVertexGeometry and GapOutputInterior, P2:L6187, L6227–6229

The union of the four closed faces is a cyclic rectangle. Its interior uses two
half-open owners per axis, and each outer endpoint is a mesh vertex on that axis.
-/

public section

namespace SigmaModel.GapVertexGeometry

open Cal Compact

variable {K R : ℕ}

abbrev axisStart (K R : ℕ) (c : ZMod (R / K)) : ZMod R := terminalStart K R c.val
abbrev axisLength (K R : ℕ) (c : ZMod (R / K)) : ℕ := axisWidth K R c.val
abbrev pairLength (K R : ℕ) (c : ZMod (R / K)) : ℕ :=
  axisLength K R (c - 1) + axisLength K R c

private theorem pred_start [NeZero (R / K)] (hW : 2 ≤ R / K) (c : ZMod (R / K)) :
    axisStart K R (c - 1) + (axisLength K R (c - 1) : ZMod R) = axisStart K R c := by
  simpa only [sub_add_cancel] using axis_start_succ hW (c - 1)

private theorem axis_pair_eq [NeZero (R / K)] (hW : 2 ≤ R / K) (c : ZMod (R / K)) :
    cyclicInterval (axisStart K R (c - 1)) (axisLength K R (c - 1)) ∪
      cyclicInterval (axisStart K R c) (axisLength K R c) =
    cyclicInterval (axisStart K R (c - 1)) (pairLength K R c) := by
  ext x
  simp only [Finset.mem_union, mem_cyclicInterval, pairLength]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, by omega, rfl⟩
    · refine ⟨axisLength K R (c - 1) + i, by omega, ?_⟩
      rw [Nat.cast_add, ← add_assoc, pred_start hW]
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i ≤ axisLength K R (c - 1)
    · exact Or.inl ⟨i, h, rfl⟩
    · refine Or.inr ⟨i - axisLength K R (c - 1), by omega, ?_⟩
      rw [← pred_start hW, add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (by omega)]

private theorem face_eq (y : Site (R / K) (R / K)) :
    faceSites (R := R) (K := K) y =
      cyclicInterval (axisStart K R y.1) (axisLength K R y.1) ×ˢ
      cyclicInterval (axisStart K R y.2) (axisLength K R y.2) := by
  ext x
  simp only [faceSites, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_product,
    mem_cyclicInterval]
  constructor
  · rintro ⟨⟨i,j⟩, rfl⟩
    exact ⟨⟨i.val, by simpa [sideLen] using Nat.le_of_lt_succ i.isLt, rfl⟩,
      ⟨j.val, by simpa [sideLen] using Nat.le_of_lt_succ j.isLt, rfl⟩⟩
  · rintro ⟨⟨i, hi, e₁⟩, ⟨j, hj, e₂⟩⟩
    refine ⟨(⟨i, by simpa [sideLen] using Nat.lt_succ_of_le hi⟩,
      ⟨j, by simpa [sideLen] using Nat.lt_succ_of_le hj⟩), Prod.ext e₁ e₂⟩

theorem incident_eq_rectangle [NeZero (R / K)] (hW : 2 ≤ R / K)
    (z : Site (R / K) (R / K)) :
    incident (R := R) (K := K) z =
      cyclicInterval (axisStart K R (z.1 - 1)) (pairLength K R z.1) ×ˢ
      cyclicInterval (axisStart K R (z.2 - 1)) (pairLength K R z.2) := by
  rw [← axis_pair_eq hW, ← axis_pair_eq hW]
  ext x
  simp only [incident, Finset.mem_union, face_eq, Finset.mem_product, Prod.fst_sub, Prod.snd_sub]
  simp only [show (step (R / K) (R / K) 0).1 = 1 from rfl,
    show (step (R / K) (R / K) 0).2 = 0 from rfl,
    show (step (R / K) (R / K) 1).1 = 0 from rfl,
    show (step (R / K) (R / K) 1).2 = 1 from rfl, sub_zero]
  tauto

theorem mem_incident_interior [NeZero R] [NeZero (R / K)] (hK : 2 ≤ K) (hW : 3 ≤ R / K)
    {x : Site R R} {z : Site (R / K) (R / K)} :
    x ∈ Gap.incidentInterior (K := K) z ↔
      (0 < (x.1 - axisStart K R (z.1 - 1)).val ∧
        (x.1 - axisStart K R (z.1 - 1)).val < pairLength K R z.1) ∧
      (0 < (x.2 - axisStart K R (z.2 - 1)).val ∧
        (x.2 - axisStart K R (z.2 - 1)).val < pairLength K R z.2) := by
  rw [Gap.incidentInterior, incident_eq_rectangle (by omega : 2 ≤ R / K)]
  exact mem_cyclicRectangle_interior (axis_pair_length hK hW _) (axis_pair_length hK hW _)

theorem owner_of_axis_interior [NeZero R] [NeZero (R / K)] (hK : 0 < K) (hW : 2 ≤ R / K)
    (c : ZMod (R / K)) {x : ZMod R}
    (hx : (x - axisStart K R (c - 1)).val < pairLength K R c) :
    axisOwner K R x = c - 1 ∨ axisOwner K R x = c := by
  set i := (x - axisStart K R (c - 1)).val
  have he : x = axisStart K R (c - 1) + (i : ZMod R) := by simp [i]
  by_cases h : i < axisLength K R (c - 1)
  · exact Or.inl (he ▸ (axis_owner_slot hK (c - 1) h).1)
  · have hi : i - axisLength K R (c - 1) < axisLength K R c := by
      change i < axisLength K R (c - 1) + axisLength K R c at hx
      omega
    have he' : x = axisStart K R c + ((i - axisLength K R (c - 1) : ℕ) : ZMod R) := by
      rw [he, ← pred_start hW c, add_assoc]
      congr 1
      rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
    exact Or.inr (he' ▸ (axis_owner_slot hK c hi).1)

/-- At either outer endpoint the owner's local coordinate is zero. -/
theorem owner_of_axis_endpoint [NeZero R] [NeZero (R / K)] (hK : 0 < K) (hW : 2 ≤ R / K)
    (c : ZMod (R / K)) {x : ZMod R}
    (hx : (x - axisStart K R (c - 1)).val = 0 ∨
      (x - axisStart K R (c - 1)).val = pairLength K R c) :
    (axisOwner K R x = c - 1 ∨ axisOwner K R x = c + 1) ∧ axisOffset K R x = 0 := by
  set i := (x - axisStart K R (c - 1)).val
  have he : x = axisStart K R (c - 1) + (i : ZMod R) := by simp [i]
  have atStart (d : ZMod (R / K)) (hd : x = axisStart K R d) :
      axisOwner K R x = d ∧ axisOffset K R x = 0 := by
    have h := (axis_width (R := R) hK d.val).1
    rw [hd]
    simpa using axis_owner_slot hK d (i := 0) (by omega)
  rcases hx with hx | hx
  · have h := atStart (c - 1) (by simpa [hx] using he)
    exact ⟨Or.inl h.1, h.2⟩
  · have he' : x = axisStart K R (c + 1) := by
      rw [he, hx, pairLength, Nat.cast_add, ← add_assoc, pred_start hW, axis_start_succ hW]
    have h := atStart (c + 1) he'
    exact ⟨Or.inr h.1, h.2⟩

/-- A vertex of the owner face has the site in its incident rectangle. -/
theorem mem_axis_pair_of_owner [NeZero R] [NeZero (R / K)] (hK : 0 < K) (hW : 2 ≤ R / K)
    (c : ZMod (R / K)) (x : ZMod R)
    (h : axisOwner K R x = c - 1 ∨ axisOwner K R x = c) :
    x ∈ cyclicInterval (axisStart K R (c - 1)) (pairLength K R c) := by
  rw [← axis_pair_eq hW]
  have hs := axis_slot hK x
  rcases h with h | h
  · rw [h] at hs
    exact Finset.mem_union_left _ (mem_cyclicInterval.2 ⟨_, hs.1.le, hs.2.symm⟩)
  · rw [h] at hs
    exact Finset.mem_union_right _ (mem_cyclicInterval.2 ⟨_, hs.1.le, hs.2.symm⟩)

theorem axis_dist_to_vertex [NeZero R] [NeZero (R / K)] (hK : 0 < K) (hW : 2 ≤ R / K)
    (c : ZMod (R / K)) {x : ZMod R}
    (hx : x ∈ cyclicInterval (axisStart K R (c - 1)) (pairLength K R c)) :
    (x - axisStart K R c).valMinAbs.natAbs ≤ 2 * K := by
  obtain ⟨i, hi, rfl⟩ := mem_cyclicInterval.1 hx
  have hl := (axis_width (R := R) hK (c - 1).val).2
  have hr := (axis_width (R := R) hK c.val).2
  have he : axisStart K R (c - 1) + (i : ZMod R) - axisStart K R c =
      (((i : ℤ) - (axisLength K R (c - 1) : ℤ) : ℤ) : ZMod R) := by
    rw [← pred_start hW c, add_sub_add_left_eq_sub]
    push_cast
    rfl
  rw [he]
  apply (FineMatch.natAbs_valMinAbs_intCast_le _).trans
  change i ≤ axisLength K R (c - 1) + axisLength K R c at hi
  change axisLength K R (c - 1) < 2 * K at hl
  change axisLength K R c < 2 * K at hr
  omega
