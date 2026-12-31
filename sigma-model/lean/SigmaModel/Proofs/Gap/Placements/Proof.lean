module

public import SigmaModel.Statements.Gap.BisectParts
public import SigmaModel.Proofs.Gap.Placements.Arcs
public import Mathlib.Data.Nat.Sqrt

/-!
# `GapPlacements`: many legal splits of a rectangle with disjoint overlaps, P2:L6155–6157

Let `N` be the longest side and `b` the least integer with `N ≤ b²`. On an interval the overlaps
start at `N/3 + i*b` and stay in the middle third. On a full circle the two overlaps start at `i*b`
and `i*b + N/2`, and stay in the first and the second half. In both cases there are about `√N/3`
placements, and each free part is a slice of the rectangle of length at most `4N/5`.
-/

public section

namespace SigmaModel

open Gap

namespace GapPlacements

/-- What one split at depth `k` with overlap `b` has to satisfy. -/
private def Good {w : ℕ} (D : Rectangle w) (axis : Bool) (k b : ℕ) : Prop :=
  D.legalSplit axis k b ∧
    (let P := (D.ends axis k b).1
     let Q := (D.ends axis k b).2
     P ⊆ D.sites ∧ Q ⊆ D.sites ∧ Disjoint P Q ∧
     ∀ S, S = P ∨ S = Q → ∃ D' : Rectangle w, D'.allowed ∧ D'.sites = D.sites \ S ∧
       5*D'.axisLength axis ≤ 4*D.longest ∧
       D'.axisLength (!axis) = D.axisLength (!axis))

variable {w : ℕ} {D : Rectangle w} {axis : Bool}

private lemma sdiff_eq {α : Type*} [DecidableEq α] {X S T : Finset α} (h : X = S ∪ T)
    (hd : Disjoint S T) : X \ S = T := by
  rw [h, Finset.union_sdiff_cancel_left hd]

/-- The complement of an end which is a slice of length at most `4N/5` is allowed. -/
private lemma free_part (hD : D.allowed) {S : Finset (Site w w)} {j len : ℕ} (h0 : 0 < len)
    (h5 : 5*len ≤ 4*D.longest)
    (h : D.sites \ S = (D.slice axis j len).sites) :
    ∃ D' : Rectangle w, D'.allowed ∧ D'.sites = D.sites \ S ∧
      5*D'.axisLength axis ≤ 4*D.longest ∧ D'.axisLength (!axis) = D.axisLength (!axis) := by
  obtain ⟨⟨hw0, hh0, hlong⟩, hw, hh⟩ := hD
  refine ⟨D.slice axis j len, ?_, h.symm, ?_, ?_⟩
  · have hlen : 5*len ≤ 4*w := h5.trans (Nat.mul_le_mul_left 4 hlong)
    have hlenw : len ≤ w := by omega
    unfold Rectangle.longest at hlong
    cases axis
    · exact ⟨⟨hw0, h0, max_le (le_trans (le_max_left _ _) hlong) hlenw⟩, hw, .inr hlen⟩
    · exact ⟨⟨h0, hh0, max_le hlenw (le_trans (le_max_right _ _) hlong)⟩, .inr hlen, hh⟩
  · cases axis <;> exact h5
  · cases axis <;> rfl

/-- One split of a side which is not the full circle. -/
private lemma interval_split (hD : D.allowed) (hax : D.axisLength axis = D.longest)
    (hw : D.axisLength axis ≠ w) {k b : ℕ} (hN : 100 ≤ D.longest) (hb : 1 ≤ b)
    (hbN : b < D.longest/2) (hk : D.longest/3 ≤ k) (hkb : k + b ≤ 2*D.longest/3) :
    Good D axis k b ∧
      D.sites \ ((D.ends axis k b).1 ∪ (D.ends axis k b).2) ⊆ band D axis (arc w k b) := by
  have hNw : D.longest ≤ w := hD.1.2.2
  have hends : D.ends axis k b = (band D axis (arc w 0 k),
      band D axis (arc w (k+b) (D.longest-k-b))) := by
    simp only [Rectangle.ends, ite_eq_right hw]
    rw [hax, sites_slice, sites_slice]
  have h1 : D.sites = band D axis (arc w 0 k) ∪ band D axis (arc w k (D.longest-k)) := by
    have h := arc_add w 0 k (D.longest-k)
    rw [zero_add, show k + (D.longest-k) = D.longest by omega] at h
    rw [sites_eq D axis, hax, h, band_union]
  have h2 : D.sites = band D axis (arc w (k+b) (D.longest-k-b)) ∪
      band D axis (arc w 0 (k+b)) := by
    have h := arc_add w 0 (k+b) (D.longest-k-b)
    rw [zero_add, show k + b + (D.longest-k-b) = D.longest by omega] at h
    rw [sites_eq D axis, hax, h, band_union, Finset.union_comm]
  have d1 : Disjoint (band D axis (arc w 0 k)) (band D axis (arc w k (D.longest-k))) :=
    band_disjoint D axis (arc_disjoint (by omega) (by omega))
  have d2 : Disjoint (band D axis (arc w (k+b) (D.longest-k-b)))
      (band D axis (arc w 0 (k+b))) :=
    band_disjoint D axis (arc_disjoint (j := 0) (by omega) (by omega)).symm
  have dPQ : Disjoint (band D axis (arc w 0 k))
      (band D axis (arc w (k+b) (D.longest-k-b))) :=
    band_disjoint D axis (arc_disjoint (by omega) (by omega))
  refine ⟨⟨⟨hD, hax, hb, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [hax]; exact hbN
  · rw [ite_eq_right hw, hax]; exact ⟨hk, hkb⟩
  · simp only [hends]
    refine ⟨h1 ▸ Finset.subset_union_left, h2 ▸ Finset.subset_union_left, dPQ, ?_⟩
    rintro S (rfl | rfl)
    · refine free_part (axis := axis) (j := k) (len := D.longest-k) hD (by omega) (by omega) ?_
      rw [sites_slice]; exact sdiff_eq h1 d1
    · refine free_part (axis := axis) (j := 0) (len := k+b) hD (by omega) (by omega) ?_
      rw [sites_slice]; exact sdiff_eq h2 d2
  · have h : arc w 0 D.longest =
        arc w 0 k ∪ arc w k b ∪ arc w (k+b) (D.longest-k-b) := by
      have h := arc_add w 0 (k+b) (D.longest-k-b)
      have h' := arc_add w 0 k b
      rw [zero_add, show k + b + (D.longest-k-b) = D.longest by omega] at h
      rw [zero_add] at h'
      rw [h, h']
    rw [hends, sites_eq D axis, hax, h, band_union, band_union]
    refine sdiff_le_iff.mpr fun x hx => ?_
    simp only [Finset.sup_eq_union, Finset.mem_union] at hx ⊢
    tauto

/-- One split of a side which is the full circle. -/
private lemma circle_split [NeZero w] (hD : D.allowed) (hax : D.axisLength axis = D.longest)
    (hw : D.axisLength axis = w) {k b : ℕ} (hN : 100 ≤ w) (hb : 1 ≤ b)
    (hbN : 10*b ≤ w + 10) (hk : k < w) :
    Good D axis k b ∧
      D.sites \ ((D.ends axis k b).1 ∪ (D.ends axis k b).2) ⊆
        band D axis (arc w k b ∪ arc w (k+w/2) b) := by
  have hNw : D.longest = w := hax.symm.trans hw
  have hends : D.ends axis k b = (band D axis (arc w (k+b) (w/2-b)),
      band D axis (arc w (k+w/2+b) (w-w/2-b))) := by
    simp only [Rectangle.ends, ite_eq_left hw]
    rw [hw, sites_slice, sites_slice]
  have hall : ∀ j, D.sites = band D axis (arc w j w) := fun j => by
    rw [sites_eq D axis, hw, arc_full, arc_full]
  -- the complement of the first end
  have a1 : arc w (k+b) w = arc w (k+b) (w/2-b) ∪ arc w (k+w/2) (w-w/2+b) := by
    have h := arc_add w (k+b) (w/2-b) (w-w/2+b)
    rwa [show w/2-b + (w-w/2+b) = w by omega, show k+b + (w/2-b) = k+w/2 by omega] at h
  -- the complement of the second end
  have a2 : arc w (k+w/2+b) w = arc w (k+w/2+b) (w-w/2-b) ∪ arc w k (w/2+b) := by
    have h := arc_add w (k+w/2+b) (w-w/2-b) (w/2+b)
    rwa [show w-w/2-b + (w/2+b) = w by omega,
      show k+w/2+b + (w-w/2-b) = k+w by omega, arc_period] at h
  have h1 : D.sites = band D axis (arc w (k+b) (w/2-b)) ∪
      band D axis (arc w (k+w/2) (w-w/2+b)) := by
    rw [hall (k+b), a1, band_union]
  have h2 : D.sites = band D axis (arc w (k+w/2+b) (w-w/2-b)) ∪
      band D axis (arc w k (w/2+b)) := by
    rw [hall (k+w/2+b), a2, band_union]
  have d1 : Disjoint (band D axis (arc w (k+b) (w/2-b)))
      (band D axis (arc w (k+w/2) (w-w/2+b))) :=
    band_disjoint D axis (arc_disjoint (by omega) (by omega))
  have d2 : Disjoint (band D axis (arc w (k+w/2+b) (w-w/2-b)))
      (band D axis (arc w k (w/2+b))) :=
    band_disjoint D axis (arc_disjoint (j := k) (by omega) (by omega)).symm
  have dPQ : Disjoint (band D axis (arc w (k+b) (w/2-b)))
      (band D axis (arc w (k+w/2+b) (w-w/2-b))) :=
    band_disjoint D axis (arc_disjoint (by omega) (by omega))
  refine ⟨⟨⟨hD, hax, hb, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [hw]; omega
  · rw [ite_eq_left hw, hw]; exact hk
  · simp only [hends]
    refine ⟨h1 ▸ Finset.subset_union_left, h2 ▸ Finset.subset_union_left, dPQ, ?_⟩
    rintro S (rfl | rfl)
    · refine free_part (axis := axis) (j := k+w/2) (len := w-w/2+b) hD (by omega) (by omega) ?_
      rw [sites_slice]; exact sdiff_eq h1 d1
    · refine free_part (axis := axis) (j := k) (len := w/2+b) hD (by omega) (by omega) ?_
      rw [sites_slice]; exact sdiff_eq h2 d2
  · have h : arc w k w = arc w k b ∪ arc w (k+b) (w/2-b) ∪ arc w (k+w/2) b ∪
        arc w (k+w/2+b) (w-w/2-b) := by
      have e1 := arc_add w k b (w-b)
      have e2 := arc_add w (k+b) (w/2-b) (w-w/2)
      have e3 := arc_add w (k+w/2) b (w-w/2-b)
      rw [show b + (w-b) = w by omega] at e1
      rw [show w/2-b + (w-w/2) = w-b by omega, show k+b + (w/2-b) = k+w/2 by omega] at e2
      rw [show b + (w-w/2-b) = w-w/2 by omega] at e3
      rw [e1, e2, e3]
      simp only [Finset.union_assoc]
    rw [hends, hall k, h]
    simp only [band_union]
    refine sdiff_le_iff.mpr fun x hx => ?_
    simp only [Finset.sup_eq_union, Finset.mem_union] at hx ⊢
    tauto

/-- The least `b` with `N ≤ b²`, and its size compared with `N`. -/
private lemma side_bounds {N : ℕ} (hN : 100 ≤ N) :
    ∃ b : ℕ, N ≤ b*b ∧ (b-1)*(b-1) < N ∧ 2 ≤ b ∧ 10*b ≤ N + 10 ∧ b*b ≤ 4*N := by
  refine ⟨Nat.sqrt (N-1) + 1, ?_⟩
  have h1 := Nat.sqrt_le (N-1)
  have h2 := Nat.lt_succ_sqrt (N-1)
  have h9 : 9 ≤ Nat.sqrt (N-1) := Nat.le_sqrt.mpr (by omega)
  simp only [Nat.succ_eq_add_one] at h2
  generalize Nat.sqrt (N-1) = s at *
  have h10 : 10*s ≤ N := by
    rcases Nat.lt_or_ge s 10 with h | h
    · omega
    · have := Nat.mul_le_mul_right s h
      omega
  refine ⟨by omega, ?_, by omega, by omega, ?_⟩
  · rw [Nat.add_sub_cancel]; omega
  · have h4 : (s+1)*(s+1) = s*s + 2*s + 1 := by ring
    have h5 : 2*s ≤ s*s := Nat.mul_le_mul_right s (by omega)
    omega

/-- Enough placements: `N ≤ 576 m²`. -/
private lemma count_bound {N b m : ℕ} (hN : 0 < N) (hb : b*b ≤ 4*N) (h : N ≤ 12*(m*b)) :
    N ≤ 576*(m*m) := by
  have h1 : N*N ≤ (576*(m*m))*N := by
    calc N*N ≤ (12*(m*b))*(12*(m*b)) := Nat.mul_le_mul h h
      _ = (144*(m*m))*(b*b) := by ring
      _ ≤ (144*(m*m))*(4*N) := Nat.mul_le_mul_left _ hb
      _ = (576*(m*m))*N := by ring
  exact Nat.le_of_mul_le_mul_right h1 hN

/-- `L / b` blocks of length `b` fill at least half of a length `L ≥ b`. -/
private lemma blocks {L b : ℕ} (hb : 0 < b) (h : b ≤ L) :
    1 ≤ L/b ∧ L/b*b ≤ L ∧ L ≤ 2*(L/b*b) := by
  have h1 : 1 ≤ L/b := (Nat.one_le_div_iff hb).mpr h
  have h2 : L/b*b ≤ L := Nat.div_mul_le_self _ _
  have h3 := Nat.lt_div_mul_add (a := L) hb
  have h4 : b ≤ L/b*b := Nat.le_mul_of_pos_left b h1
  exact ⟨h1, h2, by omega⟩

private lemma step_le {i i' b : ℕ} (h : i < i') : i*b + b ≤ i'*b := by
  have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt h)
  rwa [Nat.succ_mul] at this

end GapPlacements

open GapPlacements in
theorem GapPlacements.proof : GapPlacements.Stmt := by
  refine ⟨100, 576, by norm_num, by norm_num, fun w _ _ D axis hD hax hN => ?_⟩
  have hNw : D.longest ≤ w := hD.1.2.2
  obtain ⟨b, hb1, hb2, hb, hbN, hb4⟩ := side_bounds hN
  by_cases hw : D.axisLength axis = w
  · have hNeq : D.longest = w := hax.symm.trans hw
    obtain ⟨hm, hmb, hmb'⟩ := blocks (L := w/2) (b := b) (by omega) (by omega)
    set m := w/2/b
    have hin : ∀ i < m, i*b + b ≤ w/2 := fun i hi => (step_le hi).trans hmb
    have split := fun i (hi : i < m) =>
      circle_split (k := i*b) (b := b) hD hax hw (by omega) (by omega) (by omega)
        (by have := hin i hi; omega)
    refine ⟨b, m, fun i => i*b, hb1, hb2, hm,
      count_bound (by omega) hb4 (by omega), fun i hi => (split i hi).1, ?_⟩
    intro i hi i' hi' hne
    refine Disjoint.mono (split i hi).2 (split i' hi').2 (band_disjoint D axis ?_)
    have h1 := hin i hi
    have h2 := hin i' hi'
    -- the two first overlaps, in the first half
    have A : Disjoint (arc w (i*b) b) (arc w (i'*b) b) := by
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := step_le (b := b) h
        exact arc_disjoint (by omega) (by omega)
      · have := step_le (b := b) h
        exact (arc_disjoint (by omega) (by omega)).symm
    -- the two second overlaps, in the second half
    have B : Disjoint (arc w (i*b + w/2) b) (arc w (i'*b + w/2) b) := by
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := step_le (b := b) h
        exact arc_disjoint (by omega) (by omega)
      · have := step_le (b := b) h
        exact (arc_disjoint (by omega) (by omega)).symm
    have C : Disjoint (arc w (i*b) b) (arc w (i'*b + w/2) b) :=
      arc_disjoint (by omega) (by omega)
    have E : Disjoint (arc w (i'*b) b) (arc w (i*b + w/2) b) :=
      arc_disjoint (by omega) (by omega)
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨A, C⟩, E.symm, B⟩
  · obtain ⟨hm, hmb, hmb'⟩ :=
      blocks (L := 2*D.longest/3 - D.longest/3) (b := b) (by omega) (by omega)
    set m := (2*D.longest/3 - D.longest/3)/b
    have hin : ∀ i < m, D.longest/3 + i*b + b ≤ 2*D.longest/3 := fun i hi => by
      have := (step_le (b := b) hi).trans hmb
      omega
    have split := fun i (hi : i < m) =>
      interval_split (k := D.longest/3 + i*b) (b := b) hD hax hw hN (by omega) (by omega)
        (by omega) (hin i hi)
    refine ⟨b, m, fun i => D.longest/3 + i*b, hb1, hb2, hm,
      count_bound (by omega) hb4 (by omega), fun i hi => (split i hi).1, ?_⟩
    intro i hi i' hi' hne
    refine Disjoint.mono (split i hi).2 (split i' hi').2 (band_disjoint D axis ?_)
    have h1 := hin i hi
    have h2 := hin i' hi'
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := step_le (b := b) h
      exact arc_disjoint (by omega) (by omega)
    · have := step_le (b := b) h
      exact (arc_disjoint (by omega) (by omega)).symm

end SigmaModel
