module

public import SigmaModel.Proofs.Gap.Average.SquareLaw
public import SigmaModel.Defs.Compact.Grid
import Mathlib.Tactic.Linarith

/-!
# `GapAverage`: balls inside a square of side at most half the period

P2:L5819–5822. In a square of side `h` on a torus of side `w ≥ 2h` distances and the inclusion of
graph balls are those of the local labels, so they do not depend on the period.
-/

public section

namespace SigmaModel.GapAverage

open Compact

/-- A short integer keeps its length on the circle. -/
private theorem natAbs_valMinAbs_intCast {w : ℕ} [NeZero w] (d : ℤ) (h : 2 * d.natAbs ≤ w) :
    ((d : ZMod w).valMinAbs).natAbs = d.natAbs := by
  have key : ((d.natAbs : ZMod w).valMinAbs).natAbs = d.natAbs := by
    rw [ZMod.valMinAbs_natCast_of_le_half (by omega)]
    rfl
  rcases Int.natAbs_eq d with e | e
  · conv_lhs => rw [e, Int.cast_natCast]
    exact key
  · conv_lhs => rw [e, Int.cast_neg, Int.cast_natCast]
    rw [ZMod.natAbs_valMinAbs_neg]
    exact key

theorem siteDist_place {w h : ℕ} [NeZero w] (hw : 2 * h ≤ w) (o : Site w w)
    (i j : Fin h × Fin h) :
    siteDist (place o j) (place o i) =
      ((j.1.val : ℤ) - i.1.val).natAbs + ((j.2.val : ℤ) - i.2.val).natAbs := by
  have key : ∀ (a : ZMod w) (s t : Fin h),
      ((a + (t.val : ZMod w) - (a + (s.val : ZMod w))).valMinAbs).natAbs =
        ((t.val : ℤ) - s.val).natAbs := by
    intro a s t
    have e : a + (t.val : ZMod w) - (a + (s.val : ZMod w)) =
        ((((t.val : ℤ) - s.val : ℤ)) : ZMod w) := by
      push_cast
      ring
    rw [e]
    have := s.isLt
    have := t.isLt
    exact natAbs_valMinAbs_intCast _ (by omega)
  exact congrArg₂ (· + ·) (key o.1 i.1 j.1) (key o.2 i.2 j.2)

/-- The labels of the square which lie at distance at least `u` from its edges. -/
@[expose] def Inner (h u : ℕ) (i : Fin h × Fin h) : Prop :=
  u ≤ i.1.val ∧ i.1.val + u < h ∧ u ≤ i.2.val ∧ i.2.val + u < h

/-- A coordinate of a place just outside the square is not one of the square. -/
private theorem ne_outside {w h : ℕ} [NeZero w] (hw : 2 * h ≤ w) (a : ZMod w) (d : ℤ)
    (hd : d = -1 ∨ d = h) (j : Fin h) : a + (d : ZMod w) ≠ a + (j.val : ZMod w) := by
  intro e
  have e' := add_left_cancel e
  have hj := j.isLt
  rcases hd with rfl | rfl
  · have h0 : ((j.val + 1 : ℕ) : ZMod w) = 0 := by
      rw [Nat.cast_add, ← e']
      simp
    have h1 := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at h1
    omega
  · rw [Int.cast_natCast] at e'
    have h1 := congrArg ZMod.val e'
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1
    omega

private theorem exists_coord {w h u : ℕ} [NeZero w] (a z : ZMod w) (i : Fin h)
    (h1 : u ≤ i.val) (h2 : i.val + u < h)
    (hz : ((z - (a + (i.val : ZMod w))).valMinAbs).natAbs ≤ u) :
    ∃ j : Fin h, a + (j.val : ZMod w) = z := by
  set d := (z - (a + (i.val : ZMod w))).valMinAbs with hd
  have hdz : (d : ZMod w) = z - (a + (i.val : ZMod w)) := ZMod.coe_valMinAbs _
  refine ⟨⟨((i.val : ℤ) + d).toNat, by omega⟩, ?_⟩
  have e : ((((i.val : ℤ) + d).toNat : ℕ) : ZMod w) = (i.val : ZMod w) + (d : ZMod w) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  change a + ((((i.val : ℤ) + d).toNat : ℕ) : ZMod w) = z
  rw [e, hdz]
  ring

/-- Leaving the square along one coordinate. -/
private theorem exists_outside {h u : ℕ} (i : Fin h) (hi : ¬(u ≤ i.val ∧ i.val + u < h)) :
    ∃ d : ℤ, d.natAbs ≤ u ∧ d.natAbs ≤ h ∧ ((i.val : ℤ) + d = -1 ∨ (i.val : ℤ) + d = h) := by
  have := i.isLt
  by_cases h1 : u ≤ i.val
  · exact ⟨(h : ℤ) - i.val, by omega, by omega, Or.inr (by omega)⟩
  · exact ⟨-((i.val : ℤ) + 1), by omega, by omega, Or.inl (by omega)⟩

theorem neighbourhood_subset_iff {w h u : ℕ} [NeZero w] (hw : 2 * h ≤ w) (o : Site w w)
    (i : Fin h × Fin h) :
    neighbourhood {place o i} u ⊆ square o h ↔ Inner h u i := by
  have mem : ∀ z : Site w w, z ∈ neighbourhood {place o i} u ↔ siteDist z (place o i) ≤ u := by
    intro z
    simp [neighbourhood]
  constructor
  · intro hs
    have out : ∀ d : ℤ, d.natAbs ≤ u → d.natAbs ≤ h →
        ∀ z : Site w w, siteDist z (place o i) = d.natAbs →
          ∃ j : Fin h × Fin h, place o j = z := fun d hd _ z hz =>
      (mem_square_iff o z).mp (hs ((mem z).mpr (hz ▸ hd)))
    have len : ∀ d : ℤ, d.natAbs ≤ h → ((d : ZMod w).valMinAbs).natAbs = d.natAbs :=
      fun d hd => natAbs_valMinAbs_intCast d (by omega)
    have first : u ≤ i.1.val ∧ i.1.val + u < h := by
      by_contra hc
      obtain ⟨d, hd, hdh, he⟩ := exists_outside i.1 hc
      obtain ⟨j, hj⟩ := out d hd hdh ((place o i).1 + (d : ZMod w), (place o i).2) (by
        simp [siteDist, len d hdh])
      have e := congrArg Prod.fst hj
      refine ne_outside hw o.1 _ he j.1 ?_
      rw [show (place o j).1 = o.1 + (j.1.val : ZMod w) from rfl] at e
      rw [e]
      simp only [place, Prod.fst_add]
      push_cast
      ring
    have second : u ≤ i.2.val ∧ i.2.val + u < h := by
      by_contra hc
      obtain ⟨d, hd, hdh, he⟩ := exists_outside i.2 hc
      obtain ⟨j, hj⟩ := out d hd hdh ((place o i).1, (place o i).2 + (d : ZMod w)) (by
        simp [siteDist, len d hdh])
      have e := congrArg Prod.snd hj
      refine ne_outside hw o.2 _ he j.2 ?_
      rw [show (place o j).2 = o.2 + (j.2.val : ZMod w) from rfl] at e
      rw [e]
      simp only [place, Prod.snd_add]
      push_cast
      ring
    exact ⟨first.1, first.2, second.1, second.2⟩
  · rintro ⟨h1, h2, h3, h4⟩ z hz
    rw [mem] at hz
    unfold siteDist at hz
    obtain ⟨j1, hj1⟩ := exists_coord o.1 z.1 i.1 h1 h2 ((Nat.le_add_right _ _).trans hz)
    obtain ⟨j2, hj2⟩ := exists_coord o.2 z.2 i.2 h3 h4 ((Nat.le_add_left _ _).trans hz)
    exact (mem_square_iff o z).mpr ⟨(j1, j2), Prod.ext hj1 hj2⟩

/-- A ball inside the square has the same local labels on every period. -/
theorem exists_label {w w' h u : ℕ} [NeZero w] [NeZero w'] (hw : 2 * h ≤ w) (hw' : 2 * h ≤ w')
    (o : Site w w) (o' : Site w' w') (i : Fin h × Fin h) (hi : Inner h u i)
    (x : Site w w) (hx : x ∈ neighbourhood {place o i} u) :
    ∃ j : Fin h × Fin h, place o j = x ∧ place o' j ∈ neighbourhood {place o' i} u := by
  obtain ⟨j, rfl⟩ := (mem_square_iff o x).mp ((neighbourhood_subset_iff hw o i).mpr hi hx)
  refine ⟨j, rfl, ?_⟩
  simp only [neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, exists_eq_left] at hx ⊢
  rw [siteDist_place hw' o' i j]
  rwa [siteDist_place hw o i j] at hx

end SigmaModel.GapAverage
