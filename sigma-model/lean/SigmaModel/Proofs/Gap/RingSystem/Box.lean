module

public import SigmaModel.Defs.Gap.Vertex
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.LinearCombination

/-!
# Integer boxes on the torus (for `GapRingSystem`, P2:L5847–5849)

A site is read from an origin `o` by integer coordinates. A box of integer coordinates is
mapped to the torus; on boxes which are shorter than the period the coordinates are unique.
-/

public section

namespace SigmaModel.GapRingSystem

open Gap

variable {w : ℕ}

/-- The site with integer coordinates `p, q` from `o`. -/
@[expose] def pt (o : Site w w) (p q : ℤ) : Site w w := o + ((p : ZMod w), (q : ZMod w))

/-- The image of the integer box `[a,a') × [c,c')`. -/
@[expose] def zbox (o : Site w w) (a a' c c' : ℤ) : Finset (Site w w) :=
  (Finset.Ico a a' ×ˢ Finset.Ico c c').image fun z => pt o z.1 z.2

theorem mem_zbox {o x : Site w w} {a a' c c' : ℤ} :
    x ∈ zbox o a a' c c' ↔ ∃ p q : ℤ, a ≤ p ∧ p < a' ∧ c ≤ q ∧ q < c' ∧ x = pt o p q := by
  simp only [zbox, Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Prod.exists]
  constructor
  · rintro ⟨p, q, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    exact ⟨p, q, h1, h2, h3, h4, rfl⟩
  · rintro ⟨p, q, h1, h2, h3, h4, rfl⟩
    exact ⟨p, q, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩

theorem zbox_mono (o : Site w w) {a a' c c' d d' e e' : ℤ} (h1 : d ≤ a) (h2 : a' ≤ d')
    (h3 : e ≤ c) (h4 : c' ≤ e') : zbox o a a' c c' ⊆ zbox o d d' e e' := by
  intro x hx
  obtain ⟨p, q, hp, hp', hq, hq', rfl⟩ := mem_zbox.1 hx
  exact mem_zbox.2 ⟨p, q, by omega, by omega, by omega, by omega, rfl⟩

/-- Two integers closer than the period with the same class are equal. -/
theorem intCast_inj_of_close {p p' : ℤ} (h1 : p - p' < w) (h2 : p' - p < w)
    (h : (p : ZMod w) = (p' : ZMod w)) : p = p' := by
  have hd : (w : ℤ) ∣ p' - p := (ZMod.intCast_eq_intCast_iff_dvd_sub p p' w).1 h
  have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, h2⟩)
  omega

theorem pt_inj {o : Site w w} {p q p' q' : ℤ} (h1 : p - p' < w) (h2 : p' - p < w)
    (h3 : q - q' < w) (h4 : q' - q < w) (h : pt o p q = pt o p' q') : p = p' ∧ q = q' := by
  have h' := add_left_cancel h
  exact ⟨intCast_inj_of_close h1 h2 (congrArg Prod.fst h'),
    intCast_inj_of_close h3 h4 (congrArg Prod.snd h')⟩

/-- Membership in a box read off the coordinates, without wrapping. -/
theorem pt_mem_zbox {o : Site w w} {p q a a' c c' : ℤ} (h1 : a' ≤ p + w) (h2 : p < a + w)
    (h3 : c' ≤ q + w) (h4 : q < c + w) :
    pt o p q ∈ zbox o a a' c c' ↔ a ≤ p ∧ p < a' ∧ c ≤ q ∧ q < c' := by
  rw [mem_zbox]
  constructor
  · rintro ⟨p', q', hp, hp', hq, hq', h⟩
    obtain ⟨rfl, rfl⟩ := pt_inj (by omega) (by omega) (by omega) (by omega) h
    exact ⟨hp, hp', hq, hq'⟩
  · rintro ⟨hp, hp', hq, hq'⟩
    exact ⟨p, q, hp, hp', hq, hq', rfl⟩

/-- Separated integer boxes, jointly shorter than the period, are disjoint on the torus. -/
theorem zbox_disjoint (o : Site w w) {a a' c c' d d' e e' : ℤ} (h1 : a' ≤ d + w)
    (h2 : d' ≤ a + w) (h3 : c' ≤ e + w) (h4 : e' ≤ c + w)
    (h : a' ≤ d ∨ d' ≤ a ∨ c' ≤ e ∨ e' ≤ c) :
    Disjoint (zbox o a a' c c') (zbox o d d' e e') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨p, q, hp, hp', hq, hq', rfl⟩ := mem_zbox.1 hx
  obtain ⟨p', q', hr, hr', ht, ht', E⟩ := mem_zbox.1 hx'
  obtain ⟨rfl, rfl⟩ := pt_inj (by omega) (by omega) (by omega) (by omega) E
  omega

/-- The sites of a rectangle whose origin has integer coordinates. -/
theorem sites_eq_zbox (o : Site w w) (a c : ℤ) (m n : ℕ) :
    Rectangle.sites ⟨pt o a c, m, n⟩ = zbox o a (a+m) c (c+n) := by
  ext x
  rw [mem_zbox]
  simp only [Rectangle.sites, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]
  have shift : ∀ i j : ℕ, pt o a c + ((i : ZMod w), (j : ZMod w)) = pt o (a+i) (c+j) := by
    intro i j
    simp only [pt, add_assoc, Prod.mk_add_mk, Int.cast_add, Int.cast_natCast]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
    exact ⟨a+i, c+j, by omega, by omega, by omega, by omega, shift i j⟩
  · rintro ⟨p, q, hp, hp', hq, hq', rfl⟩
    refine ⟨(p-a).toNat, (q-c).toNat, ⟨by omega, by omega⟩, ?_⟩
    rw [shift]
    congr 1 <;> omega

/-- A neighbour of a site changes one integer coordinate by one. -/
theorem neighbour_coords {o y : Site w w} {p q : ℤ} (h : siteDist (pt o p q) y = 1) :
    ∃ p' q' : ℤ, y = pt o p' q' ∧
      (((p' = p+1 ∨ p' = p-1) ∧ q' = q) ∨ (p' = p ∧ (q' = q+1 ∨ q' = q-1))) := by
  have zero : ∀ z : ZMod w, z.valMinAbs.natAbs = 0 → z = 0 := fun z hz =>
    (ZMod.valMinAbs_eq_zero z).1 (Int.natAbs_eq_zero.1 hz)
  have one : ∀ z : ZMod w, z.valMinAbs.natAbs = 1 → z = 1 ∨ z = -1 := by
    intro z hz
    rcases Int.natAbs_eq_iff.1 hz with e | e
    · left
      rw [← ZMod.coe_valMinAbs z, e]
      simp
    · right
      rw [← ZMod.coe_valMinAbs z, e]
      simp
  change ((pt o p q).1 - y.1).valMinAbs.natAbs + ((pt o p q).2 - y.2).valMinAbs.natAbs = 1 at h
  have eq : ∀ p' q' : ℤ, (pt o p q).1 - y.1 = ((p - p' : ℤ) : ZMod w) →
      (pt o p q).2 - y.2 = ((q - q' : ℤ) : ZMod w) → y = pt o p' q' := by
    intro p' q' e1 e2
    simp only [pt, Prod.fst_add, Prod.snd_add, Int.cast_sub] at e1 e2
    refine Prod.ext ?_ ?_
    · simp only [pt, Prod.fst_add]
      linear_combination -e1
    · simp only [pt, Prod.snd_add]
      linear_combination -e2
  rcases Nat.add_eq_one_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 := zero _ h1
    rcases one _ h2 with e2 | e2
    · exact ⟨p, q-1, eq _ _ (by simp [e1]) (by simp [e2]), Or.inr ⟨rfl, Or.inr rfl⟩⟩
    · exact ⟨p, q+1, eq _ _ (by simp [e1]) (by simp [e2]), Or.inr ⟨rfl, Or.inl rfl⟩⟩
  · have e2 := zero _ h2
    rcases one _ h1 with e1 | e1
    · exact ⟨p-1, q, eq _ _ (by simp [e1]) (by simp [e2]), Or.inl ⟨Or.inr rfl, rfl⟩⟩
    · exact ⟨p+1, q, eq _ _ (by simp [e1]) (by simp [e2]), Or.inl ⟨Or.inl rfl, rfl⟩⟩

end SigmaModel.GapRingSystem
