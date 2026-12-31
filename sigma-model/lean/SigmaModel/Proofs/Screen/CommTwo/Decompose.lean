module

public import SigmaModel.Proofs.Screen.CommTwo.Coefficients
public import SigmaModel.Proofs.Screen.CommTwo.Fields

/-! Decompose the commutator into separated products and unresolved pairs, L6034–L6041. -/

@[expose] public section

namespace SigmaModel.ScreenCommTwo

open FormCalc Bg Finset

noncomputable section

variable {n t w : ℕ}

namespace Chart

/-- Orientation of the separated products. Each pair occurs in exactly one of two families. -/
def oriented (c : Chart t w) (j : ℕ) (o : Bool) :
    Finset (Finset (Site t w) × Finset (Site t w)) := by
  classical
  exact (c.separated j).filter fun P =>
    if o then WellOrderingRel P.1 P.2 else WellOrderingRel P.2 P.1

theorem oriented_sub (c : Chart t w) (j : ℕ) (o : Bool) :
    c.oriented j o ⊆ c.separated j := by
  classical
  exact Finset.filter_subset _ _

theorem separated_ne (c : Chart t w) {j : ℕ}
    {P : Finset (Site t w) × Finset (Site t w)} (hP : P ∈ c.separated j) :
    P.1 ≠ P.2 := by
  obtain ⟨hm, hs⟩ := Finset.mem_filter.mp hP
  intro he
  have hmem := c.rep_mem (Finset.mem_product.mp hm).1
  have hdist := hs (c.rep P.1) hmem (c.rep P.1) (he ▸ hmem)
  have hd : siteMaxDist (c.rep P.1) (c.rep P.1) = 0 := by simp [siteMaxDist]
  rw [hd] at hdist
  have := c.pos j
  omega

theorem oriented_mem (c : Chart t w) {j : ℕ} {o : Bool}
    {P : Finset (Site t w) × Finset (Site t w)} (hP : P ∈ c.oriented j o) :
    P.1 ∈ c.tiles j ∧ P.2 ∈ c.tiles j ∧ (P.2, P.1) ∉ c.oriented j o ∧
      ∀ x ∈ P.1, ∀ y ∈ P.2, 10 * c.L ^ j ≤ siteMaxDist x y := by
  classical
  obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hP
  obtain ⟨ht, hs⟩ := Finset.mem_filter.mp hm
  refine ⟨(Finset.mem_product.mp ht).1, (Finset.mem_product.mp ht).2, ?_, hs⟩
  intro he
  have hd' := (Finset.mem_filter.mp he).2
  cases o <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hd hd' <;>
    exact (asymm hd hd')

def orientedCoeff (c : Chart t w) (f : Site t w → Site t w → ℝ)
    (j : ℕ) (o : Bool) (x y : Site t w) : ℝ :=
  open Classical in
  if c.pairCell j (x, y) ∈ c.oriented j o then c.diff f j x y else 0

theorem oriented_coeff_sum (c : Chart t w) (f : Site t w → Site t w → ℝ)
    {j : ℕ} (hj : j ≤ c.k) {x y : Site t w} (hx : x ∈ c.X) (hy : y ∈ c.X) :
    c.orientedCoeff f j false x y + c.orientedCoeff f j true x y = c.diff f j x y := by
  classical
  let P := c.pairCell j (x, y)
  by_cases hp : P ∈ c.separated j
  · have hne := c.separated_ne hp
    rcases trichotomous_of WellOrderingRel P.1 P.2 with h | h | h
    · have hm₁ : P ∈ c.oriented j true := Finset.mem_filter.mpr ⟨hp, h⟩
      have hm₂ : P ∉ c.oriented j false := fun hh => asymm h (Finset.mem_filter.mp hh).2
      simp [orientedCoeff, ← show P = c.pairCell j (x, y) from rfl, hm₁, hm₂]
    · exact (hne h).elim
    · have hm₁ : P ∈ c.oriented j false := Finset.mem_filter.mpr ⟨hp, h⟩
      have hm₂ : P ∉ c.oriented j true := fun hh => asymm h (Finset.mem_filter.mp hh).2
      simp [orientedCoeff, ← show P = c.pairCell j (x, y) from rfl, hm₁, hm₂]
  · have hm (o : Bool) : P ∉ c.oriented j o := fun h => hp (c.oriented_sub j o h)
    have ht : P ∈ c.tiles j ×ˢ c.tiles j :=
      Finset.mem_product.mpr ⟨c.tile_mem hx, c.tile_mem hy⟩
    have hz := (c.tileCoeff_zero f hj ht hp)
    rw [c.tileCoeff_eq f hj hx hy] at hz
    simp [orientedCoeff, ← show P = c.pairCell j (x, y) from rfl, hm, hz]

theorem oriented_wedge (c : Chart t w) (f : Site t w → Site t w → ℝ)
    {j : ℕ} (hj : j ≤ c.k) (o : Bool) (B B' : Matrix (Fin n) (Fin n) ℝ)
    (q : Config (Site t w) n) (I : Idx (Site t w) n 2) :
    wedgeField c.X (c.orientedCoeff f j o) B B' q I =
      ↑(∑ P ∈ c.oriented j o, c.tileCoeff f j P *
        ∑ x ∈ P.1, ∑ y ∈ P.2, screenRotationWedge x y B B' q I) := by
  classical
  unfold wedgeField
  congr 1
  rw [← Finset.sum_product']
  let d (P : Finset (Site t w) × Finset (Site t w)) :=
    if P ∈ c.oriented j o then c.tileCoeff f j P else 0
  have hs := c.sum_pairs hj d
    (fun z a => a * screenRotationWedge z.1 z.2 B B' q I)
  calc
    _ = ∑ z ∈ c.X ×ˢ c.X, d (c.pairCell j z) * screenRotationWedge z.1 z.2 B B' q I := by
      apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hz
      simp [d, orientedCoeff, c.tileCoeff_eq f hj hx hy]
    _ = ∑ P ∈ c.tiles j ×ˢ c.tiles j, ∑ z ∈ P.1 ×ˢ P.2,
        d P * screenRotationWedge z.1 z.2 B B' q I := hs
    _ = ∑ P ∈ c.oriented j o, ∑ z ∈ P.1 ×ˢ P.2,
        d P * screenRotationWedge z.1 z.2 B B' q I := by
      symm
      apply Finset.sum_subset
        ((c.oriented_sub j o).trans (Finset.filter_subset _ _))
      intro P _ hP
      simp [d, hP]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro P hP
      rw [← Finset.mul_sum, Finset.sum_product]
      simp [d, hP]

theorem wedge_telescope (c : Chart t w) (f : Site t w → Site t w → ℝ)
    (B B' : Matrix (Fin n) (Fin n) ℝ) (q : Config (Site t w) n) (I : Idx (Site t w) n 2) :
    wedgeField c.X f B B' q I =
      wedgeField c.X (c.remainder f) B B' q I +
        ∑ j ∈ Finset.range (c.J + 1), wedgeField c.X (c.diff f j) B B' q I := by
  simp only [wedgeField, ← Complex.ofReal_sum, ← Complex.ofReal_add]
  congr 1
  calc
    _ = ∑ x ∈ c.X, ∑ y ∈ c.X, (c.remainder f x y +
      ∑ j ∈ range (c.J + 1), c.diff f j x y) * screenRotationWedge x y B B' q I := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      rw [← c.telescope f hx hy]
    _ = _ := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      simp_rw [Finset.sum_comm (s := c.X) (t := range (c.J + 1))]

theorem wedge_diff_sum (c : Chart t w) (f : Site t w → Site t w → ℝ)
    {j : ℕ} (hj : j ≤ c.k) (B B' : Matrix (Fin n) (Fin n) ℝ)
    (q : Config (Site t w) n) (I : Idx (Site t w) n 2) :
    wedgeField c.X (c.diff f j) B B' q I =
      ∑ o : Bool, wedgeField c.X (c.orientedCoeff f j o) B B' q I := by
  rw [Fintype.sum_bool]
  simp only [wedgeField, ← Complex.ofReal_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y hy
  rw [← add_mul]
  congr 1
  rw [add_comm]
  exact (c.oriented_coeff_sum f hj hx hy).symm

end Chart

end

end SigmaModel.ScreenCommTwo

