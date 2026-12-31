module

public import SigmaModel.Proofs.Gap.StripDensity.Coordinates

/-!
# Geometry of one piece of a strip, for `GapStripEntropy` (P2:L5877–5888)

A piece of a strip of width `b` together with its outer strips lies in a neighbourhood of its first
site and in a square of side `l + b + 4K`, and the two sets are separated in the normal coordinate
by at least `K` both ways around the period. The first site of a piece lies in the first row of the
strip, and in the shortened row of `StripFamily.inner` if it is away from the two ends.
-/

public section

namespace SigmaModel.GapStripEntropy

open Gap GapStripDensity

variable {w : ℕ}

private theorem natAbs_valMinAbs_le [NeZero w] (z : ℤ) :
    (z : ZMod w).valMinAbs.natAbs ≤ z.natAbs :=
  ZMod.natAbs_min_of_le_div_two w _ z (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

private theorem point_mem_neighbourhood [NeZero w] (o : Site w w) (axis : Bool) (u : ℤ)
    (j s r : ℕ) (h : u.natAbs + ((j : ℤ) - s).natAbs ≤ r) :
    point o axis u j ∈ Compact.neighbourhood {point o axis 0 s} r := by
  simp only [Compact.neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, exists_eq_left]
  have hu := natAbs_valMinAbs_le (w := w) u
  have hj := natAbs_valMinAbs_le (w := w) ((j : ℤ) - s)
  push_cast at hj
  cases axis
  all_goals
    simp only [point, siteDist, Bool.false_eq_true, ite_true, ite_false, Prod.fst_add,
      Prod.snd_add, add_sub_add_left_eq_sub, sub_zero]
    omega

private theorem point_mem_square (o : Site w w) (axis : Bool) (a b : ZMod w) (L i k : ℕ)
    (hi : i < L) (hk : k < L) :
    point o axis (a + i) (b + k) ∈ square (point o axis a b) L := by
  simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  cases axis
  · refine ⟨k, i, ⟨hk, hi⟩, ?_⟩
    simp [point, add_assoc]
  · refine ⟨i, k, ⟨hi, hk⟩, ?_⟩
    simp [point, add_assoc]

/-- Coordinates of the sites of a piece and of its outer strips. -/
private theorem exists_coordinate (R : Rectangle w) (axis : Bool) (l a p K : ℕ)
    {x : Site w w} (hx : x ∈ (R.piece axis l a p).sites ∪
      (R.piece axis l a p).outerStrips axis K) :
    ∃ u : ℤ, (-(2 * K : ℤ) ≤ u ∧ u < R.axisLength axis + 2 * K) ∧
      ∃ j : ℕ, (p * l - a ≤ j ∧ j < p * l - a + l ∧ j < R.axisLength (!axis)) ∧
        x = point R.origin axis u j := by
  have hrange : ∀ j ∈ pieceRange l a p (R.axisLength (!axis)),
      p * l - a ≤ j ∧ j < p * l - a + l ∧ j < R.axisLength (!axis) := by
    intro j hj
    rw [pieceRange, Finset.mem_Ico, add_one_mul] at hj
    omega
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨u, hu, j, hj, rfl⟩ := (mem_piece _ _ _ _ _ x).mp hx
    exact ⟨u, by omega, j, hrange j hj, rfl⟩
  · obtain ⟨u, hu, j, hj, rfl⟩ := (mem_piece_outerStrips _ _ _ _ _ K x).mp hx
    exact ⟨u, by omega, j, hrange j hj, rfl⟩

/-- A piece with its outer strips lies in a neighbourhood of its first site. -/
theorem piece_subset_neighbourhood [NeZero w] (R : Rectangle w) (axis : Bool)
    (l a p K b : ℕ) (hb : R.axisLength axis = b) :
    (R.piece axis l a p).sites ∪ (R.piece axis l a p).outerStrips axis K ⊆
      Compact.neighbourhood {point R.origin axis 0 (p * l - a : ℕ)} (l + b + 4 * K) := by
  intro x hx
  obtain ⟨u, hu, j, hj, rfl⟩ := exists_coordinate R axis l a p K hx
  exact point_mem_neighbourhood _ _ _ _ _ _ (by omega)

/-- A piece with its outer strips lies in a square. -/
theorem piece_subset_square (R : Rectangle w) (axis : Bool) (l a p K b : ℕ)
    (hb : R.axisLength axis = b) :
    (R.piece axis l a p).sites ∪ (R.piece axis l a p).outerStrips axis K ⊆
      square (point R.origin axis (-(2 * K : ℤ) : ℤ) (p * l - a : ℕ)) (l + b + 4 * K) := by
  intro x hx
  obtain ⟨u, hu, j, hj, rfl⟩ := exists_coordinate R axis l a p K hx
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ u + 2 * K by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj.1
  obtain rfl : u = -(2 * K : ℤ) + i := by omega
  rw [Int.cast_add, Int.cast_natCast, Nat.cast_add]
  exact point_mem_square _ _ _ _ _ _ _ (by omega) (by omega)

/-- A piece is disjoint from its outer strips. -/
theorem piece_disjoint_outer (R : Rectangle w) (axis : Bool) (l a p K b : ℕ)
    (hb : R.axisLength axis = b) (hw : b + 4 * K ≤ w) (hlen : R.axisLength (!axis) ≤ w) :
    Disjoint (R.piece axis l a p).sites ((R.piece axis l a p).outerStrips axis K) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨u, hu, j, hj, rfl⟩ := (mem_piece _ _ _ _ _ x).mp hx
  obtain ⟨u', hu', j', hj', e⟩ := (mem_piece_outerStrips _ _ _ _ _ K _).mp hx'
  rw [pieceRange, Finset.mem_Ico] at hj hj'
  obtain ⟨rfl, -⟩ := point_injective_of_lt _ _ (lo := -(2 * K : ℤ)) (u := u) (u' := u')
    (by omega) (by omega) (by omega) (by omega) e
  omega

/-- A piece is separated from its outer strips by `K` in the normal coordinate. -/
theorem piece_bands (R : Rectangle w) (axis : Bool) (l a p K b : ℕ)
    (hb : R.axisLength axis = b) (hb1 : 1 ≤ b) (hK : 1 ≤ K) (hw : b + 4 * K ≤ w) :
    CountBandsSeparated K (R.piece axis l a p).sites
      ((R.piece axis l a p).outerStrips axis K) := by
  refine Or.inr (Or.inr ⟨axis, if axis then R.origin.1 else R.origin.2, b - 1,
    w - 2 * K - b - 1, K + 1, K + 1, by omega, by omega, by omega, ?_, ?_⟩)
  · intro x hx
    obtain ⟨u, hu, j, -, rfl⟩ := (mem_piece _ _ _ _ _ x).mp hx
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hu.1
    refine ⟨i, by omega, ?_⟩
    cases axis <;> simp [point]
  · intro x hx
    obtain ⟨u, hu, j, -, rfl⟩ := (mem_piece_outerStrips _ _ _ _ _ K x).mp hx
    have key : ∃ i ≤ w - 2 * K - b - 1,
        (u : ZMod w) = ((b - 1 + (K + 1) + i : ℕ) : ZMod w) := by
      rcases hu with hu | hu
      · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le
          (show 0 ≤ u + w - (b + K) by omega)
        refine ⟨i, by omega, ?_⟩
        have e : ((b - 1 + (K + 1) + i : ℕ) : ℤ) = u + w := by omega
        have := congrArg (fun z : ℤ => (z : ZMod w)) e
        simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero] at this
        exact this.symm
      · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ u - (b + K) by omega)
        refine ⟨i, by omega, ?_⟩
        have e : ((b - 1 + (K + 1) + i : ℕ) : ℤ) = u := by omega
        have := congrArg (fun z : ℤ => (z : ZMod w)) e
        simp only [Int.cast_natCast] at this
        exact this.symm
    obtain ⟨i, hi, e⟩ := key
    refine ⟨i, hi, ?_⟩
    rw [← e]
    cases axis <;> simp [point]

/-- A piece has at most `b` sites for each tangential coordinate. -/
theorem card_piece_le (R : Rectangle w) (axis : Bool) (l a p b : ℕ)
    (hb : R.axisLength axis = b) :
    (R.piece axis l a p).sites.card ≤ b * (pieceRange l a p (R.axisLength (!axis))).card := by
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [Finset.card_product, Finset.card_range, Finset.card_range, ← piece_axisLength_not, ← hb,
    ← piece_axisLength R axis l a p]
  cases axis
  · exact mul_comm _ _
  · rfl

theorem card_pieceRange_le (l a p L : ℕ) : (pieceRange l a p L).card ≤ l := by
  rw [pieceRange, Nat.card_Ico, add_one_mul]
  omega

/-- The first sites of the pieces lie in the first row of the strip. -/
theorem point_mem_row (R : Rectangle w) (axis : Bool) (s : ℕ)
    (hs : s < R.axisLength (!axis)) :
    point R.origin axis 0 s ∈ (R.slice axis 0 1).sites := by
  refine (mem_slice_normal _ _ _ _ _).mpr ⟨0, by omega, s, hs, ?_⟩
  simp

/-- Sites of the first row at distance `h` from its ends lie in the shortened row. -/
theorem point_mem_inner (R : Rectangle w) (axis : Bool) (s h : ℕ) (hs : h ≤ s)
    (hs' : s + h < R.axisLength (!axis)) :
    point R.origin axis 0 s ∈
      ((R.slice axis 0 1).slice (!axis) h (R.axisLength (!axis) - 2 * h)).sites := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  refine (mem_slice_normal _ _ _ _ _).mpr ⟨k, by omega, 0, ?_, ?_⟩
  · cases axis <;> simp [Rectangle.slice, Rectangle.axisLength]
  · cases axis <;> simp [Rectangle.slice, point]

/-- A first site determines its tangential coordinate. -/
theorem point_row_injective (o : Site w w) (axis : Bool) {s s' : ℕ} (hs : s < w) (hs' : s' < w)
    (h : point o axis 0 s = point o axis 0 s') : s = s' := by
  have h' : point o axis (0 : ℤ) s = point o axis (0 : ℤ) s' := by
    simpa using h
  exact (point_injective_of_lt o axis (lo := 0) (by omega) (by omega) hs hs' h').2

end SigmaModel.GapStripEntropy
