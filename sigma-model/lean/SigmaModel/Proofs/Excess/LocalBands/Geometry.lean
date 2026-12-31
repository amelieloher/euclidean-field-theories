module

public import SigmaModel.Statements.Excess.Bands

/-! Cyclic order on the square lifted to a smaller torus, L7326–L7327, L7342. -/

public section

namespace SigmaModel.CountLocalBands

/-- Forward displacement from a cut at d to an offset t within one period. -/
private def forward (N d t : ℕ) : ℕ :=
  if d ≤ t then t - d else N + t - d

private theorem forward_lt {N d t : ℕ} (hd : d ≤ N) (ht : t < N) :
    forward N d t < N := by
  unfold forward
  split <;> omega

private theorem forward_cast {N d t : ℕ} [NeZero N] (hd : d ≤ N) (_ht : t < N) :
    (forward N d t : ZMod N) = (t : ZMod N) - (d : ZMod N) := by
  unfold forward
  split
  · rw [Nat.cast_sub (by omega)]
  · rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add]

/-- The two directed gaps survive shortening the unoccupied complement of a square. -/
private theorem forward_gaps {R M b d t u s : ℕ} (hM : b + s ≤ M)
    (hMR : M ≤ R) (hd : d < R) (ht : t < b) (hu : u < b)
    (h₁ : forward R d t + s ≤ forward R d u)
    (h₂ : forward R d u + s ≤ R + forward R d t) (hs : 0 < s) :
    forward M (min d b) t + s ≤ forward M (min d b) u ∧
      forward M (min d b) u + s ≤ M + forward M (min d b) t := by
  rcases le_total d b with h | h
  · rw [min_eq_left h]
    unfold forward at *
    split_ifs at * <;> omega
  · rw [min_eq_right h]
    unfold forward at *
    split_ifs at * <;> omega

/-- A lift of a site using its forward offsets from the specified square corner. -/
def squareLift {R : ℕ} (o x : Site R R) : Site 0 0 :=
  ((o.1.val : ℤ) + ((x.1 - o.1).val : ℤ),
   (o.2.val : ℤ) + ((x.2 - o.2).val : ℤ))

/-- The plane representative of the corner. -/
def liftCorner {R : ℕ} (o : Site R R) : Site 0 0 :=
  ((o.1.val : ℤ), (o.2.val : ℤ))

theorem project_squareLift {R : ℕ} [NeZero R] (o x : Site R R) :
    toTorus R (squareLift o x) = x := by
  ext <;> simp [toTorus, squareLift, coordInt]

private theorem offsets_lt {R b : ℕ} [NeZero R] {o x : Site R R}
    (hb : b ≤ R) (hx : x ∈ square o b) :
    (x.1 - o.1).val < b ∧ (x.2 - o.2).val < b := by
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hx
  simp only [Finset.mem_product, Finset.mem_range] at hij
  simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hij.1 hb),
    ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hij.2 hb)]
  exact hij

theorem squareLift_mem {R b : ℕ} [NeZero R] {o x : Site R R}
    (hb : b ≤ R) (hx : x ∈ square o b) :
    squareLift o x ∈ square (liftCorner o) b := by
  have h := offsets_lt hb hx
  apply Finset.mem_image.mpr
  refine ⟨((x.1 - o.1).val, (x.2 - o.2).val), ?_, ?_⟩
  · simpa only [Finset.mem_product, Finset.mem_range] using h
  · rfl

private def row {R : ℕ} (first : Bool) (x : Site R R) : ZMod R :=
  if first then x.1 else x.2

private theorem row_lift {R M : ℕ} (first : Bool) (o x : Site R R) :
    row first (toTorus M (squareLift o x)) =
      row first (toTorus M (liftCorner o)) + ((row first x - row first o).val : ZMod M) := by
  cases first <;> simp [row, toTorus, squareLift, liftCorner, coordInt]

private theorem row_offset_lt {R b : ℕ} [NeZero R] (first : Bool) {o x : Site R R}
    (hb : b ≤ R) (hx : x ∈ square o b) : (row first x - row first o).val < b := by
  cases first
  · exact (offsets_lt hb hx).2
  · exact (offsets_lt hb hx).1

private theorem forward_eq_val {N d t : ℕ} [NeZero N] (hd : d ≤ N) (ht : t < N) :
    ((t : ZMod N) - (d : ZMod N)).val = forward N d t := by
  rw [← forward_cast hd ht, ZMod.val_natCast, Nat.mod_eq_of_lt (forward_lt hd ht)]

private theorem bands_of_pair_gaps {M s : ℕ} [NeZero M] (S T : Finset (Site M M))
    (first : Bool) (z : ZMod M)
    (h : ∀ x ∈ S, ∀ y ∈ T, (row first x - z).val + s ≤ (row first y - z).val ∧
      (row first y - z).val + s ≤ M + (row first x - z).val) :
    CountBandsSeparated s S T := by
  classical
  by_cases hS : S = ∅
  · exact Or.inl hS
  by_cases hT : T = ∅
  · exact Or.inr (Or.inl hT)
  let f : Site M M → ℕ := fun x => (row first x - z).val
  let A := S.image f
  let B := T.image f
  have hA : A.Nonempty := (Finset.nonempty_iff_ne_empty.mpr hS).image _
  have hB : B.Nonempty := (Finset.nonempty_iff_ne_empty.mpr hT).image _
  let u := A.min' hA
  let v := A.max' hA
  let p := B.min' hB
  let q := B.max' hB
  have hu : u ∈ A := Finset.min'_mem _ _
  have hv : v ∈ A := Finset.max'_mem _ _
  have hp : p ∈ B := Finset.min'_mem _ _
  have hq : q ∈ B := Finset.max'_mem _ _
  obtain ⟨xu, hxu, hfu⟩ := Finset.mem_image.mp hu
  obtain ⟨xv, hxv, hfv⟩ := Finset.mem_image.mp hv
  obtain ⟨yp, hyp, hfp⟩ := Finset.mem_image.mp hp
  obtain ⟨yq, hyq, hfq⟩ := Finset.mem_image.mp hq
  have huv : u ≤ v := Finset.min'_le _ _ hv
  have hpq : p ≤ q := Finset.min'_le _ _ hq
  have hvp : v + s ≤ p := by
    rw [← hfv, ← hfp]
    exact (h xv hxv yp hyp).1
  have hqu : q + s ≤ M + u := by
    rw [← hfq, ← hfu]
    exact (h xu hxu yq hyq).2
  refine Or.inr (Or.inr ⟨first, z + (u : ZMod M), v-u, q-p, p-v, M+u-q,
    by omega, by omega, by omega, ?_, ?_⟩)
  · intro x hx
    have hm : f x ∈ A := Finset.mem_image_of_mem _ hx
    have hlo : u ≤ f x := Finset.min'_le _ _ hm
    have hhi : f x ≤ v := Finset.le_max' _ _ hm
    refine ⟨f x - u, by omega, ?_⟩
    change row first x = _
    rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le hlo]
    simp [f]
  · intro y hy
    have hm : f y ∈ B := Finset.mem_image_of_mem _ hy
    have hlo : p ≤ f y := Finset.min'_le _ _ hm
    have hhi : f y ≤ q := Finset.le_max' _ _ hm
    refine ⟨f y - p, by omega, ?_⟩
    have heq : v - u + (p - v) + (f y - p) = f y - u := by omega
    change row first y = _
    rw [heq, add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (by omega : u ≤ f y)]
    simp [f]

/-- A square lift preserves the separation of the two bands on any shorter torus
whose side exceeds the square side by at least the required gap. -/
theorem separated_lift {R M b s : ℕ} [NeZero R] [NeZero M]
    (o : Site R R) (S T : Finset (Site R R)) (hM : b + s ≤ M) (hMR : M ≤ R)
    (hs : 0 < s) (hsub : S ∪ T ⊆ square o b) (hsep : CountBandsSeparated s S T) :
    CountBandsSeparated s (S.image (toTorus M ∘ squareLift o))
      (T.image (toTorus M ∘ squareLift o)) := by
  classical
  rcases hsep with rfl | rfl | ⟨first, z, a, l, j, k, he, hj, hk, hS, hT⟩
  · exact Or.inl (by simp)
  · exact Or.inr (Or.inl (by simp))
  let d := (z - row first o).val
  let zM := row first (toTorus M (liftCorner o)) + (min d b : ℕ)
  have hd : d < R := ZMod.val_lt _
  have hbr : b ≤ R := by omega
  have hbm : b ≤ M := by omega
  have oldForward (x : Site R R) (hx : x ∈ square o b) :
      (row first x - z).val = forward R d (row first x - row first o).val := by
    have hcast : row first x - z =
        ((row first x - row first o).val : ZMod R) - (d : ZMod R) := by
      simp [d]
    rw [hcast, forward_eq_val hd.le ((row_offset_lt first hbr hx).trans_le hbr)]
  have newForward (x : Site R R) (hx : x ∈ square o b) :
      (row first (toTorus M (squareLift o x)) - zM).val =
        forward M (min d b) (row first x - row first o).val := by
    have hcast : row first (toTorus M (squareLift o x)) - zM =
        ((row first x - row first o).val : ZMod M) - (min d b : ℕ) := by
      rw [row_lift]
      dsimp [zM]
      abel
    rw [hcast, forward_eq_val (le_trans (min_le_right _ _) hbm)
      ((row_offset_lt first hbr hx).trans_le hbm)]
  apply bands_of_pair_gaps _ _ first zM
  intro x' hx' y' hy'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
  have hxQ := hsub (Finset.mem_union_left T hx)
  have hyQ := hsub (Finset.mem_union_right S hy)
  obtain ⟨i, hi, hix⟩ := hS x hx
  obtain ⟨m, hm, hmy⟩ := hT y hy
  change row first x = _ at hix
  change row first y = _ at hmy
  have hxval : (row first x - z).val = i := by
    rw [hix, add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hyval : (row first y - z).val = a + j + m := by
    rw [hmy, add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hgap : (row first x - z).val + s ≤ (row first y - z).val ∧
      (row first y - z).val + s ≤ R + (row first x - z).val := by
    rw [hxval, hyval]
    omega
  rw [oldForward x hxQ, oldForward y hyQ] at hgap
  change (row first (toTorus M (squareLift o x)) - zM).val + s ≤
      (row first (toTorus M (squareLift o y)) - zM).val ∧
    (row first (toTorus M (squareLift o y)) - zM).val + s ≤
      M + (row first (toTorus M (squareLift o x)) - zM).val
  rw [newForward x hxQ, newForward y hyQ]
  exact forward_gaps hM hMR hd (row_offset_lt first hbr hxQ)
    (row_offset_lt first hbr hyQ) hgap.1 hgap.2 hs

end SigmaModel.CountLocalBands
