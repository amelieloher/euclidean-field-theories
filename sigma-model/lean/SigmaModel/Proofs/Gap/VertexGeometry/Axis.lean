module

public import SigmaModel.Defs.Cal.Sampling

/-!
# Terminal mesh axes for GapVertexGeometry and GapOutputInterior

The mesh partitions each cyclic axis into half-open cells and includes the extra sites
in cell zero. The closed cells meet at their endpoints. P2:L4564–4567, L6187.
-/

public section

namespace SigmaModel.GapVertexGeometry

open Cal Compact

variable {K R : ℕ}

theorem axis_width (hK : 0 < K) (c : ℕ) :
    K ≤ axisWidth K R c ∧ axisWidth K R c < 2 * K := by
  have := Nat.mod_lt R hK
  unfold axisWidth
  split_ifs <;> omega

private theorem start_add_width (c : ℕ) :
    terminalStart K R c + axisWidth K R c = K * (c + 1) + R % K := by
  unfold terminalStart axisWidth
  rw [Nat.mul_add, Nat.mul_one]
  split_ifs <;> omega

theorem axis_end_le {c : ℕ} (hc : c < R / K) :
    terminalStart K R c + axisWidth K R c ≤ R := by
  rw [start_add_width]
  have h : K * (c + 1) ≤ K * (R / K) := Nat.mul_le_mul_left K (by omega)
  have hd := Nat.div_add_mod R K
  omega

theorem axis_start_strictMono (hK : 0 < K) :
    StrictMono (terminalStart K R) := by
  intro i j hij
  have h := Nat.mul_lt_mul_of_pos_left hij hK
  unfold terminalStart
  split_ifs <;> omega

/-- The half-open cell selected by the quotient contains the given natural coordinate. -/
theorem axis_cell_bounds (hK : 0 < K) {x : ℕ} (hx : x < R) (hW : 0 < R / K) :
    let c := axisCell K R x
    c < R / K ∧ terminalStart K R c ≤ x ∧
      x < terminalStart K R c + axisWidth K R c := by
  simp only [axisCell]
  split_ifs with h
  · simpa [terminalStart, axisWidth] using And.intro hW h
  · have hd := Nat.div_add_mod (x - R % K) K
    have hr := Nat.mod_lt (x - R % K) hK
    have hn : 0 < (x - R % K) / K :=
      (Nat.le_div_iff_mul_le hK).2 (by omega : 1 * K ≤ x - R % K)
    have hc : (x - R % K) / K < R / K := by
      apply (Nat.div_lt_iff_lt_mul hK).2
      have := Nat.div_add_mod R K
      rw [Nat.mul_comm (R / K)]
      omega
    refine ⟨hc, ?_, ?_⟩
    · simp only [terminalStart, ite_eq_right (Nat.ne_of_gt hn)]
      omega
    · rw [start_add_width, Nat.mul_add, Nat.mul_one]
      omega

theorem axis_cell_of_slot (hK : 0 < K) {c i : ℕ} (hc : c < R / K)
    (hi : i < axisWidth K R c) :
    axisCell K R (terminalStart K R c + i) = c := by
  have hr := axis_end_le (K := K) (R := R) hc
  have ⟨_, hLo, hHi⟩ :=
    axis_cell_bounds (K := K) (R := R) hK (x := terminalStart K R c + i) (by omega) (by omega)
  let d := axisCell K R (terminalStart K R c + i)
  change terminalStart K R d ≤ terminalStart K R c + i at hLo
  change terminalStart K R c + i < terminalStart K R d + axisWidth K R d at hHi
  have next (j : ℕ) : terminalStart K R j + axisWidth K R j = terminalStart K R (j+1) := by
    rw [start_add_width]
    simp [terminalStart]
  rw [next] at hHi
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · have := (axis_start_strictMono (K := K) (R := R) hK).monotone (show d + 1 ≤ c by omega)
    omega
  · have := (axis_start_strictMono (K := K) (R := R) hK).monotone (show c + 1 ≤ d by omega)
    rw [← next] at this
    omega

/-- A closed cell ends at the start of its cyclic successor. -/
theorem axis_start_succ [NeZero (R / K)] (hW : 2 ≤ R / K) (c : ZMod (R / K)) :
    (terminalStart K R c.val : ZMod R) + (axisWidth K R c.val : ZMod R) =
      (terminalStart K R (c + 1).val : ZMod R) := by
  have : Fact (1 < R / K) := ⟨by omega⟩
  have hc := ZMod.val_lt c
  rw [← Nat.cast_add, start_add_width, ZMod.val_add, ZMod.val_one]
  rcases lt_or_ge (c.val + 1) (R / K) with h | h
  · rw [Nat.mod_eq_of_lt h]
    simp [terminalStart]
  · have e : c.val + 1 = R / K := by omega
    rw [e, Nat.mod_self, Nat.div_add_mod, ZMod.natCast_self]
    simp [terminalStart]

abbrev axisOwner (K R : ℕ) (x : ZMod R) : ZMod (R / K) :=
  (axisCell K R x.val : ZMod (R / K))

abbrev axisOffset (K R : ℕ) (x : ZMod R) : ℕ :=
  x.val - terminalStart K R (axisOwner K R x).val

theorem axis_owner_slot [NeZero (R / K)] (hK : 0 < K) (c : ZMod (R / K)) {i : ℕ}
    (hi : i < axisWidth K R c.val) :
    let x : ZMod R := (terminalStart K R c.val : ZMod R) + (i : ZMod R)
    axisOwner K R x = c ∧ axisOffset K R x = i := by
  have hc := ZMod.val_lt c
  have he := axis_end_le hc (K := K) (R := R)
  have hx : ((terminalStart K R c.val : ZMod R) + (i : ZMod R)).val =
      terminalStart K R c.val + i := by
    rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)]
  have hown : axisOwner K R ((terminalStart K R c.val : ZMod R) + (i : ZMod R)) = c := by
    simp only [axisOwner, hx, axis_cell_of_slot hK hc hi, ZMod.natCast_zmod_val]
  exact ⟨hown, by simp only [axisOffset, hx, hown, Nat.add_sub_cancel_left]⟩

theorem axis_slot [NeZero R] [NeZero (R / K)] (hK : 0 < K) (x : ZMod R) :
    axisOffset K R x < axisWidth K R (axisOwner K R x).val ∧
      x = (terminalStart K R (axisOwner K R x).val : ZMod R) +
        (axisOffset K R x : ZMod R) := by
  have hw : 0 < R / K := NeZero.pos _
  obtain ⟨hc, hlo, hhi⟩ := axis_cell_bounds hK (ZMod.val_lt x) hw
  have he : (axisOwner K R x).val = axisCell K R x.val := ZMod.val_natCast_of_lt hc
  simp only [axisOffset, he]
  refine ⟨by omega, ?_⟩
  rw [← Nat.cast_add, Nat.add_sub_of_le hlo, ZMod.natCast_zmod_val]

theorem axis_pair_length [NeZero (R / K)] (hK : 2 ≤ K) (hW : 3 ≤ R / K)
    (c : ZMod (R / K)) :
    axisWidth K R (c - 1).val + axisWidth K R c.val + 2 ≤ R := by
  have : Fact (1 < R / K) := ⟨by omega⟩
  have hn : (c - 1).val ≠ 0 ∨ c.val ≠ 0 := by
    by_contra h
    push Not at h
    rw [ZMod.val_eq_zero, ZMod.val_eq_zero] at h
    have h0 := h.1
    rw [h.2, zero_sub, neg_eq_zero] at h0
    exact one_ne_zero h0
  have hmul := Nat.mul_le_mul_left K hW
  have hdiv := Nat.div_add_mod R K
  unfold axisWidth
  split_ifs <;> omega
