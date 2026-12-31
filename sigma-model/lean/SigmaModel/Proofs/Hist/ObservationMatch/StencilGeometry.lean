module

public import SigmaModel.Proofs.Moves.FineMatch.Squares
public import SigmaModel.Proofs.Compact.MinimumMatch.MatchGeometry

/-!
# Unit steps in matched patches

P2:L1769 and P2:L2176. Unit steps whose two endpoints belong to a patch
can be compared all the way to its boundary.
-/

public section

open SigmaModel.Compact SigmaModel.FineMatch

namespace SigmaModel.HistoryObservationMatch

variable {R R' : ℕ} [NeZero R] [NeZero R'] {A : Finset (Site R R)}
  {A' : Finset (Site R' R')} {s : ℕ}

private theorem inner_axis (m : Match A A' s) (h : m.sameGrid = false)
    (x : neighbourhood A s) (j : Fin 2) :
    let a : Fin 2 → ℕ := ![x.val.1.val, x.val.2.val]
    1 ≤ a j ∧ a j + 2 ≤ R := by
  obtain ⟨a, ha, hd⟩ := mem_nbhd.mp x.property
  have hm := m.margin a ha j (Or.inl h)
  unfold siteDist at hd
  fin_cases j
  · simp only [Fin.zero_eta, Matrix.cons_val_zero] at hm ⊢
    have hh := CompactMinimumComparison.val_close_of_margin a.1 x.val.1 s
      (by omega) (by omega) (by omega)
    obtain ⟨h₁, h₂⟩ := hh
    omega
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hm ⊢
    have hh := CompactMinimumComparison.val_close_of_margin a.2 x.val.2 s
      (by omega) (by omega) (by omega)
    obtain ⟨h₁, h₂⟩ := hh
    omega

private theorem cast_add_iff {a b : ℤ} {R : ℕ} [NeZero R]
    (ha : 0 ≤ a) (haR : a < R) (hb : 0 ≤ b) (hbR : b < R) :
    (a : ZMod R) = (b : ZMod R) ↔ a = b := by
  rw [ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt ha haR, Int.emod_eq_of_lt hb hbR]

private theorem match_axis_iff (m : Match A A' s) (x y : neighbourhood A s)
  (j : Fin 2) (u v : ZMod R) (u' v' : ZMod R')
    (hu : u.val = (![x.val.1.val, x.val.2.val] : Fin 2 → ℕ) j)
    (hv : v.val = (![y.val.1.val, y.val.2.val] : Fin 2 → ℕ) j)
    (hu' : u' = ((m.sign j * (u.val : ℤ) + m.shift j : ℤ) : ZMod R'))
    (hv' : v' = ((m.sign j * (v.val : ℤ) + m.shift j : ℤ) : ZMod R'))
    (d : ℤ) (hd : d = 0 ∨ d = 1) :
    v = u + (d : ZMod R) ↔ v' = u' + ((m.sign j * d : ℤ) : ZMod R') := by
  have hc : ∀ {Q : ℕ} [NeZero Q] (a : ZMod Q), ((a.val : ℤ) : ZMod Q) = a := by
    intro Q _ a
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hu', hv', Int.cast_add, Int.cast_add, add_right_comm,
    add_right_cancel_iff, ← Int.cast_add]
  simp only [← mul_add (m.sign j), Int.cast_mul]
  have hunit : IsUnit (m.sign j : ZMod R') := by
    rcases m.sign_ok j with hh | hh <;> simp [hh]
  rw [hunit.mul_right_inj]
  cases he : m.sameGrid
  · have h1 := inner_axis m he x j
    have h2 := inner_axis m he y j
    dsimp only at h1 h2
    rw [← hu] at h1
    rw [← hv] at h2
    have hle := match_le m
    have h₀ : (((u.val : ℤ) + d : ℤ) : ZMod R) = u + (d : ZMod R) := by
      simp
    conv_lhs => rw [← h₀, ← hc v]
    exact (cast_add_iff (R := R) (a := v.val) (b := (u.val : ℤ) + d)
      (by omega) (by omega) (by omega) (by omega)).trans
      (cast_add_iff (R := R') (a := v.val) (b := (u.val : ℤ) + d)
        (by omega) (by omega) (by omega) (by omega)).symm
  · obtain rfl := m.same_side he
    simp only [Int.cast_add, hc]

/-- A block step is transported even if both blocks lie on the boundary of the match. -/
theorem match_unit_iff (m : Match A A' s) (x y : neighbourhood A s)
    (i : Fin 2) (δ : ℤ) (hδ : δ = 0 ∨ δ = 1) :
    y.val = x.val + offs R (δ • unit i) ↔
      (m.equiv y).val = (m.equiv x).val + offs R' (turn m.sign (δ • unit i)) := by
  obtain ⟨x₁, x₂⟩ := match_coord m x
  obtain ⟨y₁, y₂⟩ := match_coord m y
  fin_cases i
  · simpa [Prod.ext_iff, offs, unit, turn] using
      and_congr (match_axis_iff m x y 0 _ _ _ _ rfl rfl x₁ y₁ δ hδ)
        (match_axis_iff m x y 1 _ _ _ _ rfl rfl x₂ y₂ 0 (Or.inl rfl))
  · simpa [Prod.ext_iff, offs, unit, turn] using
      and_congr (match_axis_iff m x y 0 _ _ _ _ rfl rfl x₁ y₁ 0 (Or.inl rfl))
        (match_axis_iff m x y 1 _ _ _ _ rfl rfl x₂ y₂ δ hδ)

private theorem cell_eq_iff {g : Grid} (hg : g.Legal) {a b : ZMod g.fine}
    {B C : ZMod g.coarse} {o p : ℕ} (ha : Cell g a B o) (hb : Cell g b C p) :
    b = a ↔ C = B ∧ p = o := by
  constructor
  · rintro rfl
    exact cell_unique hg hb ha
  · rintro ⟨rfl, rfl⟩
    exact cell_inj hb ha

private theorem cell_succ_iff {g : Grid} (hg : g.Legal) {a b : ZMod g.fine}
    {B C : ZMod g.coarse} {o p : ℕ} (ha : Cell g a B o) (hb : Cell g b C p) :
    b = a + 1 ↔ (C = B ∧ p = o + 1) ∨ (C = B + 1 ∧ p = 0 ∧ o + 1 = g.width B.val) := by
  constructor
  · rintro rfl
    by_cases h : o + 1 < g.width B.val
    · exact Or.inl (cell_unique hg hb ((cell_succ hg ha).1 h))
    · have hh : o + 1 = g.width B.val := by have := ha.1; omega
      obtain ⟨hc, hp⟩ := cell_unique hg hb ((cell_succ hg ha).2 hh)
      exact Or.inr ⟨hc, hp, hh⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, h⟩)
    · exact cell_inj hb ((cell_succ hg ha).1 hb.1)
    · exact cell_inj hb ((cell_succ hg ha).2 h)

private theorem fine_axis_iff {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal)
    {a b : ZMod g.fine} {a' b' : ZMod g'.fine} {B C : ZMod g.coarse}
    {B' C' : ZMod g'.coarse} {o p : ℕ} {σ δ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hδ : δ = 0 ∨ δ = 1) (ha : Cell g a B o) (hb : Cell g b C p)
    (ha' : Cell g' a' B' (FineMatch.flip σ (g.width B.val) o))
    (hb' : Cell g' b' C' (FineMatch.flip σ (g.width C.val) p))
    (wB : g.width B.val = g'.width B'.val) (wC : g.width C.val = g'.width C'.val)
    (hB0 : C = B ↔ C' = B') (hB1 : C = B + 1 ↔ C' = B' + (σ : ZMod g'.coarse)) :
    b = a + (δ : ZMod g.fine) ↔ b' = a' + ((σ * δ : ℤ) : ZMod g'.fine) := by
  have ho := ha.1
  have hp := hb.1
  rcases hδ with rfl | rfl
  · simp only [Int.cast_zero, mul_zero, add_zero, cell_eq_iff hg ha hb,
      cell_eq_iff hg' ha' hb']
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨hB0.mp rfl, rfl⟩
    · rintro ⟨h, he⟩
      obtain rfl := hB0.mpr h
      refine ⟨rfl, ?_⟩
      rcases hσ with rfl | rfl <;> simp [FineMatch.flip] at he
      · exact he
      · omega
  · simp only [Int.cast_one, mul_one, cell_succ_iff hg ha hb]
    rcases hσ with rfl | rfl
    · rw [Int.cast_one, cell_succ_iff hg' ha' hb']
      simp only [Int.cast_one] at hB1
      simp only [FineMatch.flip, ite_true, ← wB, ← hB0, ← hB1]
    · have hturn : ∀ {Q : ℕ} (u v : ZMod Q), v = u + ((-1 : ℤ) : ZMod Q) ↔ u = v + 1 := by
        intro Q u v
        rw [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg, eq_sub_iff_add_eq, eq_comm]
      rw [hturn, cell_succ_iff hg' hb' ha']
      rw [hturn] at hB1
      simp only [FineMatch.flip, show (-1 : ℤ) ≠ 1 by decide, ite_false, ← wC] at *
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨h, rfl, he⟩)
        · exact Or.inl ⟨(hB0.mp rfl).symm, by omega⟩
        · exact Or.inr ⟨hB1.mp h, by omega, by omega⟩
      · rintro (⟨h, he⟩ | ⟨h, h₁, h₂⟩)
        · obtain rfl := hB0.mpr h.symm
          exact Or.inl ⟨rfl, by omega⟩
        · exact Or.inr ⟨hB1.mpr h, by omega, by omega⟩

/-- A fine unit step is transported between any two sites of the matched blocks. -/
theorem fine_unit_iff {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {s : ℕ}
    {m : Match A A' s} {P : RulePatchMap g.index id g'.index id m}
    (hg : g.Legal) (hg' : g'.Legal) (hP : P.GridOffsets)
    (x y : {x : g.X // g.index x ∈ neighbourhood A s}) (i : Fin 2) :
    y.val = x.val + offs g.fine (unit i) ↔
      (P.fine y).val = (P.fine x).val + offs g'.fine (turn m.sign (unit i)) := by
  let X : neighbourhood A s := ⟨g.index x.val, x.property⟩
  let Y : neighbourhood A s := ⟨g.index y.val, y.property⟩
  have xco := match_coord m X
  have yco := match_coord m Y
  rw [← P.fine_block x] at xco
  rw [← P.fine_block y] at yco
  obtain ⟨xa, xb⟩ := cell_index hg x.val
  obtain ⟨ya, yb⟩ := cell_index hg y.val
  obtain ⟨xw₁, xw₂, xa', xb'⟩ := fine_cell hg hg' hP x
  obtain ⟨yw₁, yw₂, ya', yb'⟩ := fine_cell hg hg' hP y
  have h₁ (d : ℤ) (hd : d = 0 ∨ d = 1) :
      y.val.1 = x.val.1 + (d : ZMod g.fine) ↔
        (P.fine y).val.1 = (P.fine x).val.1 + ((m.sign 0 * d : ℤ) : ZMod g'.fine) := by
    have h0 := match_axis_iff m X Y 0 _ _ _ _ rfl rfl xco.1 yco.1 0 (Or.inl rfl)
    have h1 := match_axis_iff m X Y 0 _ _ _ _ rfl rfl xco.1 yco.1 1 (Or.inr rfl)
    simp only [Int.cast_zero, mul_zero, add_zero] at h0
    simp only [Int.cast_one, mul_one] at h1
    exact fine_axis_iff hg hg' (m.sign_ok 0) hd xa ya xa' ya' xw₁ yw₁ h0 h1
  have h₂ (d : ℤ) (hd : d = 0 ∨ d = 1) :
      y.val.2 = x.val.2 + (d : ZMod g.fine) ↔
        (P.fine y).val.2 = (P.fine x).val.2 + ((m.sign 1 * d : ℤ) : ZMod g'.fine) := by
    have h0 := match_axis_iff m X Y 1 _ _ _ _ rfl rfl xco.2 yco.2 0 (Or.inl rfl)
    have h1 := match_axis_iff m X Y 1 _ _ _ _ rfl rfl xco.2 yco.2 1 (Or.inr rfl)
    simp only [Int.cast_zero, mul_zero, add_zero] at h0
    simp only [Int.cast_one, mul_one] at h1
    exact fine_axis_iff hg hg' (m.sign_ok 1) hd xb yb xb' yb' xw₂ yw₂ h0 h1
  fin_cases i
  · simpa [Prod.ext_iff, offs, unit, turn] using and_congr (h₁ 1 (Or.inr rfl)) (h₂ 0 (Or.inl rfl))
  · simpa [Prod.ext_iff, offs, unit, turn] using and_congr (h₁ 0 (Or.inl rfl)) (h₂ 1 (Or.inr rfl))

end SigmaModel.HistoryObservationMatch
