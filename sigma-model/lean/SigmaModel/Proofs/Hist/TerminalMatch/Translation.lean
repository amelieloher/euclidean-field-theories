module

public import SigmaModel.Proofs.Hist.TerminalMatch.PatchRestrict
public import SigmaModel.Proofs.Moves.FineMatch.Squares

/-!
# A match between different grids is a translation, P2:L971–978, L1463

All signs are one and the changed set has a margin, so nothing in the matched neighbourhood is
cut. Hence bonds, and squares about any centre, are carried by the translation, also about
centres near the boundary of the neighbourhood. Used for HistoryTerminalMatch.
-/

public section

open SigmaModel.Compact SigmaModel.FineMatch

namespace SigmaModel.HistoryTerminalMatch

/-- The representatives of the coordinates of a site. -/
private def coord {R : ℕ} (y : Site R R) : ℤ × ℤ := ((y.1.val : ℤ), (y.2.val : ℤ))

private theorem eq_add_offs_coord {R : ℕ} [NeZero R] (y z : Site R R) :
    z = y + offs R (coord z - coord y) := by
  apply Prod.ext <;> simp [offs, coord]

private theorem val_add_int {R : ℕ} [NeZero R] (a : ZMod R) (k : ℤ) (h0 : 0 ≤ (a.val : ℤ) + k)
    (h1 : (a.val : ℤ) + k < R) : (((a + (k : ZMod R)).val : ℕ) : ℤ) = a.val + k := by
  have h : a + (k : ZMod R) = (((a.val : ℤ) + k : ℤ) : ZMod R) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [h, ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]

private theorem box_induction {ρ : ℕ} {P : ℤ × ℤ → Prop} (h0 : P 0)
    (hs : ∀ w e : ℤ × ℤ, e.1.natAbs + e.2.natAbs = 1 → w.1.natAbs ≤ ρ → w.2.natAbs ≤ ρ →
      (w + e).1.natAbs ≤ ρ → (w + e).2.natAbs ≤ ρ → P w → P (w + e)) :
    ∀ w : ℤ × ℤ, w.1.natAbs ≤ ρ → w.2.natAbs ≤ ρ → P w := by
  suffices H : ∀ (k : ℕ) (w : ℤ × ℤ), w.1.natAbs + w.2.natAbs = k → w.1.natAbs ≤ ρ →
      w.2.natAbs ≤ ρ → P w from fun w => H _ w rfl
  intro k
  induction k with
  | zero =>
    intro w hw _ _
    have : w = 0 := Prod.ext (by simp; omega) (by simp; omega)
    rwa [this]
  | succ k ih =>
    intro w hw h1 h2
    obtain ⟨e, he, hk, b1, b2⟩ : ∃ e : ℤ × ℤ, e.1.natAbs + e.2.natAbs = 1 ∧
        (w - e).1.natAbs + (w - e).2.natAbs = k ∧ (w - e).1.natAbs ≤ ρ ∧
        (w - e).2.natAbs ≤ ρ := by
      by_cases h : w.1 = 0
      · refine ⟨(0, w.2.sign), ?_, ?_, ?_, ?_⟩ <;>
          rcases lt_trichotomy w.2 0 with g | g | g <;>
          simp [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, g] <;> omega
      · refine ⟨(w.1.sign, 0), ?_, ?_, ?_, ?_⟩ <;>
          rcases lt_trichotomy w.1 0 with g | g | g <;>
          simp [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, g] <;> omega
    have hwe : w - e + e = w := sub_add_cancel w e
    rw [← hwe]
    exact hs _ _ he b1 b2 (by rwa [hwe]) (by rwa [hwe]) (ih _ hk b1 b2)

section

variable {R R' : ℕ} [NeZero R] [NeZero R'] {A : Finset (Site R R)} {A' : Finset (Site R' R')}
  {l : ℕ} (m : Match A A' l) (hm : m.sameGrid = false)
include hm

/-- No point of the matched neighbourhood lies on the cut. -/
private theorem interior {y : Site R R} (hy : y ∈ neighbourhood A l) :
    (1 ≤ y.1.val ∧ y.1.val + 2 ≤ R) ∧ 1 ≤ y.2.val ∧ y.2.val + 2 ≤ R := by
  obtain ⟨a, ha, hd⟩ := mem_nbhd.mp hy
  unfold siteDist at hd
  have h0 := m.margin a ha 0 (Or.inl hm)
  have h1 := m.margin a ha 1 (Or.inl hm)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  have b0 := val_near (R := R) (q := l) (u := y.1) (v := a.1) (by omega) (by omega) (by omega)
  have b1 := val_near (R := R) (q := l) (u := y.2) (v := a.2) (by omega) (by omega) (by omega)
  omega

private theorem coord_unit {y : Site R R} (hy : y ∈ neighbourhood A l) (e : ℤ × ℤ)
    (h1 : e.1.natAbs ≤ 1) (h2 : e.2.natAbs ≤ 1) : coord (y + offs R e) = coord y + e := by
  have h := interior m hm hy
  apply Prod.ext
  · exact val_add_int y.1 e.1 (by omega) (by omega)
  · exact val_add_int y.2 e.2 (by omega) (by omega)

/-- The match moves differences by the identity. -/
private theorem equiv_diff (y z : neighbourhood A l) :
    (m.equiv z).val = (m.equiv y).val + offs R' (coord z.val - coord y.val) := by
  obtain ⟨y1, y2⟩ := match_coord m y
  obtain ⟨z1, z2⟩ := match_coord m z
  have s0 := (m.cross hm).2 0
  have s1 := (m.cross hm).2 1
  apply Prod.ext
  · simp only [offs, coord, Prod.fst_add, Prod.fst_sub, y1, z1, s0]
    push_cast
    ring
  · simp only [offs, coord, Prod.snd_add, Prod.snd_sub, y2, z2, s1]
    push_cast
    ring

/-- A neighbour in the target comes from the neighbour in the same direction. -/
private theorem coord_step (hR : 3 ≤ R') (y z : neighbourhood A l) (w : ℤ × ℤ)
    (w1 : w.1.natAbs ≤ 1) (w2 : w.2.natAbs ≤ 1) (hd : siteDist y.val z.val = 1)
    (he : (m.equiv z).val = (m.equiv y).val + offs R' w) :
    coord z.val = coord y.val + w := by
  have hy := interior m hm y.property
  have hd' : siteDist z.val y.val = 1 := by rwa [Bg.PathGeometry.dist_comm]
  unfold siteDist at hd'
  have b0 := val_near (R := R) (q := 1) (u := z.val.1) (v := y.val.1) (by omega) (by omega)
    (by omega)
  have b1 := val_near (R := R) (q := 1) (u := z.val.2) (v := y.val.2) (by omega) (by omega)
    (by omega)
  have hc := add_left_cancel ((equiv_diff m hm y z).symm.trans he)
  have key (a b : ℤ) (h : (a : ZMod R') = (b : ZMod R')) (hab : (b - a).natAbs < 3) : a = b := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
    omega
  apply Prod.ext
  · have := key _ _ (congrArg Prod.fst hc) (by simp only [coord, Prod.fst_sub]; omega)
    simp only [coord, Prod.fst_sub, Prod.fst_add] at this ⊢
    omega
  · have := key _ _ (congrArg Prod.snd hc) (by simp only [coord, Prod.snd_sub]; omega)
    simp only [coord, Prod.snd_sub, Prod.snd_add] at this ⊢
    omega

/-- Bonds are carried in their direction. -/
theorem equiv_step (y z : neighbourhood A l) (i : Fin 2) (h : z.val = y.val + step R R i) :
    (m.equiv z).val = (m.equiv y).val + step R' R' i := by
  have hc : coord z.val = coord y.val + unit i := by
    rw [h, ← offs_unit]
    refine coord_unit m hm y.property _ ?_ ?_ <;> fin_cases i <;> simp [unit]
  rw [equiv_diff m hm y z, hc, add_sub_cancel_left, offs_unit]

/-- And the converse. -/
theorem step_of_equiv_step (hR : 3 ≤ R') (y z : neighbourhood A l) (i : Fin 2)
    (h : (m.equiv z).val = (m.equiv y).val + step R' R' i) : z.val = y.val + step R R i := by
  have hd : siteDist y.val z.val = 1 := by
    refine (m.adjacency y z).mp ?_
    rw [h, ← offs_unit, Bg.PathGeometry.dist_comm, siteDist_add_offs] <;>
      fin_cases i <;> simp [unit] <;> omega
  have hc := coord_step m hm hR y z (unit i) (by fin_cases i <;> simp [unit])
    (by fin_cases i <;> simp [unit]) hd (by rwa [offs_unit])
  conv_lhs => rw [eq_add_offs_coord y.val z.val]
  rw [hc, add_sub_cancel_left, offs_unit]

private theorem walk_source {ρ : ℕ} (x : neighbourhood A l)
    (hb : ball x.val ρ ⊆ neighbourhood A l) :
    ∀ w : ℤ × ℤ, w.1.natAbs ≤ ρ → w.2.natAbs ≤ ρ →
      x.val + offs R w ∈ neighbourhood A l ∧ coord (x.val + offs R w) = coord x.val + w := by
  have mem (w : ℤ × ℤ) (w1 : w.1.natAbs ≤ ρ) (w2 : w.2.natAbs ≤ ρ) :
      x.val + offs R w ∈ neighbourhood A l :=
    hb ((mem_ball_iff_offs _ _ _).mpr ⟨w, w1, w2, rfl⟩)
  intro w w1 w2
  refine ⟨mem w w1 w2, ?_⟩
  refine box_induction (ρ := ρ) (P := fun w => coord (x.val + offs R w) = coord x.val + w)
    (by simp [offs_zero]) (fun w e he w1 w2 _ _ ih => ?_) w w1 w2
  rw [offs_add, ← add_assoc, coord_unit m hm (mem w w1 w2) e (by omega) (by omega), ih,
    add_assoc]

private theorem walk_target (hR : 3 ≤ R') {ρ : ℕ} (x : neighbourhood A l)
    (hb : ball (m.equiv x).val ρ ⊆ neighbourhood A' l) :
    ∀ w : ℤ × ℤ, w.1.natAbs ≤ ρ → w.2.natAbs ≤ ρ →
      x.val + offs R w ∈ neighbourhood A l ∧ coord (x.val + offs R w) = coord x.val + w := by
  refine box_induction (ρ := ρ) (P := fun w => x.val + offs R w ∈ neighbourhood A l ∧
    coord (x.val + offs R w) = coord x.val + w) ?_ ?_
  · simp [offs_zero]
  · intro w e he _ _ w1 w2 ⟨hz, hc⟩
    have ht : (m.equiv x).val + offs R' (w + e) ∈ neighbourhood A' l :=
      hb ((mem_ball_iff_offs _ _ _).mpr ⟨w + e, w1, w2, rfl⟩)
    let z : neighbourhood A l := ⟨x.val + offs R w, hz⟩
    let z₂ := m.equiv.symm ⟨_, ht⟩
    have hmz : (m.equiv z).val = (m.equiv x).val + offs R' w := by
      rw [equiv_diff m hm x z]
      change _ + offs R' (coord (x.val + offs R w) - coord x.val) = _
      rw [hc, add_sub_cancel_left]
    have hmz₂ : (m.equiv z₂).val = (m.equiv z).val + offs R' e := by
      simp only [z₂, Equiv.apply_symm_apply]
      rw [hmz, offs_add, add_assoc]
    have hd : siteDist z.val z₂.val = 1 := by
      refine (m.adjacency z z₂).mp ?_
      rw [hmz₂, Bg.PathGeometry.dist_comm, siteDist_add_offs _ _ (by omega) (by omega), he]
    have hc₂ := coord_step m hm hR z z₂ e (by omega) (by omega) hd hmz₂
    have hz₂ : z₂.val = x.val + offs R (w + e) := by
      conv_lhs => rw [eq_add_offs_coord z.val z₂.val]
      rw [hc₂, add_sub_cancel_left, offs_add, ← add_assoc]
    rw [← hz₂]
    refine ⟨z₂.property, ?_⟩
    rw [hc₂]
    change coord (x.val + offs R w) + e = _
    rw [hc, add_assoc]

/-- A square about a centre of the neighbourhood is carried as soon as it lies inside, on one
side or on the other. -/
theorem ball_copy (hR : 3 ≤ R') {ρ : ℕ} (x : neighbourhood A l)
    (hb : ball x.val ρ ⊆ neighbourhood A l ∨ ball (m.equiv x).val ρ ⊆ neighbourhood A' l) :
    ∀ w : ℤ × ℤ, w.1.natAbs ≤ ρ → w.2.natAbs ≤ ρ →
      ∃ h : x.val + offs R w ∈ neighbourhood A l,
        (m.equiv ⟨_, h⟩).val = (m.equiv x).val + offs R' w := by
  intro w w1 w2
  obtain ⟨h, hc⟩ : x.val + offs R w ∈ neighbourhood A l ∧
      coord (x.val + offs R w) = coord x.val + w :=
    hb.elim (fun hb => walk_source m hm x hb w w1 w2)
      (fun hb => walk_target m hm hR x hb w w1 w2)
  refine ⟨h, ?_⟩
  rw [equiv_diff m hm x ⟨_, h⟩, hc, add_sub_cancel_left]

end

end SigmaModel.HistoryTerminalMatch

end
