module

public import SigmaModel.Proofs.Tilt.PathGain.Ancestors

/-!
# Arithmetic block averaging for CalScalarShort, P2:L5023–5036

The reference descendants have exactly the side ratio in each coordinate.
-/

public section

namespace SigmaModel.CalScalarShort

open Compact Cal Finset

variable {s : Schedule}

/-- The ratio of the sides of two levels on the reference torus. -/
theorem reference_side_ratio {i j : Fin (s.J+1)} (h : i ≤ j) :
    s.sideAt true i = s.L ^ (j.val-i.val) * s.sideAt true j := by
  have h₁ : i.val ≤ j.val := h
  have h₂ := j.isLt
  change referenceTerminal s.mesh s.R s.J s.L * s.L ^ (s.J-i.val) =
    s.L ^ (j.val-i.val) * (referenceTerminal s.mesh s.R s.J s.L * s.L ^ (s.J-j.val))
  rw [show s.J-i.val = (j.val-i.val)+(s.J-j.val) by omega, pow_add]
  ac_rfl

theorem reference_grid_remainder (hs : s.Valid) (i : Fin s.J) :
    (s.grid hs true i).remainder = 0 := by
  have h := reference_side_ratio (s := s) (i := i.castSucc) (j := i.succ)
    (Fin.le_def.mpr (Nat.le_succ _))
  change s.sideAt true i.val = s.L ^ (i.val+1-i.val) * s.sideAt true (i.val+1) at h
  simp [Grid.remainder, Schedule.grid, h]

/-- Lower corner of the descendants of a site in a coarser reference level. -/
noncomputable def referenceCorner (s : Schedule) (i j : Fin (s.J+1)) (y : s.LevelSite true j) :
    s.LevelSite true i :=
  (((s.L ^ (j.val-i.val) * y.1.val : ℕ) : ZMod (s.sideAt true i)),
    ((s.L ^ (j.val-i.val) * y.2.val : ℕ) : ZMod (s.sideAt true i)))

private theorem coord_iff {R c d : ℕ} [NeZero R] [NeZero c] (hR : R = d*c) (hd : 0 < d)
    (z : ZMod R) (y : ZMod c) :
    ((z.val / d : ℕ) : ZMod c) = y ↔ ∃ k < d, ((d * y.val + k : ℕ) : ZMod R) = z := by
  have hz : z.val / d < c := (Nat.div_lt_iff_lt_mul hd).mpr
    (by simpa only [hR, mul_comm c d] using z.val_lt)
  constructor
  · intro h
    have hy : y.val = z.val / d := by rw [← h, ZMod.val_natCast_of_lt hz]
    refine ⟨z.val % d, Nat.mod_lt _ hd, ?_⟩
    rw [hy, Nat.div_add_mod, ZMod.natCast_zmod_val]
  · rintro ⟨k, hk, h⟩
    have hlt : d * y.val + k < R := by
      have h₁ := Nat.mul_le_mul_left d (Nat.succ_le_of_lt y.val_lt)
      rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at h₁
      omega
    have hv : z.val = d * y.val + k := by rw [← h, ZMod.val_natCast_of_lt hlt]
    rw [hv, Nat.mul_add_div hd, Nat.div_eq_of_lt hk, add_zero, ZMod.natCast_zmod_val]

private theorem descendants_image (hs : s.Valid) {i j : Fin (s.J+1)} (h : i ≤ j)
    (y : s.LevelSite true j) :
    descendants s hs true i j {y} =
      let d := s.L ^ (j.val-i.val)
      (range d ×ˢ range d).image (fun ab : ℕ × ℕ =>
        referenceCorner s i j y +
          ((ab.1 : ZMod (s.sideAt true i)), (ab.2 : ZMod (s.sideAt true i)))) := by
  let := s.levelNeZero hs true i
  let := s.levelNeZero hs true j
  have hd : 0 < s.L ^ (j.val-i.val) := pow_pos (by have := hs.2.1; omega) _
  ext x
  simp only [descendants, mem_filter, mem_univ, true_and, mem_singleton,
    TiltPathGain.ancestor_reference s i j h, Prod.ext_iff,
    coord_iff (reference_side_ratio h) hd, mem_image, mem_product, mem_range, referenceCorner,
    Prod.fst_add, Prod.snd_add, Nat.cast_add]
  constructor
  · rintro ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩
    exact ⟨(a,b), ⟨ha,hb⟩, ha',hb'⟩
  · rintro ⟨⟨a,b⟩, ⟨ha,hb⟩, ha',hb'⟩
    exact ⟨⟨a,ha,ha'⟩, b,hb,hb'⟩

private theorem offsets_inj (hs : s.Valid) {i j : Fin (s.J+1)} (h : i ≤ j)
    (y : s.LevelSite true j) :
    let d := s.L ^ (j.val-i.val)
    Set.InjOn (fun ab : ℕ × ℕ =>
        referenceCorner s i j y +
          ((ab.1 : ZMod (s.sideAt true i)), (ab.2 : ZMod (s.sideAt true i))))
      (↑(range d ×ˢ range d) : Set (ℕ × ℕ)) := by
  let := s.levelNeZero hs true i
  dsimp only
  have hle : s.L ^ (j.val-i.val) ≤ s.sideAt true i := by
    rw [reference_side_ratio h]
    exact Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) (hs.2.2.2.2.2.2.2.2.1
      true j (Nat.le_of_lt_succ j.isLt)))
  intro a ha b hb e
  rw [mem_coe, mem_product, mem_range, mem_range] at ha hb
  have he := add_left_cancel e
  apply Prod.ext
  · have ee := congrArg (fun x => (x.1 : ZMod (s.sideAt true i)).val) he
    simpa only [ZMod.val_natCast_of_lt (ha.1.trans_le hle),
      ZMod.val_natCast_of_lt (hb.1.trans_le hle)] using ee
  · have ee := congrArg (fun x => (x.2 : ZMod (s.sideAt true i)).val) he
    simpa only [ZMod.val_natCast_of_lt (ha.2.trans_le hle),
      ZMod.val_natCast_of_lt (hb.2.trans_le hle)] using ee

theorem reference_descendants_card (hs : s.Valid) {i j : Fin (s.J+1)} (h : i ≤ j)
    (y : s.LevelSite true j) :
    (descendants s hs true i j {y}).card = (s.L ^ (j.val-i.val))^2 := by
  rw [descendants_image hs h, card_image_of_injOn (offsets_inj hs h y), card_product, card_range,
    pow_two]

theorem reference_average_offsets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hs : s.Valid) {i j : Fin (s.J+1)} (h : i ≤ j)
    (f : s.LevelSite true i → F) (y : s.LevelSite true j) :
    let d := s.L ^ (j.val-i.val)
    average s hs true i j f y =
      ((d : ℝ)^2)⁻¹ • ∑ a ∈ range d, ∑ b ∈ range d,
        f (referenceCorner s i j y +
          ((a : ZMod (s.sideAt true i)), (b : ZMod (s.sideAt true i)))) := by
  dsimp only
  dsimp only [average]
  rw [reference_descendants_card hs h, Nat.cast_pow, descendants_image hs h,
    sum_image (offsets_inj hs h y), sum_product]

end SigmaModel.CalScalarShort
