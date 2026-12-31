module

public import SigmaModel.Proofs.Tilt.PathBoxes.Children
public import SigmaModel.Proofs.Moves.FineMatch.Squares

/-! # Ancestors of translated windows for TiltPathGain (P2:L5721–5726) -/

public section

open SigmaModel.Compact SigmaModel.Tilt

namespace SigmaModel.TiltPathGain

private theorem fold_reference (s : Schedule) (i : ℕ) (a : ℕ × ℕ) (m : ℕ)
    (hm : i + m ≤ s.J) :
    (List.range m).foldl (fun q k =>
      let l := i + k
      let r := s.sideAt true l - s.L * s.sideAt true (l + 1)
      (axisIndex s.L r q.1, axisIndex s.L r q.2)) a =
      (a.1 / s.L^m, a.2 / s.L^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hr : s.sideAt true (i + m) - s.L * s.sideAt true (i + m + 1) = 0 :=
      Nat.sub_eq_zero_of_le (PathBoxes.sideAt_step s ⟨i + m, by omega⟩).le
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp [hr, axisIndex, Nat.div_div_eq_div_mul, pow_succ]

/-- On reference grids the ancestor is coordinatewise division by the ratio of the sides. -/
theorem ancestor_reference (s : Schedule) (i j : Fin (s.J+1)) (hij : i ≤ j)
    (x : s.LevelSite true i) :
    Cal.ancestor s true i j x =
      (((x.1.val / s.L^(j.val-i.val) : ℕ) : ZMod (s.sideAt true j)),
        ((x.2.val / s.L^(j.val-i.val) : ℕ) : ZMod (s.sideAt true j))) := by
  have h₁ : i.val ≤ j.val := hij
  have h₂ := j.isLt
  unfold Cal.ancestor
  dsimp only
  rw [fold_reference _ _ _ _ (by omega)]

/-- Taking the parent commutes with translation in coordinates scaled by the side ratio. -/
theorem quotient_intCast {R d f : ℕ} [NeZero f] (hside : f = d * R)
    (hR : 0 < R) (hd : 0 < d) (x a : ℤ) :
    (((((d : ℤ) * x + a : ℤ) : ZMod f).val / d : ℕ) : ZMod R) =
      ((x + a / d : ℤ) : ZMod R) := by
  let w : ℤ := x + a / d
  let y : ℤ := w % (R : ℤ)
  let v : ℤ := (d : ℤ) * y + a % (d : ℤ)
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hR' : (0 : ℤ) < R := by exact_mod_cast hR
  have hy0 : 0 ≤ y := Int.emod_nonneg _ hR'.ne'
  have hyR : y < R := Int.emod_lt_of_pos _ hR'
  have ha0 := Int.emod_nonneg a hd'.ne'
  have had := Int.emod_lt_of_pos a hd'
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hvc : v < f := by
    have hm := mul_le_mul_of_nonneg_left (show y + 1 ≤ (R : ℤ) by omega) hd'.le
    rw [hside, Nat.cast_mul]
    dsimp [v]
    linarith
  have hcast : (((d : ℤ) * x + a : ℤ) : ZMod f) = (v : ZMod f) := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
    have hw := Int.emod_add_mul_ediv w R
    have ha := Int.emod_add_mul_ediv a d
    refine ⟨-(w / (R : ℤ)), ?_⟩
    rw [hside, Nat.cast_mul]
    dsimp only [v]
    change y + (R : ℤ) * (w / R) = x + a / d at hw
    linear_combination (d : ℤ) * hw + ha
  rw [hcast]
  have hv : (((v : ZMod f).val / d : ℕ) : ℤ) = y := by
    rw [Int.natCast_ediv, ZMod.val_intCast, Int.emod_eq_of_lt hv0 hvc]
    dsimp only [v]
    rw [add_comm, Int.add_mul_ediv_left _ _ hd'.ne', Int.ediv_eq_zero_of_lt ha0 had, zero_add]
  calc
    _ = ((y : ℤ) : ZMod R) := by rw [← hv, Int.cast_natCast]
    _ = _ := ZMod.intCast_mod w R

private theorem div_abs_bound {a : ℤ} {d N : ℕ} (hd : 0 < d)
    (ha : -(N : ℤ) ≤ a ∧ a ≤ N) : (a / (d : ℤ)).natAbs ≤ N := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have h₁ := (Int.le_ediv_iff_mul_le hd').mpr (show -(N : ℤ) * d ≤ a by
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ N by positivity) (show (0 : ℤ) ≤ d - 1 by omega), ha.1])
  have h₂ := (Int.ediv_le_ediv hd' ha.2).trans (Int.ediv_le_self _ (Int.natCast_nonneg N))
  omega

/-- The projection of a translated offset stays within twice the offset radius of its anchor. -/
theorem ancestor_placed_dist (s : Schedule) (hs : s.Valid) (l : Fin (s.J+1))
    (x : s.LevelSite true (Fin.last s.J)) {a : Site 0 0} {N : ℕ} (ha : a ∈ offsetBox N) :
    siteDist (Cal.ancestor s true l (Fin.last s.J) (placed s.L (s.J-l.val) x a)) x ≤ 2*N := by
  let d := s.L^(s.J-l.val)
  let R := s.sideAt true s.J
  have hL : 0 < s.L := (Nat.zero_lt_succ 1).trans_le hs.2.1
  have hd : 0 < d := pow_pos hL _
  let := s.levelNeZero hs true l
  let : NeZero (s.sideAt true (Fin.last s.J)) := s.levelNeZero hs true (Fin.last s.J)
  let : NeZero R := s.levelNeZero hs true (Fin.last s.J)
  have hR : 0 < R := Nat.pos_of_ne_zero (NeZero.ne _)
  have hside : s.sideAt true l = d * R := by
    dsimp [d, R, Schedule.sideAt, referenceSide]
    simp [mul_comm]
  rw [ancestor_reference s l _ (Fin.le_last _)]
  change siteDist
    (((((d * x.1.val : ℕ) : ZMod (s.sideAt true l)) + (a.1.valMinAbs : ZMod _)).val / d : ℕ),
      ((((d * x.2.val : ℕ) : ZMod (s.sideAt true l)) + (a.2.valMinAbs : ZMod _)).val / d : ℕ)) x ≤ _
  have coord (u : ZMod R) (b : ℤ) :
      (((((d*u.val : ℕ) : ZMod (s.sideAt true l)) + (b : ZMod _)).val / d : ℕ) : ZMod R)
        = u + ((b / d : ℤ) : ZMod R) := by
    have h := quotient_intCast hside hR hd (u.val : ℤ) b
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ← Nat.cast_mul,
      ZMod.natCast_zmod_val] using h
  rw [coord, coord]
  obtain ⟨h₁, h₂⟩ := (PathBoxes.mem_offsetBox_iff N a.1 a.2).mp ha
  refine (FineMatch.siteDist_add_offs_le x (a.1.valMinAbs / d, a.2.valMinAbs / d)).trans ?_
  exact (Nat.add_le_add (div_abs_bound hd h₁) (div_abs_bound hd h₂)).trans_eq (by omega)

end SigmaModel.TiltPathGain
