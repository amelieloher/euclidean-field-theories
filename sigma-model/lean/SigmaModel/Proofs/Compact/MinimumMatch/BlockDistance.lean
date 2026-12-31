module

public import SigmaModel.Proofs.Compact.MinimumMatch.GridGeometry

/-! Fine distances in terms of block distances, P2:L1068–1074. -/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact Bg Bg.PathGeometry

/-- A site map with bounded displacement of each positive bond is Lipschitz for graph distance. -/
theorem graph_lipschitz_of_steps {R R' : ℕ} (f : Site R R → Site R' R') (B : ℕ)
    (hs : ∀ x μ, siteDist (f x) (f (x + step R R μ)) ≤ B) (x y : Site R R) :
    siteDist (f x) (f y) ≤ B * siteDist x y := by
  let z := centeredSite (y - x)
  have hstep (a : Site R R) (u : Fin 2 × Bool) :
      siteDist (f a) (f (a + reduceSite R R (signedStep u))) ≤ B := by
    rw [reduce_signed]
    rcases u with ⟨i, b⟩
    cases b
    · simp only [Bool.false_eq_true, ite_false, ← sub_eq_add_neg]
      rw [dist_comm]
      have h := hs (a - step R R i) i
      rwa [sub_add_cancel] at h
    · simpa using hs a i
  let vertex (j : ℕ) := x + reduceSite R R (pathOffset z j)
  have hpath : ∀ j ≤ (coordinatePath z).length,
      siteDist (f x) (f (vertex j)) ≤ B * j := by
    intro j
    induction j with
    | zero =>
      have he : vertex 0 = x := by
        simp [vertex, offset_zero, reduceSite, ← Prod.zero_eq_mk]
      simp [he, siteDist]
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hj' : j < (coordinatePath z).length := by omega
      have he : vertex (j + 1) = vertex j +
          reduceSite R R (signedStep ((coordinatePath z).get ⟨j, hj'⟩)) := by
        dsimp only [vertex]
        rw [offset_succ z ⟨j, hj'⟩]
        simp [reduceSite, add_assoc]
      rw [he, Nat.mul_succ]
      exact (dist_triangle _ _ _).trans (Nat.add_le_add hprev (hstep _ _))
  have h := hpath _ le_rfl
  dsimp only [vertex, z] at h
  rwa [offset_end, reduce_centered, add_sub_cancel, path_length] at h

/-- The first site in a cut block. -/
@[expose] def blockOrigin (g : Grid) (Y : g.Y) : g.X :=
  (axisStart g.L g.remainder Y.1.val, axisStart g.L g.remainder Y.2.val)

private theorem start_next (L r y : ℕ) :
    axisStart L r (y + 1) - axisStart L r y ≤ L + 1 := by
  unfold axisStart
  rw [Nat.mul_succ]
  omega

private theorem block_origin_dist (g : Grid) (hg : g.Legal) (x : g.X) :
    siteDist (blockOrigin g (g.index x)) x ≤ 2 * (g.L + 1) := by
  have h0 := partition_index g hg x 0
  have h1 := partition_index g hg x 1
  simp only [ite_true, one_ne_zero, ite_false] at h0 h1
  let v : Lattice := ![(x.1.val : ℤ) - axisStart g.L g.remainder (g.index x).1.val,
    (x.2.val : ℤ) - axisStart g.L g.remainder (g.index x).2.val]
  have hv : reduceSite g.fine g.fine v = x - blockOrigin g (g.index x) := by
    apply Prod.ext <;> simp [v, reduceSite, blockOrigin]
  have h := dist_le_of_reduce _ _ v hv
  have h0' := start_next g.L g.remainder (g.index x).1.val
  have h1' := start_next g.L g.remainder (g.index x).2.val
  simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have ha : ((x.1.val : ℤ) - axisStart g.L g.remainder (g.index x).1.val).natAbs ≤ g.L + 1 := by
    omega
  have hb : ((x.2.val : ℤ) - axisStart g.L g.remainder (g.index x).2.val).natAbs ≤ g.L + 1 := by
    omega
  omega

private theorem axis_origin_step (g : Grid) (hg : g.Legal) (a : ZMod g.coarse) :
    ∃ d : ℕ, d ≤ g.L + 1 ∧
      (axisStart g.L g.remainder (a + 1).val : ZMod g.fine) =
        (axisStart g.L g.remainder a.val : ZMod g.fine) + (d : ZMod g.fine) := by
  have hc : 1 < g.coarse := by have := hg.1; omega
  let : Fact (1 < g.coarse) := ⟨hc⟩
  have ha := ZMod.val_lt a
  rw [ZMod.val_add, ZMod.val_one]
  by_cases hw : a.val + 1 < g.coarse
  · rw [Nat.mod_eq_of_lt hw]
    let d := axisStart g.L g.remainder (a.val + 1) - axisStart g.L g.remainder a.val
    have hd : axisStart g.L g.remainder a.val ≤ axisStart g.L g.remainder (a.val + 1) := by
      unfold axisStart
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_succ _))
        (min_le_min_right _ (Nat.le_succ _))
    refine ⟨d, start_next _ _ _, ?_⟩
    rw [← Nat.cast_add]
    exact congrArg (fun a : ℕ => (a : ZMod g.fine)) (Nat.add_sub_of_le hd).symm
  · have hEq : a.val + 1 = g.coarse := by omega
    let d := axisStart g.L g.remainder g.coarse - axisStart g.L g.remainder a.val
    have hd : axisStart g.L g.remainder a.val ≤ axisStart g.L g.remainder g.coarse := by
      unfold axisStart
      exact Nat.add_le_add (Nat.mul_le_mul_left _ ha.le) (min_le_min_right _ ha.le)
    refine ⟨d, by simpa [d, ← hEq] using start_next g.L g.remainder a.val, ?_⟩
    have hf : axisStart g.L g.remainder g.coarse = g.fine := by
      unfold axisStart
      rw [min_eq_right hg.2.2.2.2]
      unfold Grid.remainder
      have := hg.2.2.1
      omega
    have hh : axisStart g.L g.remainder a.val + d = g.fine := by
      dsimp [d]
      omega
    rw [hEq, Nat.mod_self]
    rw [show axisStart g.L g.remainder 0 = 0 by simp [axisStart], Nat.cast_zero,
      ← Nat.cast_add, hh, ZMod.natCast_self]

theorem fine_dist_le (g : Grid) (hg : g.Legal) (x y : g.X) :
    siteDist x y ≤ (g.L + 1) * (siteDist (g.index x) (g.index y) + 4) := by
  have hs (Y : g.Y) (μ : Fin 2) :
      siteDist (blockOrigin g Y) (blockOrigin g (Y + step g.coarse g.coarse μ)) ≤ g.L + 1 := by
    fin_cases μ
    · obtain ⟨d, hd, he⟩ := axis_origin_step g hg Y.1
      have hv : reduceSite g.fine g.fine (![d, 0] : Lattice) =
          blockOrigin g (Y + step g.coarse g.coarse 0) - blockOrigin g Y := by
        apply Prod.ext <;> simp [reduceSite, blockOrigin, step, he]
      have h := dist_le_of_reduce _ _ _ hv
      simpa using h.trans (by simpa using hd)
    · obtain ⟨d, hd, he⟩ := axis_origin_step g hg Y.2
      have hv : reduceSite g.fine g.fine (![0, d] : Lattice) =
          blockOrigin g (Y + step g.coarse g.coarse 1) - blockOrigin g Y := by
        apply Prod.ext <;> simp [reduceSite, blockOrigin, step, he]
      have h := dist_le_of_reduce _ _ _ hv
      simpa using h.trans (by simpa using hd)
  have hmid := graph_lipschitz_of_steps (blockOrigin g) (g.L + 1) hs (g.index x) (g.index y)
  have hleft := block_origin_dist g hg x
  have hright := block_origin_dist g hg y
  rw [dist_comm] at hleft
  have h := dist_triangle x (blockOrigin g (g.index x)) y
  have h' := dist_triangle (blockOrigin g (g.index x)) (blockOrigin g (g.index y)) y
  rw [Nat.mul_add]
  omega

private theorem start_val_lt (g : Grid) (hg : g.Legal) (Y : ZMod g.coarse) :
    axisStart g.L g.remainder Y.val < g.fine := by
  have h := ZMod.val_lt Y
  have he : axisStart g.L g.remainder g.coarse = g.fine := by
    unfold axisStart
    rw [min_eq_right hg.2.2.2.2]
    unfold Grid.remainder
    have := hg.2.2.1
    omega
  rw [← he]
  unfold axisStart
  exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by have := hg.2.1; omega))
    (min_le_min_right _ h.le)

private theorem axis_origin_lower_ordered (g : Grid) (hg : g.Legal) (a b : ZMod g.coarse)
    (hab : a.val ≤ b.val) :
    g.L * (b - a).valMinAbs.natAbs ≤
      ((axisStart g.L g.remainder b.val : ZMod g.fine) -
        (axisStart g.L g.remainder a.val : ZMod g.fine)).valMinAbs.natAbs := by
  have hstart : axisStart g.L g.remainder a.val ≤ axisStart g.L g.remainder b.val := by
    unfold axisStart
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hab) (min_le_min_right _ hab)
  rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.valMinAbs_natAbs_eq_min,
    ZMod.val_sub hab, ZMod.val_sub (by
      rw [ZMod.val_natCast_of_lt (start_val_lt g hg a),
        ZMod.val_natCast_of_lt (start_val_lt g hg b)]
      exact hstart), ZMod.val_natCast_of_lt (start_val_lt g hg a),
    ZMod.val_natCast_of_lt (start_val_lt g hg b)]
  apply le_min
  · apply (Nat.mul_le_mul_left g.L (min_le_left _ _)).trans
    unfold axisStart
    rw [Nat.mul_sub_left_distrib]
    have hm := Nat.mul_le_mul_left g.L hab
    have hmi := min_le_min_right g.remainder hab
    omega
  · apply (Nat.mul_le_mul_left g.L (min_le_right _ _)).trans
    unfold axisStart
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    have hb := ZMod.val_lt b
    have hm := Nat.mul_le_mul_left g.L hab
    have hm' := Nat.mul_le_mul_left g.L hb.le
    have hl := hg.2.2.1
    have hmi := min_le_min_right g.remainder hab
    unfold Grid.remainder
    omega

private theorem axis_origin_lower (g : Grid) (hg : g.Legal) (a b : ZMod g.coarse) :
    g.L * (b - a).valMinAbs.natAbs ≤
      ((axisStart g.L g.remainder b.val : ZMod g.fine) -
        (axisStart g.L g.remainder a.val : ZMod g.fine)).valMinAbs.natAbs := by
  rcases le_total a.val b.val with h | h
  · exact axis_origin_lower_ordered g hg a b h
  · simpa only [← neg_sub a b, ZMod.natAbs_valMinAbs_neg,
      ← neg_sub (axisStart g.L g.remainder a.val : ZMod g.fine)
        (axisStart g.L g.remainder b.val : ZMod g.fine)] using
        axis_origin_lower_ordered g hg b a h

/-- The block distance is at most the fine distance divided by the block side,
up to the offsets of the two sites within their blocks. -/
theorem coarse_dist_le_fine (g : Grid) (hg : g.Legal) (x y : g.X) :
    g.L * siteDist (g.index x) (g.index y) ≤ siteDist x y + 4 * (g.L + 1) := by
  have hb : g.L * siteDist (g.index x) (g.index y) ≤
      siteDist (blockOrigin g (g.index x)) (blockOrigin g (g.index y)) := by
    unfold siteDist blockOrigin
    rw [Nat.mul_add]
    exact Nat.add_le_add (axis_origin_lower g hg (g.index y).1 (g.index x).1)
      (axis_origin_lower g hg (g.index y).2 (g.index x).2)
  have hleft := block_origin_dist g hg x
  have hright := block_origin_dist g hg y
  have h := dist_triangle (blockOrigin g (g.index x)) x (blockOrigin g (g.index y))
  have h' := dist_triangle x y (blockOrigin g (g.index y))
  rw [dist_comm y (blockOrigin g (g.index y))] at h'
  omega

end SigmaModel.CompactMinimumComparison
