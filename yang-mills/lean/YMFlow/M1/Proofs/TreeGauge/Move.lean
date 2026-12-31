module

public import YMFlow.M1.Proofs.TreeGauge.Lists
public import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Misc.Misc01

/-!
# TreeGauge: moving a link towards the tree by one plaquette

For `i < l` and `z_m = 0` for `m > l`, `z_l ≠ 0`: the loop holonomy of `(o + z, i)` is the loop holonomy
of the link with `|z_l|` decreased by one, multiplied by a conjugate of a plaquette holonomy or its inverse.
-/

public section

noncomputable section

namespace YMFlow.M1.TreeGauge

open YMFlow

variable {R : Type} [CommRing R] {N : ℕ}

theorem pathPt_upd_le (o : Pt R) (z : Pt ℤ) (l : Dir) (t : ℤ) (k : ℕ) (hk : k ≤ (l : ℕ)) :
    pathPt o (Function.update z l t) k = pathPt o z k :=
  pathPt_congr o fun m hm => by
    have hne : m ≠ l := by
      intro h
      subst h
      omega
    simp [hne]

theorem pathProd_upd {G : Type} [Group G] (U : Link R → G) (o : Pt R) (z : Pt ℤ) (l : Dir)
    (hz : ∀ m, l < m → z m = 0) : ∃ P : G, ∀ t : ℤ,
      pathProd U o (Function.update z l t) = P * segProd U (pathPt o z l) l t := by
  have hc := pathPt_upd_le o z l
  obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by
    fin_cases l <;> simp
  · refine ⟨1, fun t => ?_⟩
    have h0 := hc t 0 (by simp)
    simp [pathProd, hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), segProd_zero, h0,
      Function.update]
  · refine ⟨segProd U (pathPt o z 0) 0 (z 0), fun t => ?_⟩
    have h0 := hc t 0 (by simp)
    have h1 := hc t 1 (by simp)
    simp [pathProd, hz 2 (by decide), hz 3 (by decide), segProd_zero, h0, h1, Function.update]
  · refine ⟨segProd U (pathPt o z 0) 0 (z 0) * segProd U (pathPt o z 1) 1 (z 1), fun t => ?_⟩
    have h0 := hc t 0 (by simp)
    have h1 := hc t 1 (by simp)
    have h2 := hc t 2 (by simp)
    simp [pathProd, hz 3 (by decide), segProd_zero, h0, h1, h2, Function.update]
  · refine ⟨segProd U (pathPt o z 0) 0 (z 0) * segProd U (pathPt o z 1) 1 (z 1) *
      segProd U (pathPt o z 2) 2 (z 2), fun t => ?_⟩
    have h0 := hc t 0 (by simp)
    have h1 := hc t 1 (by simp)
    have h2 := hc t 2 (by simp)
    have h3 := hc t 3 (by simp)
    simp [pathProd, h0, h1, h2, h3, Function.update]

theorem offPt_tail (z : Pt ℤ) (l : Dir) (hz : ∀ m, l < m → z m = 0) : Lib.Graphs.offPt z ((l : ℕ) + 1) = z := by
  funext a
  by_cases h : (a : ℕ) < (l : ℕ) + 1
  · simp [Lib.Graphs.offPt, h]
  · have : l < a := by
      rw [Fin.lt_def]
      omega
    simp [Lib.Graphs.offPt, h, hz a this]

theorem pt_tail (o : Pt R) (z : Pt ℤ) (l : Dir) (hz : ∀ m, l < m → z m = 0) :
    o + cst z = pathPt o z l + ((z l : ℤ) : R) • unit l := by
  rw [← pathPt_succ, pathPt_eq, offPt_tail z l hz]

theorem pathPt_add_unit (o : Pt R) (z : Pt ℤ) (i l : Dir) (hil : i < l) :
    pathPt o (z + unit i) l = pathPt o z l + unit i := by
  rw [pathPt_eq, pathPt_eq, add_assoc, ← cst_unit (R := R) i, ← cst_add]
  congr 2
  funext a
  by_cases ha : a = i
  · subst ha
    have : (a : ℕ) < (l : ℕ) := hil
    simp [Lib.Graphs.offPt, Lib.Misc.unit_apply, this]
  · simp [Lib.Graphs.offPt, Lib.Misc.unit_apply, ha]

theorem pathPt_upd (o : Pt R) (z : Pt ℤ) (l : Dir) (t : ℤ) :
    pathPt o (Function.update z l t) l = pathPt o z l :=
  pathPt_upd_le o z l t l le_rfl

theorem unit_add_apply_ne (z : Pt ℤ) (i l : Dir) (hli : l ≠ i) : (z + (unit i : Pt ℤ)) l = z l := by
  simp [Lib.Misc.unit_apply, hli]

theorem update_add_unit (z : Pt ℤ) (i l : Dir) (hli : l ≠ i) (v : ℤ) :
    Function.update z l v + unit i = Function.update (z + unit i) l v := by
  funext a
  by_cases ha : a = l
  · subst ha
    simp [Lib.Misc.unit_apply, hli]
  · simp [ha]

theorem update_self_eq (z : Pt ℤ) (l : Dir) : Function.update z l (z l) = z :=
  Function.update_eq_self l z

theorem tail_update (z : Pt ℤ) (l : Dir) (hz : ∀ m, l < m → z m = 0) (v : ℤ) :
    ∀ m, l < m → Function.update z l v m = 0 := fun m hm => by
  have : m ≠ l := ne_of_gt hm
  simp [this, hz m hm]

/-- The loop of `(o + z, i)` for `z_l > 0` (`z_m = 0` for `m > l > i`), from that of `z_l - 1`. -/
theorem loopHol_move_pos (U : Field R (SU N)) (o : Pt R) (z : Pt ℤ) (i l : Dir) (hil : i < l)
    (hz : ∀ m, l < m → z m = 0) :
    ∃ q : SU N, loopHol U o z i =
      q * (hol U (o + cst (Function.update z l (z l - 1)), ⟨(i, l), hil⟩))⁻¹ * q⁻¹ *
        loopHol U o (Function.update z l (z l - 1)) i := by
  have hli : l ≠ i := ne_of_gt hil
  have hz1 : ∀ m, l < m → (z + (unit i : Pt ℤ)) m = 0 := fun m hm => by
    have : m ≠ i := ne_of_gt (lt_trans hil hm)
    simp [hz m hm, Lib.Misc.unit_apply, this]
  obtain ⟨P, hP⟩ := pathProd_upd U o z l hz
  obtain ⟨P1, hP1⟩ := pathProd_upd U o (z + unit i) l hz1
  have hzl := unit_add_apply_ne z i l hli
  have A1 : pathProd U o z = P * segProd U (pathPt o z l) l (z l) := by
    have := hP (z l)
    rwa [update_self_eq] at this
  have A2 : pathProd U o (z + unit i) = P1 * segProd U (pathPt o z l + unit i) l (z l) := by
    have := hP1 (z l)
    rwa [← hzl, update_self_eq, hzl, pathPt_add_unit o z i l hil] at this
  have A3 := hP (z l - 1)
  have A4 : pathProd U o (Function.update z l (z l - 1) + unit i) =
      P1 * segProd U (pathPt o z l + unit i) l (z l - 1) := by
    rw [update_add_unit z i l hli, hP1, pathPt_add_unit o z i l hil]
  have T1 := pt_tail o z l hz
  have T2 := pt_tail o (Function.update z l (z l - 1)) l (tail_update z l hz _)
  rw [pathPt_upd, Function.update_self] at T2
  set b := pathPt o z l with hb
  have S1 := segProd_step U b l (z l - 1)
  have S2 := segProd_step U (b + unit i) l (z l - 1)
  rw [sub_add_cancel] at S1 S2
  have Y1 : b + ((z l : ℤ) : R) • unit l = b + ((z l - 1 : ℤ) : R) • unit l + unit l := by
    rw [pt_step, sub_add_cancel]
  have Y2 : b + unit i + ((z l - 1 : ℤ) : R) • unit l =
      b + ((z l - 1 : ℤ) : R) • unit l + unit i := by
    rw [add_right_comm]
  refine ⟨P * segProd U b l (z l - 1), ?_⟩
  have L1 : loopHol U o z i = (P * (segProd U b l (z l - 1) *
      U (b + ((z l - 1 : ℤ) : R) • unit l, l))) *
      U (b + ((z l - 1 : ℤ) : R) • unit l + unit l, i) *
      (P1 * (segProd U (b + unit i) l (z l - 1) *
        U (b + ((z l - 1 : ℤ) : R) • unit l + unit i, l)))⁻¹ := by
    unfold loopHol
    rw [A1, A2, S1, S2, Y2]
    show _ * U (o + cst z, i) * _ = _
    rw [T1, Y1]
  have L2 : loopHol U o (Function.update z l (z l - 1)) i =
      (P * segProd U b l (z l - 1)) * U (b + ((z l - 1 : ℤ) : R) • unit l, i) *
      (P1 * segProd U (b + unit i) l (z l - 1))⁻¹ := by
    unfold loopHol
    rw [A3, A4]
    show _ * U (o + cst (Function.update z l (z l - 1)), i) * _ = _
    rw [T2]
  rw [L1, L2, T2]
  simp only [hol]
  group

/-- The loop of `(o + z, i)` for `z_l < 0` (`z_m = 0` for `m > l > i`), from that of `z_l + 1`. -/
theorem loopHol_move_neg (U : Field R (SU N)) (o : Pt R) (z : Pt ℤ) (i l : Dir) (hil : i < l)
    (hz : ∀ m, l < m → z m = 0) :
    ∃ q : SU N, loopHol U o z i =
      q * (hol U (o + cst z, ⟨(i, l), hil⟩)) * q⁻¹ *
        loopHol U o (Function.update z l (z l + 1)) i := by
  have hli : l ≠ i := ne_of_gt hil
  have hz1 : ∀ m, l < m → (z + (unit i : Pt ℤ)) m = 0 := fun m hm => by
    have : m ≠ i := ne_of_gt (lt_trans hil hm)
    simp [hz m hm, Lib.Misc.unit_apply, this]
  obtain ⟨P, hP⟩ := pathProd_upd U o z l hz
  obtain ⟨P1, hP1⟩ := pathProd_upd U o (z + unit i) l hz1
  have hzl := unit_add_apply_ne z i l hli
  have A1 : pathProd U o z = P * segProd U (pathPt o z l) l (z l) := by
    have := hP (z l)
    rwa [update_self_eq] at this
  have A2 : pathProd U o (z + unit i) = P1 * segProd U (pathPt o z l + unit i) l (z l) := by
    have := hP1 (z l)
    rwa [← hzl, update_self_eq, hzl, pathPt_add_unit o z i l hil] at this
  have A3 := hP (z l + 1)
  have A4 : pathProd U o (Function.update z l (z l + 1) + unit i) =
      P1 * segProd U (pathPt o z l + unit i) l (z l + 1) := by
    rw [update_add_unit z i l hli, hP1, pathPt_add_unit o z i l hil]
  have T1 := pt_tail o z l hz
  have T2 := pt_tail o (Function.update z l (z l + 1)) l (tail_update z l hz _)
  rw [pathPt_upd, Function.update_self] at T2
  set b := pathPt o z l with hb
  have S1 := segProd_step' U b l (z l)
  have S2 := segProd_step' U (b + unit i) l (z l)
  have Y1 : b + ((z l + 1 : ℤ) : R) • unit l = b + ((z l : ℤ) : R) • unit l + unit l := by
    rw [pt_step]
  have Y2 : b + unit i + ((z l : ℤ) : R) • unit l =
      b + ((z l : ℤ) : R) • unit l + unit i := by
    rw [add_right_comm]
  refine ⟨P * segProd U b l (z l + 1) * (U (b + ((z l : ℤ) : R) • unit l, l))⁻¹, ?_⟩
  have L1 : loopHol U o z i = (P * (segProd U b l (z l + 1) *
      (U (b + ((z l : ℤ) : R) • unit l, l))⁻¹)) *
      U (b + ((z l : ℤ) : R) • unit l, i) *
      (P1 * (segProd U (b + unit i) l (z l + 1) *
        (U (b + ((z l : ℤ) : R) • unit l + unit i, l))⁻¹))⁻¹ := by
    unfold loopHol
    rw [A1, A2, S1, S2, Y2]
    show _ * U (o + cst z, i) * _ = _
    rw [T1]
  have L2 : loopHol U o (Function.update z l (z l + 1)) i =
      (P * segProd U b l (z l + 1)) * U (b + ((z l : ℤ) : R) • unit l + unit l, i) *
      (P1 * segProd U (b + unit i) l (z l + 1))⁻¹ := by
    unfold loopHol
    rw [A3, A4]
    show _ * U (o + cst (Function.update z l (z l + 1)), i) * _ = _
    rw [T2, Y1]
  rw [L1, L2]
  simp only [hol]
  rw [T1]
  group

end YMFlow.M1.TreeGauge
