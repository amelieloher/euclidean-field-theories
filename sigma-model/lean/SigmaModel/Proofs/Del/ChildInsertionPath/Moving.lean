module

public import SigmaModel.Proofs.Del.ChildInsertionPath.Tame

/-!
# The moving centre and scale, P2:L4031–4041

The centre of the profile moves from the child face to the parent corner while its scale moves
from `s` to `L s`. This file gives the bounds on the argument of the unit profile, and the exact
insertion on the constant field at each time.
-/

public section

namespace SigmaModel.DelChildInsertionPath

open Compact Del

/-- The radius of the square which contains the support of the moving profile. -/
@[expose] noncomputable def radA (c : Consts) (s : ℝ) : ℕ := Nat.ceil (5 * c.L * c.D * s / 2)

/-- The scale of the profile at time `t`. -/
@[expose] def moveScale (c : Consts) (s t : ℝ) : ℝ := s * (1 + t * (c.L - 1))

/-- The argument of the unit profile at time `t`, at the site `x` seen from the corner `q`. -/
@[expose] noncomputable def movePoint {R : ℕ} (c : Consts) (s : ℝ) (q x : Site R R)
    (a : ℤ × ℤ) (t : ℝ) : E2 :=
  (moveScale c s t)⁻¹ • (faceOffset q x - (1 - t) • ivec a)

/-- An exact insertion on the constant field which agrees with `z` on the flattened square. -/
structure Exact (c : Consts) (s : ℝ) (g : Grid) (U : Config g.X 3 → ℝ) (p : g.Y) (b : Sph 3)
    (z w : Config g.X 3) : Prop where
  energy : |spinEnergy c.tests U w - spinEnergy c.tests U (fun _ => b) - 4 * Real.pi| ≤ c.eps / 4
  chords : ∀ e : Bond g.fine, chord w e ≤ c.theta
  far : ∀ x, ¬ Near (refineCorner g p) (radA c s) x → w x = b
  inner : ∀ x, Near (refineCorner g p) (radO c s) x → w x = z x

theorem norm_faceOffset_ge {R : ℕ} [NeZero R] {c x : Site R R} {ρ : ℕ}
    (h : ¬ Near c ρ x) : (ρ : ℝ) + 1 / 2 ≤ ‖faceOffset c x‖ := by
  have key (m : ℤ) (hm : ρ < m.natAbs) : (ρ : ℝ) + 1 / 2 ≤ |(m : ℝ) + 1 / 2| := by
    have h1 : (ρ : ℝ) + 1 ≤ |(m : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast hm
    have h2 := abs_sub_abs_le_abs_add ((m : ℝ)) (1 / 2)
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h2
    linarith
  have coord (i : Fin 2) : |faceOffset c x i| ≤ ‖faceOffset c x‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ _
  rcases not_and_or.mp h with h | h
  · refine (key _ (not_le.mp h)).trans ?_
    have e : faceOffset c x 0 = ((x.1 - c.1).valMinAbs : ℝ) + 1 / 2 := by
      simp [faceOffset, faceSite]
    rw [← e]
    exact coord 0
  · refine (key _ (not_le.mp h)).trans ?_
    have e : faceOffset c x 1 = ((x.2 - c.2).valMinAbs : ℝ) + 1 / 2 := by
      simp [faceOffset, faceSite]
    rw [← e]
    exact coord 1

theorem exactInsert_coe {ψ : ℝ → ℝ} {D A : ℝ} {frame : Sph 3 → Sph 3}
    (hf : Del.IsFrame frame) (hψ : ProfileFacts ψ D A) {R : ℕ} [NeZero R] {t : ℝ} (ht : 0 < t)
    (p : Site R R) (offset : E2) (b : Sph 3) (v : Sph 2) (sign : Fin 2) (x : Site R R) :
    (exactInsert ψ (D * t) t frame p offset b v sign (fun _ => b) x : Amb 3) =
      wvec ψ D frame b v sign (t⁻¹ • (faceOffset p x - offset)) := by
  unfold exactInsert
  split_ifs with h
  · have hn : ‖wvec ψ D frame b v sign (t⁻¹ • (faceOffset p x - offset))‖ = 1 :=
      norm_wvec hf hψ _ _ _ _
    have h0 : wvec ψ D frame b v sign (t⁻¹ • (faceOffset p x - offset)) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
    dsimp only
    rw [profileAt_eq_wvec ht, dite_eq_left h0]
    change hat _ = _
    exact hat_of_unit hn
  · refine (wvec_pole hψ b v sign ?_).symm
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_eq_div, le_div_iff₀ ht]
    linarith

theorem shift_offset {R : ℕ} [NeZero R] {c q x : Site R R} {ρ σ : ℕ}
    (hq : Near c ρ q) (hx : Near c σ x) (h : 2 * (ρ + (ρ + σ)) < R) :
    faceOffset q x = faceOffset c x - ivec (offs c q) := by
  have h1 := offs_add hq (near_trans (near_symm hq) hx) h
  rw [faceOffset_eq, faceOffset_eq, h1, add_comm, faceSite_add, add_sub_cancel_right]

theorem norm_ivec_block {a : ℤ × ℤ} {L : ℕ} (h : a.1.natAbs ≤ L ∧ a.2.natAbs ≤ L) :
    ‖ivec a‖ ≤ 2 * L := by
  refine (norm_ivec_le _).trans ?_
  have h1 : (a.1.natAbs : ℝ) ≤ L := by exact_mod_cast h.1
  have h2 : (a.2.natAbs : ℝ) ≤ L := by exact_mod_cast h.2
  linarith

section

variable {c : Consts} {s : ℝ} (hc : c.Good) (hL : Large c s)
include hc hL

theorem side_facts : (10 : ℝ) ≤ c.L ∧ 100 * (c.L : ℝ) ≤ c.L * c.D * s := by
  have h1 : (10 : ℝ) ≤ c.L := by exact_mod_cast hc.L
  refine ⟨h1, ?_⟩
  rw [mul_assoc, mul_comm (100 : ℝ)]
  exact mul_le_mul_of_nonneg_left (d_large hc hL) (by linarith)

theorem radA_bounds :
    5 * (c.L * c.D * s) / 2 ≤ radA c s ∧ (radA c s : ℝ) ≤ 5 * (c.L * c.D * s) / 2 + 1 := by
  have h1 := Ld_large hc hL
  have h2 := d_large hc hL
  have e : 5 * c.L * c.D * s / 2 = 5 * (c.L * c.D * s) / 2 := by ring
  unfold radA
  rw [e]
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by linarith)).le⟩

theorem radA_succ_le : radA c s + 1 ≤ radO c s := by
  have h1 := Ld_large hc hL
  have h2 := d_large hc hL
  have h3 := (radA_bounds hc hL).2
  have h4 := (radO_bounds hc hL).1
  have key : ((radA c s + 1 : ℕ) : ℝ) ≤ radO c s := by
    push_cast
    linarith
  exact_mod_cast key

theorem moveScale_bounds {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    s ≤ moveScale c s t ∧ moveScale c s t ≤ c.L * s := by
  have hs := scale_pos hc hL
  have hL10 := (side_facts hc hL).1
  constructor
  · exact le_mul_of_one_le_right hs.le
      (le_add_of_nonneg_right (mul_nonneg ht.1 (by linarith)))
  · have h1 : t * ((c.L : ℝ) - 1) ≤ 1 * (c.L - 1) :=
      mul_le_mul_of_nonneg_right ht.2 (by linarith)
    rw [mul_comm (c.L : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) hs.le

variable {R : ℕ} [NeZero R] {q x : Site R R} {a : ℤ × ℤ}
  (ha : a.1.natAbs ≤ c.L ∧ a.2.natAbs ≤ c.L)
include ha

/-- Far from the corner the profile is at its pole, P2:L4040. -/
theorem movePoint_far {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hx : ¬ Near q (radA c s) x) :
    2 * c.D ≤ ‖movePoint c s q x a t‖ := by
  have hs := scale_pos hc hL
  obtain ⟨hL10, hL100⟩ := side_facts hc hL
  obtain ⟨hstlo, hsthi⟩ := moveScale_bounds hc hL ht
  have h1 : 5 * (c.L * c.D * s) / 2 ≤ ‖faceOffset q x‖ := by
    have h2 := norm_faceOffset_ge hx
    have h3 := (radA_bounds hc hL).1
    linarith
  have h2 : ‖(1 - t) • ivec a‖ ≤ 2 * c.L := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])).trans (norm_ivec_block ha)
  have h3 := norm_sub_norm_le (faceOffset q x) ((1 - t) • ivec a)
  have hst0 : 0 < moveScale c s t := hs.trans_le hstlo
  unfold movePoint
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hst0.le, inv_mul_eq_div, le_div_iff₀ hst0]
  have h4 : 2 * c.D * moveScale c s t ≤ 2 * (c.L * c.D * s) := by
    have h5 := mul_le_mul_of_nonneg_left hsthi (show (0 : ℝ) ≤ 2 * c.D by linarith [hc.D])
    linarith
  linarith

omit ha in
theorem movePoint_bond {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (e : Bond R) {ρ : ℕ}
    (h : Near q ρ e.1) (hR : 2 * (ρ + 1) < R) :
    ‖movePoint c s q e.tip a t - movePoint c s q e.1 a t‖ ≤ 1 / s := by
  have hs := scale_pos hc hL
  have hstlo := (moveScale_bounds hc hL ht).1
  have hst0 : 0 < moveScale c s t := hs.trans_le hstlo
  have e' : movePoint c s q e.tip a t - movePoint c s q e.1 a t =
      (moveScale c s t)⁻¹ • (faceOffset q e.tip - faceOffset q e.1) := by
    unfold movePoint
    module
  rw [e', norm_smul, norm_inv, Real.norm_of_nonneg hst0.le, one_div]
  exact (mul_le_of_le_one_right (inv_nonneg.mpr hst0.le)
    (norm_faceOffset_bond e h hR)).trans (inv_anti₀ hs hstlo)

omit [NeZero R] in
/-- The speed of the argument of the profile. -/
theorem movePoint_speed {t u : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hx : Near q (radO c s) x) :
    ‖movePoint c s q x a t - movePoint c s q x a u‖ ≤
      (12 * c.L ^ 2 * c.D + 2 * c.L) * |t - u| := by
  have hs := scale_pos hc hL
  obtain ⟨hL10, hL100⟩ := side_facts hc hL
  have hstlo := (moveScale_bounds hc hL ht).1
  have hsulo := (moveScale_bounds hc hL hu).1
  have hst0 : 0 < moveScale c s t := hs.trans_le hstlo
  have hsu0 : 0 < moveScale c s u := hs.trans_le hsulo
  have hD := hc.D
  have ha2 := norm_ivec_block ha
  have e : movePoint c s q x a t - movePoint c s q x a u =
      ((moveScale c s t)⁻¹ - (moveScale c s u)⁻¹) • (faceOffset q x - (1 - t) • ivec a) +
        (moveScale c s u)⁻¹ • ((t - u) • ivec a) := by
    unfold movePoint
    module
  have k1 : ‖(moveScale c s t)⁻¹ - (moveScale c s u)⁻¹‖ ≤ (c.L - 1) / s * |t - u| := by
    have e1 : (moveScale c s t)⁻¹ - (moveScale c s u)⁻¹ =
        (moveScale c s u - moveScale c s t) / (moveScale c s t * moveScale c s u) :=
      inv_sub_inv hst0.ne' hsu0.ne'
    have e2 : moveScale c s u - moveScale c s t = s * (c.L - 1) * (u - t) := by
      unfold moveScale
      ring
    rw [e1, e2, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hst0 hsu0), abs_mul,
      abs_of_nonneg (mul_nonneg hs.le (by linarith)), abs_sub_comm]
    have h4 : s * s ≤ moveScale c s t * moveScale c s u :=
      mul_le_mul hstlo hsulo hs.le hst0.le
    refine (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hs.le (by linarith))
      (abs_nonneg _)) (mul_pos hs hs) h4).trans_eq ?_
    field_simp
  have k2 : ‖faceOffset q x - (1 - t) • ivec a‖ ≤ 12 * (c.L * c.D * s) := by
    have h4 : ‖(1 - t) • ivec a‖ ≤ 2 * c.L := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])).trans ha2
    have h5 := norm_faceOffset_le hx
    have h6 := (radO_bounds hc hL).2
    refine (norm_sub_le _ _).trans ?_
    linarith
  have k3 : ‖(moveScale c s u)⁻¹ • ((t - u) • ivec a)‖ ≤ 2 * c.L * |t - u| := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hsu0.le, norm_smul, Real.norm_eq_abs]
    have h4 : (moveScale c s u)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [hL.hundred])
    refine (mul_le_of_le_one_left (by positivity) h4).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ha2 (abs_nonneg _)
  have k4 : ‖((moveScale c s t)⁻¹ - (moveScale c s u)⁻¹) •
      (faceOffset q x - (1 - t) • ivec a)‖ ≤ 12 * c.L ^ 2 * c.D * |t - u| := by
    rw [norm_smul]
    refine (mul_le_mul k1 k2 (norm_nonneg _)
      (mul_nonneg (div_nonneg (by linarith) hs.le) (abs_nonneg _))).trans ?_
    have e1 : (c.L - 1) / s * |t - u| * (12 * (c.L * c.D * s)) =
        12 * ((c.L - 1) * c.L) * c.D * |t - u| := by
      field_simp
    rw [e1]
    have h4 : ((c.L : ℝ) - 1) * c.L ≤ c.L ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h4 (by norm_num)) (by linarith)) (abs_nonneg _)
  rw [e, add_mul]
  exact (norm_add_le _ _).trans (add_le_add k4 k3)

end

/-! ### The exact insertion at time `t` -/

private theorem natAbs_round_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {m : ℤ} {L : ℕ}
    (hm : m.natAbs ≤ L) : (round ((1 - t) * m)).natAbs ≤ L + 1 := by
  have h1 := abs_sub_round ((1 - t) * m)
  have h2 : |(1 - t) * (m : ℝ)| ≤ L := by
    rw [abs_mul, abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1])).trans ?_
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hm
  have h3 : |(round ((1 - t) * m) : ℝ)| ≤ L + 1 := by
    have h4 := abs_sub_abs_le_abs_sub ((round ((1 - t) * m) : ℤ) : ℝ) ((1 - t) * m)
    rw [abs_sub_comm ((round ((1 - t) * m) : ℤ) : ℝ)] at h4
    linarith
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at h3
  exact_mod_cast h3

/-- A site near the moving centre, with the remaining offset of length at most one. -/
private theorem exists_centre {R : ℕ} [NeZero R] (q : Site R R) {a : ℤ × ℤ} {L : ℕ}
    (ha : a.1.natAbs ≤ L ∧ a.2.natAbs ≤ L) (hR : 2 * (L + 1) < R) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ w : Site R R, Near q (L + 1) w ∧ ‖(1 - t) • ivec a - ivec (offs q w)‖ ≤ 1 := by
  set n : ℤ × ℤ := (round ((1 - t) * a.1), round ((1 - t) * a.2)) with hn
  have hn1 : n.1.natAbs ≤ L + 1 := natAbs_round_le ht ha.1
  have hn2 : n.2.natAbs ≤ L + 1 := natAbs_round_le ht ha.2
  set w : Site R R := (q.1 + (n.1 : ZMod R), q.2 + (n.2 : ZMod R)) with hw
  have hoffs : offs q w = n := by
    refine Prod.ext ?_ ?_
    · change (w.1 - q.1).valMinAbs = n.1
      rw [hw]
      dsimp only
      rw [add_sub_cancel_left, valMinAbs_intCast_of_small _ (by omega)]
    · change (w.2 - q.2).valMinAbs = n.2
      rw [hw]
      dsimp only
      rw [add_sub_cancel_left, valMinAbs_intCast_of_small _ (by omega)]
  refine ⟨w, near_of_cast n.1 n.2 (by simp [hw]) (by simp [hw]) hn1 hn2, ?_⟩
  have e : (1 - t) • ivec a - ivec (offs q w) =
      WithLp.toLp 2 ![(1 - t) * a.1 - n.1, (1 - t) * a.2 - n.2] := by
    rw [hoffs]
    ext i
    fin_cases i <;> simp [ivec]
  rw [e]
  refine (norm_toLp_two_le _ _).trans ?_
  have h1 := abs_sub_round ((1 - t) * a.1)
  have h2 := abs_sub_round ((1 - t) * a.2)
  simp only [hn]
  linarith

variable {c : Consts} {s : ℝ} {g : Grid} {φ ψ : ℝ → ℝ} {frame : Sph 3 → Sph 3}
  {U : Config g.X 3 → ℝ} {K : Matrix g.X g.X ℝ} {Sstar : Config g.Y 3 → Config g.X 3}

/-- The exact insertion at time `t` on the constant field, P2:L4031–4040. -/
theorem exists_exact (hc : c.Good) (hL : Large c s) (hd : Data c s g φ ψ frame U K Sstar)
    (hf : Del.IsFrame frame) (hψ : ProfileFacts ψ c.D c.A) (p : g.Y) (b : Sph 3) (v : Sph 2)
    (sign : Fin 2) {a : ℤ × ℤ} (ha : a.1.natAbs ≤ c.L ∧ a.2.natAbs ≤ c.L) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : Config g.X 3)
    (hz : ∀ x, Near (refineCorner g p) (radO c s) x → (z x : Amb 3) =
      wvec ψ c.D frame b v sign (movePoint c s (refineCorner g p) x a t)) :
    ∃ w, Exact c s g U p b z w := by
  have hs := scale_pos hc hL
  obtain ⟨hL10, hL100⟩ := side_facts hc hL
  obtain ⟨hstlo, hsthi⟩ := moveScale_bounds hc hL ht
  set c0 := refineCorner g p with hc0
  set st := moveScale c s t with hst
  have hst0 : 0 < st := hs.trans_le hstlo
  have hAO := radA_succ_le hc hL
  have hOB := radO_succ_le hc hL
  have hRB := radB_lt hc hL hd
  have hLB : c.L + 1 ≤ radB c s := by
    have h1 := (radB_bounds hc hL).1
    have key : ((c.L + 1 : ℕ) : ℝ) ≤ radB c s := by
      push_cast
      linarith
    exact_mod_cast key
  obtain ⟨q, hqc, hoffn⟩ := exists_centre (R := g.fine) c0 ha (by omega) ht
  set offset : E2 := (1 - t) • ivec a - ivec (offs c0 q) with hoffset
  set w := exactInsert ψ (c.D * st) st frame q offset b v sign (fun _ => b) with hw
  have wcoe (x : g.X) : (w x : Amb 3) =
      wvec ψ c.D frame b v sign (st⁻¹ • (faceOffset q x - offset)) :=
    exactInsert_coe hf hψ hst0 q offset b v sign x
  have wfar (x : g.X) (hx : ¬ Near c0 (radA c s) x) : w x = b := by
    refine Subtype.ext ?_
    rw [wcoe]
    refine wvec_pole hψ _ _ _ ?_
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hst0.le, inv_mul_eq_div, le_div_iff₀ hst0]
    by_contra hlt
    rw [not_le] at hlt
    have h4 : 2 * c.D * st ≤ 2 * (c.L * c.D * s) := by
      have h5 := mul_le_mul_of_nonneg_left hsthi (show (0 : ℝ) ≤ 2 * c.D by linarith [hc.D])
      linarith
    have h1 : ‖faceOffset q x‖ ≤ 2 * (c.L * c.D * s) + 1 := by
      have h2 := norm_sub_norm_le (faceOffset q x) offset
      linarith
    have h2 : Near q (Nat.ceil (2 * (c.L * c.D * s) + 2)) x := by
      refine near_of_norm_faceOffset h1 ?_
      have := Nat.le_ceil (2 * (c.L * c.D * s) + 2)
      linarith
    refine hx (near_mono (near_trans hqc h2) ?_)
    have h3 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * (c.L * c.D * s) + 2 by linarith)
    have h6 := (radA_bounds hc hL).1
    have key : ((c.L + 1 + Nat.ceil (2 * (c.L * c.D * s) + 2) : ℕ) : ℝ) ≤ radA c s := by
      push_cast
      linarith
    exact_mod_cast key
  have wchord (e : Bond g.fine) : chord w e ≤ c.theta := by
    refine le_trans ?_ hL.theta
    have hA := hc.A
    have hkc : c.A / s ≤ c.kc / s := by
      refine div_le_div_of_nonneg_right ?_ hs.le
      refine le_trans ?_ (k_facts hc).2.2.2.2.2.2.1
      unfold Consts.kp
      linarith
    refine le_trans ?_ hkc
    unfold chord
    by_cases hn : ¬ Near c0 (radA c s) e.1 ∧ ¬ Near c0 (radA c s) e.tip
    · rw [wfar _ hn.1, wfar _ hn.2, sub_self, norm_zero]
      exact div_nonneg hA.le hs.le
    have h1 : Near c0 (radB c s) e.1 := by
      rcases not_and_or.mp hn with h | h <;> rw [not_not] at h
      · exact near_mono h (by omega)
      · exact near_mono (near_trans h (near_symm (near_tip e))) (by omega)
    have h2 : Near q (c.L + 1 + radB c s) e.1 := near_trans (near_symm hqc) h1
    have hb1 := norm_faceOffset_bond e h2 (by omega)
    rw [wcoe, wcoe]
    refine (norm_wvec_sub hf hψ _ _ _ _ _).trans ?_
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv,
      Real.norm_of_nonneg hst0.le, norm_sub_rev, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (inv_nonneg.mpr hst0.le) hb1).trans
      (inv_anti₀ hs hstlo)) hA.le
  refine ⟨w, hd.energy st hstlo hsthi q offset hoffn b v sign, wchord, wfar,
    fun x hx => Subtype.ext ?_⟩
  rw [wcoe, hz x hx]
  have h1 : faceOffset q x = faceOffset c0 x - ivec (offs c0 q) :=
    shift_offset hqc (near_mono hx (show radO c s ≤ radB c s by omega)) (by omega)
  have e : faceOffset q x - offset = faceOffset c0 x - (1 - t) • ivec a := by
    rw [h1, hoffset]
    abel
  unfold movePoint
  rw [e]

end SigmaModel.DelChildInsertionPath
