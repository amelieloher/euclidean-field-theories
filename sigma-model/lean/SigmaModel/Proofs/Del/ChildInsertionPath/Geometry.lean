module

public import SigmaModel.Defs.Del.Refinement
public import SigmaModel.Proofs.Del.ChildFaces.Faces
public import SigmaModel.Proofs.Del.ChildInsertionPath.Torus
public import SigmaModel.Proofs.Del.ChildInsertionPath.Profile
import SigmaModel.Proofs.Compact.GridFacts.Intervals
import SigmaModel.Proofs.Stiff.GridStrip.BlockWeight

/-!
# Lifts, child blocks and insertion values for DelChildInsertionPath (P2:L4003–4024)
-/

public section

namespace SigmaModel.DelChildInsertionPath

open Compact Del CompactGridFacts

/-! ### Lifted offsets -/

section Offsets

variable {R : ℕ} [NeZero R]

/-- The centred lift of the displacement from `c`. -/
@[expose] def offs (c x : Site R R) : ℤ × ℤ :=
  ((x.1 - c.1).valMinAbs, (x.2 - c.2).valMinAbs)

/-- An integer vector in the plane. -/
@[expose] noncomputable def ivec (v : ℤ × ℤ) : E2 := WithLp.toLp 2 ![(v.1 : ℝ), (v.2 : ℝ)]

omit [NeZero R] in
theorem faceOffset_eq (c x : Site R R) : faceOffset c x = faceSite (offs c x) := by
  unfold faceOffset offs
  rfl

theorem faceSite_add (v w : ℤ × ℤ) : faceSite (v + w) = faceSite v + ivec w := by
  ext i
  fin_cases i <;> simp [faceSite, ivec] <;> ring

theorem norm_toLp_two_le (a b : ℝ) : ‖(WithLp.toLp 2 ![a, b] : E2)‖ ≤ |a| + |b| := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg b), sq_abs a, sq_abs b]

theorem norm_ivec_le (v : ℤ × ℤ) : ‖ivec v‖ ≤ (v.1.natAbs : ℝ) + v.2.natAbs := by
  refine (norm_toLp_two_le _ _).trans_eq ?_
  simp [Nat.cast_natAbs]

omit [NeZero R] in
theorem norm_faceOffset_le {c x : Site R R} {ρ : ℕ} (h : Near c ρ x) :
    ‖faceOffset c x‖ ≤ 2 * ρ + 1 := by
  rw [faceOffset_eq]
  refine (norm_toLp_two_le _ _).trans ?_
  have key (m : ℤ) (hm : m.natAbs ≤ ρ) : |(m : ℝ) + 1 / 2| ≤ ρ + 1 / 2 := by
    have h1 : |(m : ℝ)| ≤ ρ := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast hm
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith)
  have h1 := key _ h.1
  have h2 := key _ h.2
  unfold offs
  linarith

omit [NeZero R] in
theorem natAbs_le_of_abs_le {m : ℤ} {r : ℝ} (h : |(m : ℝ) + 1 / 2| ≤ r) {ρ : ℕ}
    (hρ : r + 1 / 2 ≤ ρ) : m.natAbs ≤ ρ := by
  have h1 : |(m : ℝ)| ≤ r + 1 / 2 := by
    have := abs_sub_le ((m : ℝ)) (m + 1 / 2) 0
    rw [sub_zero, sub_zero, sub_add_cancel_left, abs_neg,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at this
    linarith
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at h1
  exact_mod_cast h1.trans hρ

omit [NeZero R] in
theorem near_of_faceOffset_coord {c x : Site R R} {r : ℝ} {ρ : ℕ}
    (h : ∀ i : Fin 2, |faceOffset c x i| ≤ r) (hρ : r + 1 / 2 ≤ ρ) : Near c ρ x := by
  have h0 := h 0
  have h1 := h 1
  simp only [faceOffset_eq, faceSite, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact ⟨natAbs_le_of_abs_le h0 hρ, natAbs_le_of_abs_le h1 hρ⟩

omit [NeZero R] in
theorem near_of_norm_faceOffset {c x : Site R R} {r : ℝ} {ρ : ℕ}
    (h : ‖faceOffset c x‖ ≤ r) (hρ : r + 1 / 2 ≤ ρ) : Near c ρ x :=
  near_of_faceOffset_coord (fun i => (PiLp.norm_apply_le (faceOffset c x) i).trans h) hρ

theorem offs_add {c p x : Site R R} {ρ σ : ℕ} (hp : Near c ρ p) (hx : Near p σ x)
    (h : 2 * (ρ + σ) < R) : offs c x = offs c p + offs p x := by
  have key (u v : ZMod R) (hu : u.valMinAbs.natAbs ≤ ρ) (hv : v.valMinAbs.natAbs ≤ σ) :
      (u + v).valMinAbs = u.valMinAbs + v.valMinAbs := by
    have e : u + v = ((u.valMinAbs + v.valMinAbs : ℤ) : ZMod R) := by
      push_cast [ZMod.coe_valMinAbs]
      ring
    rw [e, valMinAbs_intCast_of_small]
    have := Int.natAbs_add_le u.valMinAbs v.valMinAbs
    omega
  refine Prod.ext ?_ ?_
  · change (x.1 - c.1).valMinAbs = (p.1 - c.1).valMinAbs + (x.1 - p.1).valMinAbs
    rw [← key _ _ hp.1 hx.1]
    congr 1
    ring
  · change (x.2 - c.2).valMinAbs = (p.2 - c.2).valMinAbs + (x.2 - p.2).valMinAbs
    rw [← key _ _ hp.2 hx.2]
    congr 1
    ring

theorem near_tip (e : Bond R) : Near e.1 1 e.tip := by
  obtain ⟨y, i⟩ := e
  have h1 : (1 : ZMod R).valMinAbs.natAbs ≤ 1 := by
    have := natAbs_valMinAbs_intCast_le (R := R) 1
    simpa using this
  fin_cases i
  · refine ⟨?_, ?_⟩ <;> simp [Bond.tip, step, h1]
  · refine ⟨?_, ?_⟩ <;> simp [Bond.tip, step, h1]

theorem norm_faceOffset_bond {c : Site R R} {ρ : ℕ} (e : Bond R) (h : Near c ρ e.1)
    (hR : 2 * (ρ + 1) < R) : ‖faceOffset c e.tip - faceOffset c e.1‖ ≤ 1 := by
  rw [faceOffset_eq, faceOffset_eq, offs_add h (near_tip e) hR, faceSite_add,
    add_sub_cancel_left]
  have h3 : 3 ≤ R ∨ R ≤ 2 := by omega
  have h1 : (1 : ZMod R).valMinAbs = 1 := by
    have := valMinAbs_intCast_of_small (R := R) 1 (by simp; omega)
    simpa using this
  obtain ⟨y, i⟩ := e
  refine (norm_ivec_le _).trans_eq ?_
  fin_cases i <;> simp [offs, Bond.tip, step, h1]

end Offsets

/-! ### Child blocks -/

private theorem start_small (g : Grid) (y : ℕ) (hy : y < g.coarse) :
    GridStrip.start g y = axisStart g.L g.remainder y := by
  have h1 : ((y : ℤ)) / (g.coarse : ℤ) = 0 :=
    Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have h2 : (y : ℤ) % (g.coarse : ℤ) = y := Int.emod_eq_of_lt (by omega) (by omega)
  unfold GridStrip.start
  rw [h1, h2, Int.toNat_natCast, zero_mul, zero_add]

private theorem start_gap {g : Grid} (hg : g.Legal) {m n : ℤ} (h : m ≤ n) :
    (g.L : ℤ) * (n - m) ≤ GridStrip.start g n - GridStrip.start g m := by
  have hmono : Monotone fun k => GridStrip.start g k - g.L * k := by
    apply monotone_int_of_le_succ
    intro k
    have hw : g.L ≤ GridStrip.wd g k := by
      rcases GridStrip.wd_eq g k with h | h <;> omega
    rw [GridStrip.start_add_one hg, mul_add, mul_one]
    omega
  have : GridStrip.start g m - g.L * m ≤ GridStrip.start g n - g.L * n := hmono h
  rw [mul_sub]
  omega

/-- One axis of the displacement from the corner of a child block. -/
private theorem axis_lift {g : Grid} (hg : g.Legal) (y : ZMod g.coarse) (a : ZMod g.fine)
    {ρ : ℕ} (hρ : ρ / g.L + 2 ≤ g.coarse)
    (ha : (a - (axisStart g.L g.remainder y.val : ZMod g.fine)).valMinAbs.natAbs ≤ ρ) :
    ∃ k : ℤ, (axisIndex g.L g.remainder a.val : ZMod g.coarse) = y + (k : ZMod g.coarse) ∧
      k.natAbs ≤ ρ / g.L + 2 ∧
      |(a - (axisStart g.L g.remainder y.val : ZMod g.fine)).valMinAbs - g.L * k| ≤ 3 * g.L := by
  set n := (a - (axisStart g.L g.remainder y.val : ZMod g.fine)).valMinAbs with hn
  have hL : 0 < g.L := by have := hg.2.1; omega
  set z : ℤ := axisStart g.L g.remainder y.val + n with hz
  have hza : (z : ZMod g.fine) = a := by
    rw [hz, hn]
    push_cast [ZMod.coe_valMinAbs]
    ring
  set m := g.liftAxis z with hm
  have hstart := start_small g y.val (ZMod.val_lt y)
  have hlift := GridStrip.liftAxis_start hg z
  rw [← hm] at hlift
  have hwd : GridStrip.wd g m ≤ g.L + 1 := by
    rcases GridStrip.wd_eq g m with h | h <;> omega
  have hk : (m - y.val).natAbs ≤ ρ / g.L + 2 := by
    have hdiv : (m - y.val).natAbs ≤ (ρ + g.L + 1) / g.L := by
      rw [Nat.le_div_iff_mul_le hL]
      have key : (g.L : ℤ) * (m - y.val).natAbs ≤ ρ + g.L + 1 := by
        rcases le_total (y.val : ℤ) m with h | h
        · have h1 := start_gap hg h
          rw [Int.natAbs_of_nonneg (by omega)]
          omega
        · have h1 := start_gap hg h
          have e : ((m - y.val).natAbs : ℤ) = y.val - m := by omega
          rw [e]
          omega
      rw [mul_comm]
      exact_mod_cast key
    refine hdiv.trans (Nat.div_le_of_le_mul ?_)
    have h1 := Nat.lt_div_mul_add (a := ρ) hL
    have h2 := hg.2.1
    rw [mul_add, mul_comm g.L (ρ / g.L)]
    omega
  refine ⟨m - y.val, ?_, hk, ?_⟩
  · have e : m = (z / (g.fine : ℤ)) * g.coarse +
        axisIndex g.L g.remainder (z % (g.fine : ℤ)).toNat := rfl
    have hv : (z % (g.fine : ℤ)).toNat = a.val := by
      have h1 := ZMod.val_intCast (n := g.fine) z
      rw [hza] at h1
      rw [← h1, Int.toNat_natCast]
    rw [hv] at e
    push_cast [e, ZMod.natCast_self, ZMod.natCast_zmod_val]
    ring
  · have hfaces := (DelChildFaces.proof g hg).2.2 y.val z (by
      rw [← hm, abs_le]
      omega)
    have e1 : ((y.val : ℤ)) / (g.coarse : ℤ) = 0 :=
      Int.ediv_eq_zero_of_lt (by omega) (by have := ZMod.val_lt y; omega)
    have e2 : (y.val : ℤ) % (g.coarse : ℤ) = y.val :=
      Int.emod_eq_of_lt (by omega) (by have := ZMod.val_lt y; omega)
    simp only [e1, e2, zero_mul, zero_add, Int.toNat_natCast, ← hm] at hfaces
    have e3 : z - axisStart g.L g.remainder y.val - g.L * (m - y.val) =
        n - g.L * (m - y.val) := by omega
    rwa [e3] at hfaces

/-- The parent of a fine site near a child corner, with the displacement bound. -/
theorem index_lift {g : Grid} (hg : g.Legal) (p : g.Y) (x : g.X) {ρ : ℕ}
    (hρ : ρ / g.L + 2 ≤ g.coarse) (hρ' : 2 * (ρ / g.L + 2) < g.coarse)
    (hx : Near (refineCorner g p) ρ x) :
    Near p (ρ / g.L + 2) (g.index x) ∧
      |(offs (refineCorner g p) x).1 - g.L * (offs p (g.index x)).1| ≤ 3 * g.L ∧
      |(offs (refineCorner g p) x).2 - g.L * (offs p (g.index x)).2| ≤ 3 * g.L := by
  obtain ⟨k₁, e1, b1, c1⟩ := axis_lift hg p.1 x.1 hρ hx.1
  obtain ⟨k₂, e2, b2, c2⟩ := axis_lift hg p.2 x.2 hρ hx.2
  have h1 : ((g.index x).1 - p.1).valMinAbs = k₁ := by
    change ((axisIndex g.L g.remainder x.1.val : ZMod g.coarse) - p.1).valMinAbs = k₁
    rw [e1, add_sub_cancel_left, valMinAbs_intCast_of_small _ (by omega)]
  have h2 : ((g.index x).2 - p.2).valMinAbs = k₂ := by
    change ((axisIndex g.L g.remainder x.2.val : ZMod g.coarse) - p.2).valMinAbs = k₂
    rw [e2, add_sub_cancel_left, valMinAbs_intCast_of_small _ (by omega)]
  refine ⟨⟨h1 ▸ b1, h2 ▸ b2⟩, ?_, ?_⟩
  · change |(offs (refineCorner g p) x).1 - (g.L : ℤ) * ((g.index x).1 - p.1).valMinAbs| ≤ _
    rw [h1]
    exact c1
  · change |(offs (refineCorner g p) x).2 - (g.L : ℤ) * ((g.index x).2 - p.2).valMinAbs| ≤ _
    rw [h2]
    exact c2

/-- The children of a coarse face lie within one block length of the corner. -/
theorem near_of_mem_block {g : Grid} (hg : g.Legal) (p : g.Y) {x : g.X} (hx : x ∈ g.block p) :
    Near (refineCorner g p) g.L x := by
  have hp : g.index x = p := by
    simpa [Grid.block] using hx
  have key (j : Fin 2) :
      let a := if j = 0 then x.1 else x.2
      let y := if j = 0 then p.1 else p.2
      (a - (axisStart g.L g.remainder y.val : ZMod g.fine)).valMinAbs.natAbs ≤ g.L := by
    have h := partition_index g hg x j
    rw [hp] at h
    intro a y
    have h' : axisStart g.L g.remainder y.val ≤ a.val ∧
        a.val < axisStart g.L g.remainder (y.val + 1) := by
      fin_cases j <;> simpa [a, y] using h
    have hs := start_succ g y.val
    have hw : g.width y.val ≤ g.L + 1 := by
      unfold Grid.width
      split <;> omega
    have e : a - (axisStart g.L g.remainder y.val : ZMod g.fine) =
        ((a.val - axisStart g.L g.remainder y.val : ℕ) : ℤ) := by
      rw [Int.cast_natCast, Nat.cast_sub h'.1, ZMod.natCast_zmod_val]
    rw [e]
    refine (natAbs_valMinAbs_intCast_le _).trans ?_
    rw [Int.natAbs_natCast]
    omega
  exact ⟨key 0, key 1⟩

/-! ### Values of the insertion -/

/-- The profile with base `b`, phase `v` and orientation `sign`, at unit scale. -/
noncomputable def wvec (ψ : ℝ → ℝ) (D : ℝ) (frame : Sph 3 → Sph 3) (b : Sph 3) (v : Sph 2)
    (sign : Fin 2) (z : E2) : Amb 3 :=
  frameMap b (frameVector frame b v) sign (unitProfile ψ D z)

theorem wvec_eq (ψ : ℝ → ℝ) (D : ℝ) (frame : Sph 3 → Sph 3) (b : Sph 3) (v : Sph 2)
    (sign : Fin 2) (z : E2) : wvec ψ D frame b v sign z =
      frameMap b (frameVector frame b v) sign (unitProfile ψ D z) := by
  rfl

/-- The facts on the unit profile which are used. -/
structure ProfileFacts (ψ : ℝ → ℝ) (D A : ℝ) : Prop where
  unit : ∀ z, ‖unitProfile ψ D z‖ = 1
  pole : ∀ z, 2 * D ≤ ‖z‖ → unitProfile ψ D z = EuclideanSpace.single 2 1
  lip : ∀ x y, ‖unitProfile ψ D x - unitProfile ψ D y‖ ≤ A * ‖x - y‖

section

variable {ψ : ℝ → ℝ} {D A : ℝ} {frame : Sph 3 → Sph 3}

theorem profileAt_eq_wvec {s : ℝ} (hs : 0 < s) (b : Sph 3) (v : Sph 2) (sign : Fin 2) (z : E2) :
    profileAt ψ (D * s) s frame b v sign z = wvec ψ D frame b v sign (s⁻¹ • z) := by
  rw [profileAt_eq_frameMap, insertionProfile_eq_unit ψ D hs]
  rfl

variable (hf : Del.IsFrame frame) (hψ : ProfileFacts ψ D A)
include hf hψ

theorem norm_wvec (b : Sph 3) (v : Sph 2) (sign : Fin 2) (z : E2) :
    ‖wvec ψ D frame b v sign z‖ = 1 := by
  unfold wvec
  rw [norm_frameMap (norm_eq_of_mem_sphere b) (norm_frameVector hf b v)
    (inner_frameVector hf b v), hψ.unit]

omit hf in
theorem wvec_pole (b : Sph 3) (v : Sph 2) (sign : Fin 2) {z : E2} (hz : 2 * D ≤ ‖z‖) :
    wvec ψ D frame b v sign z = b := by
  unfold wvec
  rw [hψ.pole z hz, frameMap_pole]

theorem norm_wvec_sub (b : Sph 3) (v : Sph 2) (sign : Fin 2) (z z' : E2) :
    ‖wvec ψ D frame b v sign z - wvec ψ D frame b v sign z'‖ ≤ A * ‖z - z'‖ := by
  unfold wvec
  rw [frameMap_sub, norm_frameMap (norm_eq_of_mem_sphere b) (norm_frameVector hf b v)
    (inner_frameVector hf b v)]
  exact hψ.lip _ _

theorem norm_wvec_phase (b : Sph 3) (v v' : Sph 2) (sign : Fin 2) (z : E2) :
    ‖wvec ψ D frame b v sign z - wvec ψ D frame b v' sign z‖ ≤
      2 * ‖(v : Amb 2) - (v' : Amb 2)‖ := by
  unfold wvec
  have h := norm_frameMap_change (b := (b : Amb 3)) (b' := b) (a := frameVector frame b v)
    (a' := frameVector frame b v') (norm_eq_of_mem_sphere b) (norm_frameVector hf b v) sign
    (hψ.unit z)
  rwa [sub_self, norm_zero, mul_zero, add_zero, norm_frameVector_sub hf] at h

omit hf hψ in
/-- The insertion map applies the shortest rotation from the base to the profile. -/
theorem insertionMap_coe (hf : Del.IsFrame frame) (hψ : ProfileFacts ψ D A) {R : ℕ} [NeZero R]
    {s : ℝ} (hs : 0 < s) (p base : Site R R) (v : Sph 2) (sign : Fin 2) (q : Spins R 3)
    (x : Site R R) :
    (insertionMap ψ (D * s) s frame p base v sign q x : Amb 3) =
      Bg.shortestRotation (q base : Amb 3)
        (wvec ψ D frame (q base) v sign (s⁻¹ • faceOffset p x)) (q x) := by
  set w := wvec ψ D frame (q base) v sign (s⁻¹ • faceOffset p x) with hw
  have hwn : ‖w‖ = 1 := norm_wvec hf hψ _ _ _ _
  have hrot := shortestRotation_unit (q base) ⟨w, by simpa using hwn⟩
  have hn : ‖Bg.shortestRotation (q base : Amb 3) w (q x)‖ = 1 :=
    (hrot.1 _).trans (norm_eq_of_mem_sphere _)
  have h0 : Bg.shortestRotation (q base : Amb 3) w (q x) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  unfold insertionMap
  dsimp only
  rw [profileAt_eq_wvec hs, ← hw, dite_eq_left h0]
  change hat _ = _
  exact hat_of_unit hn

/-- The distance from the inserted spin to the profile is the one of the old spin to the base. -/
theorem norm_insertion_sub {R : ℕ} [NeZero R] {s : ℝ} (hs : 0 < s) (p base : Site R R)
    (v : Sph 2) (sign : Fin 2) (q : Spins R 3) (x : Site R R) :
    ‖(insertionMap ψ (D * s) s frame p base v sign q x : Amb 3) -
        wvec ψ D frame (q base) v sign (s⁻¹ • faceOffset p x)‖ = ‖(q x : Amb 3) - q base‖ := by
  rw [insertionMap_coe hf hψ hs]
  set w := wvec ψ D frame (q base) v sign (s⁻¹ • faceOffset p x) with hw
  have hwn : ‖w‖ = 1 := norm_wvec hf hψ _ _ _ _
  have hrot := shortestRotation_unit (q base) ⟨w, by simpa using hwn⟩
  have e : Bg.shortestRotation (q base : Amb 3) w (q base) = w := hrot.2
  have h := hrot.1 ((q x : Amb 3) - q base)
  rwa [map_sub, e] at h

/-- Outside the support the insertion is the identity. -/
theorem insertion_far {R : ℕ} [NeZero R] {s : ℝ} (hs : 0 < s) (p base : Site R R)
    (v : Sph 2) (sign : Fin 2) (q : Spins R 3) (x : Site R R)
    (hx : 2 * D * s ≤ ‖faceOffset p x‖) :
    insertionMap ψ (D * s) s frame p base v sign q x = q x := by
  refine Subtype.ext ?_
  have hz : 2 * D ≤ ‖s⁻¹ • faceOffset p x‖ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_eq_div, le_div_iff₀ hs]
    exact hx
  rw [insertionMap_coe hf hψ hs, wvec_pole hψ _ _ _ hz, Bg.Shortest.rotation_self]
  rfl

end

/-! ### Chords from the weighted energy -/

theorem chord_le_of_Ecut {R n : ℕ} [NeZero R] {rate T τ : ℝ} {q : Config (Site R R) n}
    (h : Ecut rate q < 3 * T) (hT : 0 < T) (hτ : 0 ≤ τ) (hTτ : 8 * T ≤ τ ^ Compact.p)
    (e : Bond R) : chord q e ≤ τ := by
  have hp : (0 : ℝ) < Compact.p := by
    unfold Compact.p
    norm_num
  have h1 : chord q e ^ Compact.p ≤ weightedEnergy rate q e.1 := by
    have h2 := Finset.single_le_sum (s := Finset.univ)
      (f := fun e' : Bond R => Real.exp (-rate * bondDistance e.1 e') * chord q e' ^ Compact.p)
      (fun e' _ => mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
      (Finset.mem_univ e)
    have h3 : bondDistance e.1 e = 0 := by
      unfold bondDistance siteDist
      simp
    rwa [h3, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] at h2
  have h4 : weightedEnergy rate q e.1 ≤ Ecut rate q :=
    le_ciSup (Set.finite_range (weightedEnergy rate q)).bddAbove e.1
  have h5 : chord q e ^ Compact.p ≤ τ ^ Compact.p := by linarith
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) hτ hp).mp h5

end SigmaModel.DelChildInsertionPath
