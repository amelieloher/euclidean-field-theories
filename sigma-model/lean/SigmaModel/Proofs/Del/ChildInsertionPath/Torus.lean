module

public import SigmaModel.Defs.Del.Insertion
public import SigmaModel.Proofs.Stiff.GridStrip.Schur

/-!
# Torus geometry for DelChildInsertionPath (P2:L4003–4049)

Coordinate squares, walks along lattice bonds, the periodic extension of a coarse field from a
square (P2:L4016) and weighted sums of oscillations.
-/

public section

namespace SigmaModel.DelChildInsertionPath

open Compact

variable {R : ℕ} [NeZero R]

/-- `x` lies in the coordinate square of radius `ρ` about `c`. -/
@[expose] def Near (c : Site R R) (ρ : ℕ) (x : Site R R) : Prop :=
  (x.1 - c.1).valMinAbs.natAbs ≤ ρ ∧ (x.2 - c.2).valMinAbs.natAbs ≤ ρ

omit [NeZero R] in
theorem near_mono {c x : Site R R} {ρ σ : ℕ} (h : Near c ρ x) (hs : ρ ≤ σ) : Near c σ x :=
  ⟨h.1.trans hs, h.2.trans hs⟩

theorem natAbs_valMinAbs_intCast_le (m : ℤ) : (m : ZMod R).valMinAbs.natAbs ≤ m.natAbs :=
  ZMod.natAbs_min_of_le_div_two R _ m (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

theorem valMinAbs_intCast_of_small (m : ℤ) (hm : 2 * m.natAbs < R) :
    (m : ZMod R).valMinAbs = m :=
  (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, by constructor <;> omega⟩

theorem near_of_cast {c x : Site R R} {ρ : ℕ} (m n : ℤ) (h1 : x.1 = c.1 + (m : ZMod R))
    (h2 : x.2 = c.2 + (n : ZMod R)) (hm : m.natAbs ≤ ρ) (hn : n.natAbs ≤ ρ) : Near c ρ x := by
  constructor
  · rw [h1, add_sub_cancel_left]
    exact (natAbs_valMinAbs_intCast_le m).trans hm
  · rw [h2, add_sub_cancel_left]
    exact (natAbs_valMinAbs_intCast_le n).trans hn

omit [NeZero R] in
theorem coord_cast (c x : Site R R) :
    x.1 = c.1 + (((x.1 - c.1).valMinAbs : ℤ) : ZMod R) ∧
      x.2 = c.2 + (((x.2 - c.2).valMinAbs : ℤ) : ZMod R) := by
  simp [ZMod.coe_valMinAbs]

theorem near_trans {c x y : Site R R} {ρ σ : ℕ} (h : Near c ρ x) (h' : Near x σ y) :
    Near c (ρ + σ) y := by
  refine near_of_cast ((x.1 - c.1).valMinAbs + (y.1 - x.1).valMinAbs)
    ((x.2 - c.2).valMinAbs + (y.2 - x.2).valMinAbs) ?_ ?_ ?_ ?_
  · push_cast [ZMod.coe_valMinAbs]
    ring
  · push_cast [ZMod.coe_valMinAbs]
    ring
  · exact (Int.natAbs_add_le _ _).trans (add_le_add h.1 h'.1)
  · exact (Int.natAbs_add_le _ _).trans (add_le_add h.2 h'.2)

omit [NeZero R] in
theorem near_symm {c x : Site R R} {ρ : ℕ} (h : Near c ρ x) : Near x ρ c := by
  unfold Near at h ⊢
  rwa [← neg_sub x.1, ← neg_sub x.2, ZMod.natAbs_valMinAbs_neg, ZMod.natAbs_valMinAbs_neg]

theorem mem_ball_iff {c x : Site R R} {ρ : ℕ} : x ∈ Compact.ball c ρ ↔ Near c ρ x := by
  unfold Compact.ball _root_.SigmaModel.square
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    refine near_of_cast ((a : ℤ) - ρ) ((b : ℤ) - ρ) ?_ ?_ (by omega) (by omega) <;>
      simp <;> ring
  · intro h
    have h1 := h.1
    have h2 := h.2
    set m := (x.1 - c.1).valMinAbs with hm
    set n := (x.2 - c.2).valMinAbs with hn
    have c1 : (((m + ρ).toNat : ℕ) : ZMod R) = (m : ZMod R) + ρ := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
    have c2 : (((n + ρ).toNat : ℕ) : ZMod R) = (n : ZMod R) + ρ := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
    refine ⟨(m + ρ).toNat, (n + ρ).toNat, ⟨by omega, by omega⟩, ?_⟩
    refine Prod.ext ?_ ?_
    · change c.1 - (ρ : ZMod R) + (((m + ρ).toNat : ℕ) : ZMod R) = x.1
      rw [c1, hm, ZMod.coe_valMinAbs]
      ring
    · change c.2 - (ρ : ZMod R) + (((n + ρ).toNat : ℕ) : ZMod R) = x.2
      rw [c2, hn, ZMod.coe_valMinAbs]
      ring

omit [NeZero R] in
theorem card_ball_le (c : Site R R) (ρ : ℕ) : (Compact.ball c ρ).card ≤ (2 * ρ + 1) ^ 2 := by
  refine Finset.card_image_le.trans ?_
  simp [sq]

omit [NeZero R] in
theorem siteDist_le_of_near {x y : Site R R} {ρ : ℕ} (h : Near x ρ y) : siteDist x y ≤ 2 * ρ := by
  have h' := near_symm h
  unfold Near at h'
  unfold siteDist
  omega

omit [NeZero R] in
theorem near_of_siteDist_le {x y : Site R R} {ρ : ℕ} (h : siteDist x y ≤ ρ) : Near x ρ y := by
  refine near_symm (c := y) ?_
  unfold siteDist at h
  unfold Near
  omega

private theorem line_le {E : Type*} [SeminormedAddCommGroup E] (f : ℤ → E) (u : ℝ) (a b : ℤ)
    (hab : a ≤ b) (h : ∀ k, a ≤ k → k < b → ‖f (k + 1) - f k‖ ≤ u) :
    ‖f b - f a‖ ≤ u * (b - a : ℤ) := by
  induction b, hab using Int.leInduction with
  | base => simp
  | succ b hab ih =>
    have h1 := ih fun k hk hk' => h k hk (by omega)
    have h2 := h b hab (by omega)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f b) _).trans ((add_le_add h2 h1).trans_eq ?_)
    push_cast
    ring

private theorem line_abs {E : Type*} [SeminormedAddCommGroup E] (f : ℤ → E) (u : ℝ) (a b : ℤ)
    (h : ∀ k, min a b ≤ k → k < max a b → ‖f (k + 1) - f k‖ ≤ u) :
    ‖f a - f b‖ ≤ u * ((a - b).natAbs : ℝ) := by
  rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
  rcases le_total a b with hab | hab
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (by exact_mod_cast (sub_nonneg.mpr hab))]
    have := line_le f u a b hab fun k hk hk' => h k (by omega) (by omega)
    rwa [Int.cast_sub] at this
  · rw [abs_of_nonneg (by exact_mod_cast (sub_nonneg.mpr hab))]
    have := line_le f u b a hab fun k hk hk' => h k (by omega) (by omega)
    rwa [Int.cast_sub] at this

private def pt (c : Site R R) (k l : ℤ) : Site R R := (c.1 + (k : ZMod R), c.2 + (l : ZMod R))

omit [NeZero R] in
private theorem pt_step_fst (c : Site R R) (k l : ℤ) :
    Bond.tip (pt c k l, 0) = pt c (k + 1) l := by
  refine Prod.ext ?_ ?_ <;> simp [Bond.tip, pt, step, add_assoc]

omit [NeZero R] in
private theorem pt_step_snd (c : Site R R) (k l : ℤ) :
    Bond.tip (pt c k l, 1) = pt c k (l + 1) := by
  refine Prod.ext ?_ ?_ <;> simp [Bond.tip, pt, step, add_assoc]

omit [NeZero R] in
/-- A walk along the two axes from a point of a square to another one. -/
private theorem walk_pt {E : Type*} [SeminormedAddCommGroup E] (F : Site R R → E) (c : Site R R)
    (u : ℝ) (m n m' n' : ℤ)
    (h1 : ∀ k, min m m' ≤ k → k < max m m' → ‖F (pt c (k + 1) n) - F (pt c k n)‖ ≤ u)
    (h2 : ∀ l, min n n' ≤ l → l < max n n' → ‖F (pt c m' (l + 1)) - F (pt c m' l)‖ ≤ u) :
    ‖F (pt c m n) - F (pt c m' n')‖ ≤ u * (((m - m').natAbs : ℝ) + (n - n').natAbs) := by
  have a := line_abs (fun k => F (pt c k n)) u m m' h1
  have b := line_abs (fun l => F (pt c m' l)) u n n' h2
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F (pt c m' n)) _).trans
    ((add_le_add a b).trans_eq ?_)
  ring

/-- A bond bound inside a small square gives a Lipschitz bound there. -/
theorem walk_near {E : Type*} [SeminormedAddCommGroup E] (F : Site R R → E) (c : Site R R)
    (ρ : ℕ) (hρ : 4 * ρ < R) (u : ℝ)
    (h : ∀ e : Bond R, Near c ρ e.1 → Near c ρ e.tip → ‖F e.tip - F e.1‖ ≤ u)
    (x y : Site R R) (hx : Near c ρ x) (hy : Near c ρ y) :
    ‖F x - F y‖ ≤ u * siteDist x y := by
  set m := (x.1 - c.1).valMinAbs with hm
  set n := (x.2 - c.2).valMinAbs with hn
  set m' := (y.1 - c.1).valMinAbs with hm'
  set n' := (y.2 - c.2).valMinAbs with hn'
  have ex : x = pt c m n := Prod.ext (coord_cast c x).1 (coord_cast c x).2
  have ey : y = pt c m' n' := Prod.ext (coord_cast c y).1 (coord_cast c y).2
  have b1 : m.natAbs ≤ ρ := hx.1
  have b2 : n.natAbs ≤ ρ := hx.2
  have b3 : m'.natAbs ≤ ρ := hy.1
  have b4 : n'.natAbs ≤ ρ := hy.2
  have hd : siteDist x y = (m - m').natAbs + (n - n').natAbs := by
    have e1 : x.1 - y.1 = ((m - m' : ℤ) : ZMod R) := by
      rw [ex, ey]
      simp [pt]
    have e2 : x.2 - y.2 = ((n - n' : ℤ) : ZMod R) := by
      rw [ex, ey]
      simp [pt]
    unfold siteDist
    rw [e1, e2, valMinAbs_intCast_of_small _ (by omega),
      valMinAbs_intCast_of_small _ (by omega)]
  have near (k l : ℤ) (hk : k.natAbs ≤ ρ) (hl : l.natAbs ≤ ρ) : Near c ρ (pt c k l) :=
    near_of_cast k l rfl rfl hk hl
  have key := walk_pt F c u m n m' n' (fun k hk hk' => by
      have := h (pt c k n, 0) (near _ _ (by omega) b2)
        (by rw [pt_step_fst]; exact near _ _ (by omega) b2)
      rwa [pt_step_fst] at this)
    (fun l hl hl' => by
      have := h (pt c m' l, 1) (near _ _ b3 (by omega))
        (by rw [pt_step_snd]; exact near _ _ b3 (by omega))
      rwa [pt_step_snd] at this)
  rw [← ex, ← ey] at key
  rw [hd, Nat.cast_add]
  exact key

omit [NeZero R] in
/-- A bond bound on the whole torus gives a Lipschitz bound. -/
theorem walk_all {E : Type*} [SeminormedAddCommGroup E] (F : Site R R → E) (u : ℝ)
    (h : ∀ e : Bond R, ‖F e.tip - F e.1‖ ≤ u) (x y : Site R R) :
    ‖F x - F y‖ ≤ u * siteDist x y := by
  set m := (y.1 - x.1).valMinAbs with hm
  set n := (y.2 - x.2).valMinAbs with hn
  have ex : x = pt x 0 0 := by simp [pt]
  have ey : y = pt x m n := Prod.ext (coord_cast x y).1 (coord_cast x y).2
  have key := walk_pt F x u m n 0 0 (fun k _ _ => by
      have := h (pt x k n, 0)
      rwa [pt_step_fst] at this)
    (fun l _ _ => by
      have := h (pt x 0 l, 1)
      rwa [pt_step_snd] at this)
  rw [← ex, ← ey, sub_zero, sub_zero] at key
  have hd : siteDist x y = m.natAbs + n.natAbs := by
    unfold siteDist
    rw [← neg_sub y.1, ← neg_sub y.2, ZMod.natAbs_valMinAbs_neg, ZMod.natAbs_valMinAbs_neg]
  rw [norm_sub_rev, hd, Nat.cast_add]
  exact key

/-! ### Periodic extension from a square -/

/-- A one-Lipschitz function which is the identity on `[-M, M]` and vanishes far away. -/
def tent (M d : ℤ) : ℤ := max (min d (max 0 (2 * M - d))) (min 0 (-2 * M - d))

/-- The extension of a field from the square of radius `M` about `p` to the torus. -/
@[expose] def extend {α : Type*} (p : Site R R) (M : ℕ) (V : Site R R → α) (Y : Site R R) : α :=
  V (p + (((tent M (Y.1 - p.1).valMinAbs : ℤ) : ZMod R),
    ((tent M (Y.2 - p.2).valMinAbs : ℤ) : ZMod R)))

private def tentSite (p : Site R R) (M : ℕ) (d e : ℤ) : Site R R :=
  p + (((tent M d : ℤ) : ZMod R), ((tent M e : ℤ) : ZMod R))

private theorem near_tentSite (p : Site R R) (M : ℕ) (d e : ℤ) :
    Near p M (tentSite p M d e) := by
  refine near_of_cast (tent M d) (tent M e) (by simp [tentSite]) (by simp [tentSite]) ?_ ?_ <;>
  · unfold tent
    omega

theorem extend_value {α : Type*} (p : Site R R) (M : ℕ) (V : Site R R → α) (Y : Site R R) :
    ∃ Z, Near p M Z ∧ extend p M V Y = V Z :=
  ⟨_, near_tentSite p M _ _, rfl⟩

omit [NeZero R] in
theorem extend_eq {α : Type*} {p : Site R R} {M : ℕ} (V : Site R R → α) {Y : Site R R}
    (h : Near p M Y) : extend p M V Y = V Y := by
  have h1 := h.1
  have h2 := h.2
  have t (d : ℤ) (hd : d.natAbs ≤ M) : tent M d = d := by
    unfold tent
    omega
  unfold extend
  rw [t _ h1, t _ h2]
  congr 1
  exact Prod.ext (coord_cast p Y).1.symm (coord_cast p Y).2.symm

private theorem tent_step (M : ℕ) (hM : 4 * M + 4 < R) (a : ZMod R) :
    tent M (a + 1).valMinAbs = tent M a.valMinAbs ∨
      tent M (a + 1).valMinAbs = tent M a.valMinAbs + 1 ∨
      tent M a.valMinAbs = tent M (a + 1).valMinAbs + 1 := by
  set d := a.valMinAbs with hd
  set d' := (a + 1).valMinAbs with hd'
  have r1 := a.valMinAbs_mem_Ioc
  have r2 := (a + 1).valMinAbs_mem_Ioc
  rw [← hd, Set.mem_Ioc] at r1
  rw [← hd', Set.mem_Ioc] at r2
  have hdvd : (R : ℤ) ∣ d + 1 - d' := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [hd, hd', ZMod.coe_valMinAbs]
    ring
  have key : d' = d + 1 ∨ (2 * (M : ℤ) < |d| ∧ 2 * (M : ℤ) < |d'|) := by
    by_cases h0 : d + 1 - d' = 0
    · left
      omega
    · right
      have h1 := Int.le_of_dvd (abs_pos.mpr h0) ((dvd_abs _ _).mpr hdvd)
      rcases abs_cases (d + 1 - d') with h | h <;> rcases abs_cases d with h' | h' <;>
        rcases abs_cases d' with h'' | h'' <;> omega
  unfold tent
  rcases key with h | ⟨h, h'⟩
  · omega
  · rcases abs_cases d with g | g <;> rcases abs_cases d' with g' | g' <;> omega

/-- The extension creates no new bond differences. -/
theorem extend_bond {E : Type*} [SeminormedAddCommGroup E] (p : Site R R) (M : ℕ)
    (hM : 4 * M + 4 < R) (V : Site R R → E) (u : ℝ) (hu : 0 ≤ u)
    (h : ∀ e : Bond R, Near p M e.1 → Near p M e.tip → ‖V e.tip - V e.1‖ ≤ u)
    (e : Bond R) : ‖extend p M V e.tip - extend p M V e.1‖ ≤ u := by
  obtain ⟨Y, i⟩ := e
  set d := (Y.1 - p.1).valMinAbs with hd
  set f := (Y.2 - p.2).valMinAbs with hf
  have e1 : extend p M V Y = V (tentSite p M d f) := rfl
  have near (a b : ℤ) : Near p M (tentSite p M a b) := near_tentSite p M a b
  fin_cases i
  · have e2 : extend p M V (Bond.tip (Y, 0)) =
        V (tentSite p M ((Y.1 - p.1) + 1).valMinAbs f) := by
      unfold extend tentSite
      simp [Bond.tip, step, hf, add_sub_right_comm]
    change ‖extend p M V (Bond.tip (Y, 0)) - extend p M V Y‖ ≤ u
    rw [e1, e2]
    rcases tent_step M hM (Y.1 - p.1) with h0 | h0 | h0 <;> rw [← hd] at h0
    · have : tentSite p M ((Y.1 - p.1) + 1).valMinAbs f = tentSite p M d f := by
        unfold tentSite
        rw [h0]
      rw [this, sub_self, norm_zero]
      exact hu
    · have : Bond.tip (tentSite p M d f, 0) = tentSite p M ((Y.1 - p.1) + 1).valMinAbs f := by
        refine Prod.ext ?_ ?_ <;> simp [Bond.tip, tentSite, step, h0, add_assoc]
      have := h (tentSite p M d f, 0) (near _ _) (this ▸ near _ _)
      rwa [‹Bond.tip (tentSite p M d f, 0) = _›] at this
    · have : Bond.tip (tentSite p M ((Y.1 - p.1) + 1).valMinAbs f, 0) = tentSite p M d f := by
        refine Prod.ext ?_ ?_ <;> simp [Bond.tip, tentSite, step, h0, add_assoc]
      have := h (tentSite p M ((Y.1 - p.1) + 1).valMinAbs f, 0) (near _ _) (this ▸ near _ _)
      rw [‹Bond.tip (tentSite p M _ f, 0) = _›, norm_sub_rev] at this
      exact this
  · have e2 : extend p M V (Bond.tip (Y, 1)) =
        V (tentSite p M d ((Y.2 - p.2) + 1).valMinAbs) := by
      unfold extend tentSite
      simp [Bond.tip, step, hd, add_sub_right_comm]
    change ‖extend p M V (Bond.tip (Y, 1)) - extend p M V Y‖ ≤ u
    rw [e1, e2]
    rcases tent_step M hM (Y.2 - p.2) with h0 | h0 | h0 <;> rw [← hf] at h0
    · have : tentSite p M d ((Y.2 - p.2) + 1).valMinAbs = tentSite p M d f := by
        unfold tentSite
        rw [h0]
      rw [this, sub_self, norm_zero]
      exact hu
    · have : Bond.tip (tentSite p M d f, 1) = tentSite p M d ((Y.2 - p.2) + 1).valMinAbs := by
        refine Prod.ext ?_ ?_ <;> simp [Bond.tip, tentSite, step, h0, add_assoc]
      have := h (tentSite p M d f, 1) (near _ _) (this ▸ near _ _)
      rwa [‹Bond.tip (tentSite p M d f, 1) = _›] at this
    · have : Bond.tip (tentSite p M d ((Y.2 - p.2) + 1).valMinAbs, 1) = tentSite p M d f := by
        refine Prod.ext ?_ ?_ <;> simp [Bond.tip, tentSite, step, h0, add_assoc]
      have := h (tentSite p M d ((Y.2 - p.2) + 1).valMinAbs, 1) (near _ _) (this ▸ near _ _)
      rw [‹Bond.tip (tentSite p M d _, 1) = _›, norm_sub_rev] at this
      exact this

/-! ### Weighted sums -/

/-- The uniform mass of an exponential weight at rate `a`. -/
@[expose] noncomputable def expMass (a : ℝ) : ℝ := (2 * (1 + 1 / a)) ^ 2

theorem expMass_nonneg (a : ℝ) : 0 ≤ expMass a := sq_nonneg _

theorem sum_exp_le {a : ℝ} (ha : 0 < a) (x : Site R R) :
    ∑ y, Real.exp (-a * siteDist x y) ≤ expMass a :=
  GridStrip.sum_exp_dist ha x

private theorem mul_exp_neg_le {a d : ℝ} (ha : 0 < a) : d * Real.exp (-a * d) ≤ 1 / a := by
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) ha, one_mul]
  linarith [Real.add_one_le_exp (a * d), mul_comm a d]

theorem sum_exp_mul_dist_le {a : ℝ} (ha : 0 < a) (x : Site R R) :
    ∑ y, Real.exp (-(2 * a) * siteDist x y) * siteDist x y ≤ expMass a / a := by
  have h (y : Site R R) : Real.exp (-(2 * a) * siteDist x y) * siteDist x y ≤
      Real.exp (-a * siteDist x y) * (1 / a) := by
    have e : Real.exp (-(2 * a) * siteDist x y) * siteDist x y =
        Real.exp (-a * siteDist x y) * (siteDist x y * Real.exp (-a * siteDist x y)) := by
      rw [mul_left_comm, ← Real.exp_add, mul_comm (siteDist x y : ℝ)]
      ring_nf
    rw [e]
    exact mul_le_mul_of_nonneg_left (mul_exp_neg_le ha) (Real.exp_nonneg _)
  refine (Finset.sum_le_sum fun y _ => h y).trans ?_
  rw [← Finset.sum_mul, mul_one_div]
  exact div_le_div_of_nonneg_right (sum_exp_le ha x) ha.le

/-- A weighted sum of oscillations which are Lipschitz at distances at most `s`. -/
theorem sum_osc_le {a : ℝ} (ha : 0 < a) (x : Site R R) (g : Site R R → ℝ) (u s : ℝ)
    (hu : 0 ≤ u) (h2 : ∀ y, g y ≤ 2)
    (hloc : ∀ y, (siteDist x y : ℝ) ≤ s → g y ≤ u * siteDist x y) :
    ∑ y, Real.exp (-(2 * a) * siteDist x y) * g y ≤
      expMass a * (u / a + 2 * Real.exp (-a * s)) := by
  have h (y : Site R R) : Real.exp (-(2 * a) * siteDist x y) * g y ≤
      Real.exp (-a * siteDist x y) * (u / a + 2 * Real.exp (-a * s)) := by
    have e : Real.exp (-(2 * a) * siteDist x y) =
        Real.exp (-a * siteDist x y) * Real.exp (-a * siteDist x y) := by
      rw [← Real.exp_add]
      ring_nf
    rw [e, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    by_cases hd : (siteDist x y : ℝ) ≤ s
    · refine (mul_le_mul_of_nonneg_left (hloc y hd) (Real.exp_nonneg _)).trans ?_
      have h1 := mul_le_mul_of_nonneg_left (mul_exp_neg_le (d := siteDist x y) ha) hu
      have h0 : 0 ≤ 2 * Real.exp (-a * s) := by positivity
      have e' : u * (1 / a) = u / a := by ring
      nlinarith
    · have h1 : Real.exp (-a * siteDist x y) ≤ Real.exp (-a * s) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_not_ge hd) (by linarith))
      refine (mul_le_mul_of_nonneg_left (h2 y) (Real.exp_nonneg _)).trans ?_
      have h0 : 0 ≤ u / a := by positivity
      linarith
  refine (Finset.sum_le_sum fun y _ => h y).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_exp_le ha x) (by positivity)

end SigmaModel.DelChildInsertionPath
