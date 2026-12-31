module

public import SigmaModel.Defs.Grad.Metric
public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths

/-!
# Increments of a tangent velocity along a path
Lemmas for `GradPathEstimates.Stmt` (P2:L3333–3342): one edge of unit spins with tangent
velocities, then a sequence of such edges, and the shortest path on the torus.
-/

public section

namespace SigmaModel.GradPathEstimates

open Bg

variable {n : ℕ}

theorem norm_proj_sq (a x : Amb n) (ha : ‖a‖ = 1) :
    ‖spinProj a x‖ ^ 2 = ‖x‖ ^ 2 - inner ℝ a x ^ 2 := by
  unfold spinProj
  rw [norm_sub_sq_real, norm_smul, ha, real_inner_smul_right, real_inner_comm x a, mul_one,
    Real.norm_eq_abs, sq_abs]
  ring

theorem norm_proj_le (a x : Amb n) (ha : ‖a‖ = 1) : ‖spinProj a x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  rw [norm_proj_sq a x ha]
  nlinarith [sq_nonneg (inner ℝ a x)]

theorem proj_add (a x y : Amb n) : spinProj a (x + y) = spinProj a x + spinProj a y := by
  simp only [spinProj, inner_add_right, add_smul]
  abel

theorem proj_smul (a x : Amb n) (s : ℝ) : spinProj a (s • x) = s • spinProj a x := by
  simp only [spinProj, real_inner_smul_right, smul_sub, smul_smul]

theorem proj_sum (a : Amb n) (f : ℕ → Amb n) (r : ℕ) :
    spinProj a (∑ k ∈ Finset.range r, f k) = ∑ k ∈ Finset.range r, spinProj a (f k) := by
  simp only [spinProj, inner_sum, Finset.sum_smul, Finset.sum_sub_distrib]

theorem proj_self (a : Amb n) (ha : ‖a‖ = 1) : spinProj a a = 0 := by
  simp [spinProj, ha]

theorem proj_tangent {a x : Amb n} (h : inner ℝ a x = 0) : spinProj a x = x := by
  simp [spinProj, h]

theorem proj_add_normal (a x : Amb n) : spinProj a x + inner ℝ a x • a = x := by
  simp [spinProj]

/-- The normal part of an increment is bounded by the chord times the velocity. -/
theorem abs_normal_le {a b wa wb : Amb n} (hwa : inner ℝ a wa = 0) (hwb : inner ℝ b wb = 0) :
    |inner ℝ a (wb - wa)| ≤ ‖a - b‖ * ‖wb‖ := by
  have h : inner ℝ a (wb - wa) = inner ℝ (a - b) wb := by
    rw [inner_sub_right, inner_sub_left, hwa, hwb]
  rw [h]
  exact abs_real_inner_le_norm _ _

/-- A tangent velocity is controlled by its projection at a nearby spin. -/
theorem norm_le_proj {a b wb : Amb n} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ‖a - b‖ ≤ 1)
    (hwb : inner ℝ b wb = 0) : ‖wb‖ ≤ (1 + ‖a - b‖) * ‖spinProj a wb‖ := by
  set c := ‖a - b‖ with hc
  set q := inner ℝ a b with hq
  have hc0 : 0 ≤ c := norm_nonneg _
  have hcq : c ^ 2 = 2 - 2 * q := by
    rw [hc, hq, norm_sub_sq_real, ha, hb]
    ring
  have hq0 : 0 ≤ q := by nlinarith
  have hn : inner ℝ a wb = inner ℝ (a - q • b) wb := by
    rw [inner_sub_left, real_inner_smul_left, hwb, mul_zero, sub_zero]
  have hs : ‖a - q • b‖ ^ 2 = 1 - q ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, ← hq, ha, hb, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  have h1 : inner ℝ a wb ^ 2 ≤ (1 - q ^ 2) * ‖wb‖ ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (a - q • b) wb) 2
    rwa [sq_abs, mul_pow, hs, ← hn] at h
  have h2 : q * ‖wb‖ ≤ ‖spinProj a wb‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_proj_sq a wb ha, mul_pow]
    linarith
  have h3 : 1 ≤ (1 + c) * q := by
    have hq' : q = 1 - c ^ 2 / 2 := by linarith
    rw [hq']
    nlinarith [mul_nonneg hc0 (mul_nonneg (sub_nonneg.mpr hab) (by linarith : 0 ≤ c + 2))]
  calc ‖wb‖ ≤ (1 + c) * q * ‖wb‖ := le_mul_of_one_le_left (norm_nonneg _) h3
    _ = (1 + c) * (q * ‖wb‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by linarith)

/-- Change of the point of projection. -/
theorem norm_proj_change {a e x : Amb n} (he : ‖e‖ = 1) :
    ‖spinProj e x‖ ≤ ‖spinProj a x‖ + |inner ℝ a x| * ‖a - e‖ := by
  have h : spinProj e x =
      spinProj e (spinProj a x) + inner ℝ a x • spinProj e (a - e) := by
    conv_lhs => rw [← proj_add_normal a x]
    have h' : spinProj e a = spinProj e (a - e) := by
      conv_lhs => rw [← sub_add_cancel a e]
      rw [proj_add, proj_self e he, add_zero]
    rw [proj_add, proj_smul, h']
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add (norm_proj_le _ _ he) ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_proj_le _ _ he) (abs_nonneg _)

/-- Unit spins `a k` with tangent velocities `b k` along `r` edges: `d k` bounds the projected
increment and `c k` the chord of edge `k`; every chord is at most `τ` and at most one. -/
structure PathData (r : ℕ) (τ : ℝ) (a b : ℕ → Amb n) (d c : ℕ → ℝ) : Prop where
  unit : ∀ k ≤ r, ‖a k‖ = 1
  tangent : ∀ k ≤ r, inner ℝ (a k) (b k) = 0
  proj : ∀ k < r, ‖spinProj (a k) (b (k + 1) - b k)‖ ≤ d k
  chord : ∀ k < r, ‖a k - a (k + 1)‖ ≤ c k
  chord_tau : ∀ k < r, ‖a k - a (k + 1)‖ ≤ τ
  chord_one : ∀ k < r, ‖a k - a (k + 1)‖ ≤ 1

namespace PathData

variable {r : ℕ} {τ : ℝ} {a b : ℕ → Amb n} {d c : ℕ → ℝ}

theorem d_nonneg (P : PathData r τ a b d c) {k : ℕ} (hk : k < r) : 0 ≤ d k :=
  (norm_nonneg _).trans (P.proj k hk)

theorem c_nonneg (P : PathData r τ a b d c) {k : ℕ} (hk : k < r) : 0 ≤ c k :=
  (norm_nonneg _).trans (P.chord k hk)

theorem growth (P : PathData r τ a b d c) :
    ∀ k ≤ r, ‖b k‖ ≤ Real.exp (τ * k) * (‖b 0‖ + ∑ j ∈ Finset.range k, d j) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have hk' : k < r := hk
    have hτ : 0 ≤ τ := (norm_nonneg _).trans (P.chord_tau k hk')
    have h1 := norm_le_proj (P.unit k hk'.le) (P.unit (k + 1) hk) (P.chord_one k hk')
      (P.tangent (k + 1) hk)
    have h2 : ‖spinProj (a k) (b (k + 1))‖ ≤ d k + ‖b k‖ := by
      conv_lhs => rw [← sub_add_cancel (b (k + 1)) (b k)]
      rw [proj_add, proj_tangent (P.tangent k hk'.le)]
      exact (norm_add_le _ _).trans (add_le_add (P.proj k hk') le_rfl)
    have h3 : 1 + ‖a k - a (k + 1)‖ ≤ Real.exp τ := by
      linarith [P.chord_tau k hk', Real.add_one_le_exp τ]
    have h4 : 1 ≤ Real.exp (τ * k) := Real.one_le_exp (by positivity)
    have h5 : d k + ‖b k‖ ≤
        Real.exp (τ * k) * (‖b 0‖ + ∑ j ∈ Finset.range (k + 1), d j) := by
      have h6 := ih hk'.le
      have h7 := le_mul_of_one_le_left (P.d_nonneg hk') h4
      rw [Finset.sum_range_succ]
      nlinarith
    calc ‖b (k + 1)‖ ≤ Real.exp τ * (d k + ‖b k‖) :=
          h1.trans (mul_le_mul h3 h2 (norm_nonneg _) (Real.exp_nonneg _))
      _ ≤ Real.exp τ *
          (Real.exp (τ * k) * (‖b 0‖ + ∑ j ∈ Finset.range (k + 1), d j)) :=
        mul_le_mul_of_nonneg_left h5 (Real.exp_nonneg _)
      _ = _ := by
        rw [← mul_assoc, ← Real.exp_add]
        push_cast
        ring_nf

/-- A common bound of all velocities on the path. -/
theorem le_top (P : PathData r τ a b d c) (hτ : 0 ≤ τ) {k : ℕ} (hk : k ≤ r) :
    ‖b k‖ ≤ Real.exp (τ * r) * (‖b 0‖ + ∑ j ∈ Finset.range r, d j) := by
  refine (P.growth k hk).trans (mul_le_mul ?_ ?_ ?_ (Real.exp_nonneg _))
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hτ)
  · exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hk) fun j hj _ => P.d_nonneg (Finset.mem_range.mp hj))
  · exact add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun j hj =>
      P.d_nonneg (lt_of_lt_of_le (Finset.mem_range.mp hj) hk))

theorem spin_sub_le (P : PathData r τ a b d c) {k : ℕ} (hk : k ≤ r) :
    ‖a k - a 0‖ ≤ ∑ j ∈ Finset.range r, c j := by
  rw [← Finset.sum_range_sub a k]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      fun j hj _ => P.c_nonneg (Finset.mem_range.mp hj)))
  rw [norm_sub_rev]
  exact P.chord j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)

theorem normal_edge (P : PathData r τ a b d c) {M : ℝ} (hM : ∀ k ≤ r, ‖b k‖ ≤ M)
    {k : ℕ} (hk : k < r) : |inner ℝ (a k) (b (k + 1) - b k)| ≤ c k * M :=
  (abs_normal_le (P.tangent k hk.le) (P.tangent (k + 1) hk)).trans
    (mul_le_mul (P.chord k hk) (hM (k + 1) hk) (norm_nonneg _) (P.c_nonneg hk))

theorem velocity_sub_le (P : PathData r τ a b d c) {M : ℝ} (hM : ∀ k ≤ r, ‖b k‖ ≤ M) :
    ‖b r - b 0‖ ≤ (∑ j ∈ Finset.range r, d j) + (∑ j ∈ Finset.range r, c j) * M := by
  rw [← Finset.sum_range_sub b r, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk' := Finset.mem_range.mp hk
  conv_lhs => rw [← proj_add_normal (a k) (b (k + 1) - b k)]
  refine (norm_add_le _ _).trans (add_le_add (P.proj k hk') ?_)
  rw [norm_smul, P.unit k hk'.le, mul_one, Real.norm_eq_abs]
  exact P.normal_edge hM hk'

theorem proj_sub_le (P : PathData r τ a b d c) {M K : ℝ} (hM : ∀ k ≤ r, ‖b k‖ ≤ M)
    {e : Amb n} (he : ‖e‖ = 1) (hK : ∀ k < r, ‖a k - e‖ ≤ K) :
    ‖spinProj e (b r - b 0)‖ ≤
      (∑ j ∈ Finset.range r, d j) + (∑ j ∈ Finset.range r, c j) * M * K := by
  rw [← Finset.sum_range_sub b r, proj_sum, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk' := Finset.mem_range.mp hk
  refine (norm_proj_change (a := a k) he).trans (add_le_add (P.proj k hk') ?_)
  have h := P.normal_edge hM hk'
  exact mul_le_mul h (hK k hk') (norm_nonneg _) ((abs_nonneg _).trans h)

end PathData

/-- A shortest path on the torus, as a sequence of neighbours at increasing distance. -/
theorem exists_path {t w : ℕ} (x y : Site t w) :
    ∃ v : ℕ → Site t w, v 0 = x ∧ v (siteDist x y) = y ∧
      (∀ k ≤ siteDist x y, siteDist x (v k) = k) ∧
      ∀ k < siteDist x y, siteDist (v k) (v (k + 1)) = 1 := by
  have hlen := PathGeometry.path_length x y
  have hd (k : ℕ) (hk : k ≤ siteDist x y) : siteDist x (PathGeometry.pathVertex x y k) = k :=
    PathGeometry.dist_vertex x y (by omega)
  refine ⟨PathGeometry.pathVertex x y, PathGeometry.vertex_zero x y, ?_, hd, fun k hk => ?_⟩
  · rw [← hlen]
    exact PathGeometry.vertex_end x y
  refine le_antisymm ?_ ?_
  · have h := PathGeometry.vertex_succ x y ⟨k, by omega⟩
    rw [PathGeometry.reduce_signed] at h
    simp only at h
    rw [h]
    split
    · exact PathGeometry.dist_step_le (_, _)
    · rw [PathGeometry.dist_comm, ← sub_eq_add_neg]
      refine le_of_eq_of_le (congrArg _ (sub_add_cancel _ _).symm)
        (PathGeometry.dist_step_le (_, _))
  · have h := PathGeometry.dist_triangle x (PathGeometry.pathVertex x y k)
      (PathGeometry.pathVertex x y (k + 1))
    rw [hd k hk.le, hd (k + 1) hk] at h
    omega

/-- The sum of a nonnegative function along a path is bounded by an exponential average. -/
theorem sum_path_le {R : ℕ} [NeZero R] {α : ℝ} (hα : 0 ≤ α) (x : Site R R)
    (v : ℕ → Site R R) (r : ℕ) (hv : ∀ k ≤ r, siteDist x (v k) = k)
    (f : Site R R → ℝ) (hf : ∀ z, 0 ≤ f z) :
    ∑ k ∈ Finset.range r, f (v k) ≤
      Real.exp (α * r) * ∑ z, Real.exp (-α * siteDist x z) * f z := by
  have hinj : Set.InjOn v (Finset.range r) := by
    intro i hi j hj h
    have hi' := hv i (Finset.mem_range.mp hi).le
    rw [h, hv j (Finset.mem_range.mp hj).le] at hi'
    exact hi'.symm
  rw [← Finset.sum_image hinj, Finset.mul_sum]
  refine (Finset.sum_le_sum fun z hz => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ =>
      mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (hf z)))
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
  have hk' := (Finset.mem_range.mp hk).le
  rw [← mul_assoc, ← Real.exp_add, hv k hk']
  refine le_mul_of_one_le_left (hf _) (Real.one_le_exp ?_)
  have h : (k : ℝ) ≤ r := by exact_mod_cast hk'
  nlinarith

end SigmaModel.GradPathEstimates
