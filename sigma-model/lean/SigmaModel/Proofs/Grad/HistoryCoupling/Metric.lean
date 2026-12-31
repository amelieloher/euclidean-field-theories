module

public import SigmaModel.Defs.Grad.Metric
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import SigmaModel.Proofs.Stiff.GridStrip.Schur

/-!
# Lipschitz bound for the gradient metric (towards `GradHistoryCoupling`, P2:L3562–3566)

The metric of two spin fields and two velocities differs by a sum of local products: the change of
the velocities times their size, and the change of the spins times the squared size of one of the
velocities. The local kernel is the absolute pair weight, the nearest neighbours and the diagonal.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.GradHistoryCoupling

open Grad

noncomputable section

variable {R n : ℕ} [NeZero R]

/-- The indicator of nearest neighbours. -/
@[expose] def nbr (x y : Site R R) : ℝ := if siteDist x y = 1 then 1 else 0

/-- The local kernel of the metric. -/
@[expose] def kap (W : Matrix (Site R R) (Site R R) ℝ) (x y : Site R R) : ℝ :=
  |W x y| + nbr x y + if x = y then 1 else 0

omit [NeZero R] in
theorem nbr_nonneg (x y : Site R R) : 0 ≤ nbr x y := by
  unfold nbr; split <;> norm_num

omit [NeZero R] in
theorem kap_nonneg (W : Matrix (Site R R) (Site R R) ℝ) (x y : Site R R) : 0 ≤ kap W x y := by
  have := nbr_nonneg x y
  unfold kap
  split <;> positivity

omit [NeZero R] in
theorem nbr_le_exp (x y : Site R R) :
    nbr x y ≤ Real.exp 1 * Real.exp (-(1 : ℝ) * siteDist x y) := by
  unfold nbr
  split
  · next h => rw [h, ← Real.exp_add]; norm_num
  · positivity

theorem sum_nbr_le (x : Site R R) : ∑ y, nbr x y ≤ 48 := by
  have h := GridStrip.sum_exp_dist (R := R) one_pos x
  norm_num at h
  calc ∑ y, nbr x y ≤ ∑ y, Real.exp 1 * Real.exp (-(1 : ℝ) * siteDist x y) :=
        Finset.sum_le_sum fun y _ => nbr_le_exp x y
    _ = Real.exp 1 * ∑ y, Real.exp (-(siteDist x y : ℝ)) := by
        rw [Finset.mul_sum]; simp
    _ ≤ 3 * 16 := mul_le_mul (Real.exp_one_lt_d9.le.trans (by norm_num)) h
        (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by norm_num)
    _ = 48 := by norm_num

theorem abs_norm_sq_sub_le {E : Type*} [NormedAddCommGroup E] (u u' : E) :
    |‖u‖ ^ 2 - ‖u'‖ ^ 2| ≤ ‖u - u'‖ * (‖u‖ + ‖u'‖) := by
  have h : ‖u‖ ^ 2 - ‖u'‖ ^ 2 = (‖u‖ - ‖u'‖) * (‖u‖ + ‖u'‖) := by ring
  rw [h, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg u'))]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le u u') (by positivity)

theorem abs_inner_sq_sub_le (s u u' : Amb n) :
    |inner ℝ u s ^ 2 - inner ℝ u' s ^ 2| ≤ ‖u - u'‖ * (‖u‖ + ‖u'‖) * ‖s‖ ^ 2 := by
  have h : inner ℝ u s ^ 2 - inner ℝ u' s ^ 2 = inner ℝ (u - u') s * inner ℝ (u + u') s := by
    rw [inner_sub_left, inner_add_left]; ring
  rw [h, abs_mul]
  calc |inner ℝ (u - u') s| * |inner ℝ (u + u') s|
      ≤ (‖u - u'‖ * ‖s‖) * ((‖u‖ + ‖u'‖) * ‖s‖) :=
        mul_le_mul (abs_real_inner_le_norm _ _)
          ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)))
          (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- The area in the velocity, at a chord of length at most two. -/
theorem abs_area_sub_left (u u' s : Amb n) (hs : ‖s‖ ≤ 2) :
    |area u s - area u' s| ≤ 8 * (‖u - u'‖ * (‖u‖ + ‖u'‖)) := by
  have h : area u s - area u' s =
      (‖u‖ ^ 2 - ‖u'‖ ^ 2) * ‖s‖ ^ 2 - (inner ℝ u s ^ 2 - inner ℝ u' s ^ 2) := by
    unfold area; ring
  have hs2 : ‖s‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg s]
  have h1 := abs_norm_sq_sub_le u u'
  have h2 := abs_inner_sq_sub_le s u u'
  set P := ‖u - u'‖ * (‖u‖ + ‖u'‖) with hP
  have hP0 : 0 ≤ P := by positivity
  rw [h]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖s‖)]
  have h3 : |‖u‖ ^ 2 - ‖u'‖ ^ 2| * ‖s‖ ^ 2 ≤ P * 4 := mul_le_mul h1 hs2 (by positivity) hP0
  have h4 : P * ‖s‖ ^ 2 ≤ P * 4 := mul_le_mul_of_nonneg_left hs2 hP0
  linarith

/-- The area in the chord. -/
theorem abs_area_sub_right (u s s' : Amb n) (hs : ‖s‖ ≤ 2) (hs' : ‖s'‖ ≤ 2) :
    |area u s - area u s'| ≤ 8 * (‖u‖ ^ 2 * ‖s - s'‖) := by
  have h : area u s - area u s' =
      ‖u‖ ^ 2 * (‖s‖ ^ 2 - ‖s'‖ ^ 2) - (inner ℝ s u ^ 2 - inner ℝ s' u ^ 2) := by
    unfold area
    rw [real_inner_comm s u, real_inner_comm s' u]; ring
  have h1 := abs_norm_sq_sub_le s s'
  have h2 := abs_inner_sq_sub_le u s s'
  have hsum : ‖s‖ + ‖s'‖ ≤ 4 := by linarith
  have h3 : ‖s - s'‖ * (‖s‖ + ‖s'‖) ≤ ‖s - s'‖ * 4 :=
    mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
  rw [h]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖u‖)]
  have h4 : ‖u‖ ^ 2 * |‖s‖ ^ 2 - ‖s'‖ ^ 2| ≤ ‖u‖ ^ 2 * (‖s - s'‖ * 4) :=
    mul_le_mul_of_nonneg_left (h1.trans h3) (sq_nonneg _)
  have h5 : ‖s - s'‖ * (‖s‖ + ‖s'‖) * ‖u‖ ^ 2 ≤ ‖s - s'‖ * 4 * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  nlinarith

theorem norm_spinProj_sq (a s : Amb n) (ha : ‖a‖ = 1) :
    ‖Bg.spinProj a s‖ ^ 2 = ‖s‖ ^ 2 - inner ℝ a s ^ 2 := by
  unfold Bg.spinProj
  rw [norm_sub_sq_real, norm_smul, ha, real_inner_smul_right, real_inner_comm s a, mul_one,
    Real.norm_eq_abs, sq_abs]
  ring

/-- The projected edge length in the difference and in the base point. -/
theorem abs_spinProj_sq_sub (a a' s s' : Amb n) (ha : ‖a‖ = 1) (ha' : ‖a'‖ = 1) :
    |‖Bg.spinProj a s‖ ^ 2 - ‖Bg.spinProj a' s'‖ ^ 2| ≤
      ‖s - s'‖ * (‖s‖ + ‖s'‖) + 2 * ‖a - a'‖ * ‖s'‖ ^ 2 := by
  have hlin : Bg.spinProj a s - Bg.spinProj a s' = Bg.spinProj a (s - s') := by
    unfold Bg.spinProj
    rw [inner_sub_right, sub_smul]; abel
  have hle : ∀ t : Amb n, ‖Bg.spinProj a t‖ ≤ ‖t‖ := by
    intro t
    refine le_of_sq_le_sq ?_ (norm_nonneg t)
    rw [norm_spinProj_sq a t ha]
    nlinarith [sq_nonneg (inner ℝ a t)]
  have h1 : |‖Bg.spinProj a s‖ ^ 2 - ‖Bg.spinProj a s'‖ ^ 2| ≤
      ‖s - s'‖ * (‖s‖ + ‖s'‖) := by
    refine (abs_norm_sq_sub_le _ _).trans ?_
    rw [hlin]
    exact mul_le_mul (hle _) (add_le_add (hle s) (hle s')) (by positivity) (norm_nonneg _)
  have h2 : |‖Bg.spinProj a s'‖ ^ 2 - ‖Bg.spinProj a' s'‖ ^ 2| ≤ 2 * ‖a - a'‖ * ‖s'‖ ^ 2 := by
    rw [norm_spinProj_sq a s' ha, norm_spinProj_sq a' s' ha',
      show ‖s'‖ ^ 2 - inner ℝ a s' ^ 2 - (‖s'‖ ^ 2 - inner ℝ a' s' ^ 2) =
        inner ℝ a' s' ^ 2 - inner ℝ a s' ^ 2 by ring]
    refine (abs_inner_sq_sub_le s' a' a).trans ?_
    rw [ha, ha', norm_sub_rev a' a]
    exact le_of_eq (by ring)
  exact (abs_sub_le _ (‖Bg.spinProj a s'‖ ^ 2) _).trans (add_le_add h1 h2)

theorem abs_rpow_p_sub_le {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 14) (hb : b ∈ Set.Icc (0 : ℝ) 14) :
    |a ^ Compact.p - b ^ Compact.p| ≤ 140 * |a - b| := by
  have hp : (1 : ℝ) ≤ Compact.p := by norm_num [Compact.p]
  have h := (convex_Icc (0 : ℝ) 14).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => t ^ Compact.p) (f' := fun t => Compact.p * t ^ (Compact.p - 1))
    (C := 140) (fun t _ => (Real.hasDerivAt_rpow_const (Or.inr hp)).hasDerivWithinAt)
    (fun t ht => ?_) hb ha
  · simpa only [Real.norm_eq_abs] using h
  have ht0 : 0 ≤ t := ht.1
  have h32 : t ^ (Compact.p - 1) ≤ 56 := by
    have hsq : (t ^ (Compact.p - 1)) ^ 2 = t ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0, ← Real.rpow_natCast t 3]
      norm_num [Compact.p]
    have h3 : t ^ 3 ≤ 14 ^ 3 := pow_le_pow_left₀ ht0 ht.2 3
    exact le_of_sq_le_sq (by rw [hsq]; nlinarith) (by norm_num)
  have h0 : 0 ≤ t ^ (Compact.p - 1) := Real.rpow_nonneg ht0 _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num [Compact.p]) h0)]
  calc Compact.p * t ^ (Compact.p - 1) ≤ Compact.p * 56 :=
        mul_le_mul_of_nonneg_left h32 (by norm_num [Compact.p])
    _ = 140 := by norm_num [Compact.p]

theorem sqrt_sum_sq_le_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∑ i ∈ s, f i ^ 2) ≤ ∑ i ∈ s, f i := by
  rw [Real.sqrt_le_left (Finset.sum_nonneg hf)]
  exact Finset.sum_sq_le_sq_sum_of_nonneg hf

/-- The edge variation is a norm of the list of neighbouring differences. -/
theorem edgeVariation_eq_norm (v : Site R R → Amb n) (x : Site R R) :
    edgeVariation v x =
      ‖(WithLp.toLp 2 (fun y => nbr x y • (v y - v x)) :
        PiLp 2 (fun _ : Site R R => Amb n))‖ := by
  rw [edgeVariation, PiLp.norm_eq_of_L2]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun y _ => ?_)
  unfold nbr
  split_ifs with h <;> simp [h]

omit [NeZero R] in
theorem norm_chord_le (q : Config (Site R R) n) (x y : Site R R) :
    ‖(q y : Amb n) - (q x : Amb n)‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
  norm_num

theorem edgeVariation_spin_mem (q : Config (Site R R) n) (x : Site R R) :
    edgeVariation (Bg.ambientConfig q) x ∈ Set.Icc (0 : ℝ) 14 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [edgeVariation, Real.sqrt_le_left (by norm_num)]
  have h : ∀ y : Site R R,
      (if siteDist x y = 1 then ‖Bg.ambientConfig q y - Bg.ambientConfig q x‖ ^ 2 else 0) ≤
        4 * nbr x y := by
    intro y
    unfold nbr
    split
    · have := norm_chord_le q x y
      change ‖(q y : Amb n) - (q x : Amb n)‖ ^ 2 ≤ 4 * 1
      nlinarith [norm_nonneg ((q y : Amb n) - (q x : Amb n))]
    · simp
  refine (Finset.sum_le_sum fun y _ => h y).trans ?_
  rw [← Finset.mul_sum]
  have := sum_nbr_le x
  nlinarith

theorem abs_edgeVariation_sub_le (q q' : Config (Site R R) n) (x : Site R R) :
    |edgeVariation (Bg.ambientConfig q) x - edgeVariation (Bg.ambientConfig q') x| ≤
      ∑ y, nbr x y * (‖(q x : Amb n) - q' x‖ + ‖(q y : Amb n) - q' y‖) := by
  rw [edgeVariation_eq_norm, edgeVariation_eq_norm]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← WithLp.toLp_sub, PiLp.norm_eq_of_L2]
  refine (sqrt_sum_sq_le_sum _ _ fun _ _ => norm_nonneg _).trans
    (Finset.sum_le_sum fun y _ => ?_)
  change ‖nbr x y • ((q y : Amb n) - q x) - nbr x y • ((q' y : Amb n) - q' x)‖ ≤ _
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (nbr_nonneg x y)]
  refine mul_le_mul_of_nonneg_left ?_ (nbr_nonneg x y)
  rw [show (q y : Amb n) - q x - ((q' y : Amb n) - q' x) =
    ((q y : Amb n) - q' y) - ((q x : Amb n) - q' x) by abel, add_comm ‖_‖]
  exact norm_sub_le _ _

/-- The local term of the comparison: velocity changes times velocity sizes, and spin changes
times squared velocity sizes. -/
@[expose] def term (q q' : Config (Site R R) n) (v v' : Site R R → Amb n)
    (x y : Site R R) : ℝ :=
  (‖v x - v' x‖ + ‖v y - v' y‖) * (‖v x‖ + ‖v' x‖ + (‖v y‖ + ‖v' y‖)) +
    (‖v' x‖ ^ 2 + ‖v' y‖ ^ 2) * (‖(q x : Amb n) - q' x‖ + ‖(q y : Amb n) - q' y‖)

variable (q q' : Config (Site R R) n) (v v' : Site R R → Amb n)

omit [NeZero R] in
theorem term_nonneg (x y : Site R R) : 0 ≤ term q q' v v' x y := by
  unfold term; positivity

omit [NeZero R] in
theorem le_term_diag (x y : Site R R) :
    ‖v x - v' x‖ * (‖v x‖ + ‖v' x‖) ≤ term q q' v v' x y := by
  unfold term
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  exact mul_le_mul (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)

omit [NeZero R] in
theorem add_le_term (x y : Site R R) :
    ‖v x - v' x‖ * (‖v x‖ + ‖v' x‖) +
      ‖v' x‖ ^ 2 * (‖(q x : Amb n) - q' x‖ + ‖(q y : Amb n) - q' y‖) ≤
        term q q' v v' x y := by
  unfold term
  refine add_le_add (mul_le_mul (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)) ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)

theorem abs_rowMass_sub (W : Matrix (Site R R) (Site R R) ℝ) :
    |∑ x, rowMass W x * ‖v x‖ ^ 2 - ∑ x, rowMass W x * ‖v' x‖ ^ 2| ≤
      ∑ x, ∑ y, |W x y| * term q q' v v' x y := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [← mul_sub, rowMass, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((abs_norm_sq_sub_le _ _).trans (le_term_diag q q' v v' x y)) (abs_nonneg _)

theorem abs_pairForm_sub (W : Matrix (Site R R) (Site R R) ℝ) :
    |pairForm W q v - pairForm W q' v'| ≤
      4 * ∑ x, ∑ y, |W x y| * term q q' v v' x y := by
  have h : ∀ x y : Site R R,
      |W x y * area (v x) ((q y : Amb n) - q x) -
        W x y * area (v' x) ((q' y : Amb n) - q' x)| ≤
          8 * (|W x y| * term q q' v v' x y) := by
    intro x y
    rw [← mul_sub, abs_mul, mul_left_comm (8 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 := abs_area_sub_left (v x) (v' x) _ (norm_chord_le q x y)
    have h2 := abs_area_sub_right (v' x) _ _ (norm_chord_le q x y) (norm_chord_le q' x y)
    have h3 : ‖(q y : Amb n) - q x - ((q' y : Amb n) - q' x)‖ ≤
        ‖(q x : Amb n) - q' x‖ + ‖(q y : Amb n) - q' y‖ := by
      rw [show (q y : Amb n) - q x - ((q' y : Amb n) - q' x) =
        ((q y : Amb n) - q' y) - ((q x : Amb n) - q' x) by abel, add_comm ‖_‖]
      exact norm_sub_le _ _
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖v' x‖)
    have h5 := add_le_term q q' v v' x y
    have h6 := abs_sub_le (area (v x) ((q y : Amb n) - q x))
      (area (v' x) ((q y : Amb n) - q x)) (area (v' x) ((q' y : Amb n) - q' x))
    linarith
  have hsum : |∑ x, ∑ y, W x y * area (v x) ((q y : Amb n) - q x) -
      ∑ x, ∑ y, W x y * area (v' x) ((q' y : Amb n) - q' x)| ≤
      8 * ∑ x, ∑ y, |W x y| * term q q' v v' x y := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => h x y)
  unfold pairForm
  rw [← sub_div, abs_div, abs_of_pos (two_pos (α := ℝ))]
  linarith

theorem abs_edgeForm_sub :
    |edgeForm q v - edgeForm q' v'| ≤ 4 * ∑ x, ∑ y, nbr x y * term q q' v v' x y := by
  rw [edgeForm, edgeForm, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [projectedEdge, projectedEdge, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  unfold nbr
  split_ifs
  swap
  · simp
  rw [one_mul]
  refine (abs_spinProj_sq_sub _ _ _ _ (norm_eq_of_mem_sphere (q x))
    (norm_eq_of_mem_sphere (q' x))).trans ?_
  have hd : ‖v y - v x - (v' y - v' x)‖ ≤ ‖v x - v' x‖ + ‖v y - v' y‖ := by
    rw [show v y - v x - (v' y - v' x) = (v y - v' y) - (v x - v' x) by abel,
      add_comm ‖v x - v' x‖]
    exact norm_sub_le _ _
  have hs : ‖v y - v x‖ + ‖v' y - v' x‖ ≤ ‖v x‖ + ‖v' x‖ + (‖v y‖ + ‖v' y‖) := by
    linarith [norm_sub_le (v y) (v x), norm_sub_le (v' y) (v' x)]
  have hsq : ‖v' y - v' x‖ ^ 2 ≤ 2 * (‖v' x‖ ^ 2 + ‖v' y‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    nlinarith [sq_nonneg (‖v' x‖ - ‖v' y‖)]
  have h1 := mul_le_mul hd hs (by positivity) (by positivity)
  have h2 : 2 * ‖(q x : Amb n) - q' x‖ * ‖v' y - v' x‖ ^ 2 ≤
      4 * ((‖v' x‖ ^ 2 + ‖v' y‖ ^ 2) *
        (‖(q x : Amb n) - q' x‖ + ‖(q y : Amb n) - q' y‖)) := by
    have h3 := mul_le_mul hsq (le_add_of_nonneg_right
      (a := ‖(q x : Amb n) - q' x‖) (norm_nonneg ((q y : Amb n) - q' y)))
      (norm_nonneg _) (by positivity)
    nlinarith
  have h4 : 0 ≤ (‖v x - v' x‖ + ‖v y - v' y‖) * (‖v x‖ + ‖v' x‖ + (‖v y‖ + ‖v' y‖)) := by
    positivity
  unfold term
  linarith

theorem abs_chordForm_sub :
    |chordForm q v - chordForm q' v'| ≤
      ∑ x, ∑ y, (140 * nbr x y + 2744 * if x = y then 1 else 0) * term q q' v v' x y := by
  rw [chordForm, chordForm, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  set E := edgeVariation (Bg.ambientConfig q) x with hE
  set E' := edgeVariation (Bg.ambientConfig q') x with hE'
  have hEm := edgeVariation_spin_mem q x
  have hEm' := edgeVariation_spin_mem q' x
  have hp0 : (0 : ℝ) ≤ Compact.p := by norm_num [Compact.p]
  have hEp : E ^ Compact.p ≤ 2744 := by
    refine (Real.rpow_le_rpow hEm.1 hEm.2 hp0).trans ?_
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (y := Compact.p)
      (z := ((3 : ℕ) : ℝ)) (by norm_num [Compact.p])).trans ?_
    rw [Real.rpow_natCast]; norm_num
  have h1 : E ^ Compact.p * |‖v x‖ ^ 2 - ‖v' x‖ ^ 2| ≤ 2744 * term q q' v v' x x :=
    mul_le_mul hEp ((abs_norm_sq_sub_le _ _).trans (le_term_diag q q' v v' x x))
      (abs_nonneg _) (by norm_num)
  have h2 : |E ^ Compact.p - E' ^ Compact.p| * ‖v' x‖ ^ 2 ≤
      ∑ y, 140 * nbr x y * term q q' v v' x y := by
    have h3 := (abs_rpow_p_sub_le hEm hEm').trans
      (mul_le_mul_of_nonneg_left (abs_edgeVariation_sub_le q q' x) (by norm_num))
    refine (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)).trans ?_
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have h4 : ‖v' x‖ ^ 2 * (‖(q x : Amb n) - q' x‖ + ‖(q y : Amb n) - q' y‖) ≤
        term q q' v v' x y :=
      le_trans (le_add_of_nonneg_left (by positivity)) (add_le_term q q' v v' x y)
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 140)
      (nbr_nonneg x y))
    refine le_trans (le_of_eq ?_) h5
    ring
  have hsplit : E ^ Compact.p * ‖v x‖ ^ 2 - E' ^ Compact.p * ‖v' x‖ ^ 2 =
      E ^ Compact.p * (‖v x‖ ^ 2 - ‖v' x‖ ^ 2) +
        (E ^ Compact.p - E' ^ Compact.p) * ‖v' x‖ ^ 2 := by ring
  have hdiag : ∑ y, (2744 * if x = y then (1 : ℝ) else 0) * term q q' v v' x y =
      2744 * term q q' v v' x x := by
    simp [mul_ite, ite_mul]
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hEm.1 _), abs_of_nonneg (sq_nonneg ‖v' x‖)]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [hdiag, add_comm (∑ y, _)]
  exact add_le_add h1 h2

/-- **The metric comparison.** P2:L3562–3566. -/
theorem abs_metric_sub (Kvel : ℝ) (hK : 0 ≤ Kvel) (W : Matrix (Site R R) (Site R R) ℝ) :
    |metric Kvel W q v - metric Kvel W q' v'| ≤
      (4 * Kvel + 3000) * ∑ x, ∑ y, kap W x y * term q q' v v' x y := by
  have h1 := abs_rowMass_sub q q' v v' W
  have h2 := abs_pairForm_sub q q' v v' W
  have h3 := mul_le_mul_of_nonneg_left (abs_edgeForm_sub q q' v v') hK
  have h4 := abs_chordForm_sub q q' v v'
  set A := ∑ x, ∑ y, |W x y| * term q q' v v' x y with hA
  set B := ∑ x, ∑ y, nbr x y * term q q' v v' x y with hB
  set D := ∑ x, ∑ y, (if x = y then (1 : ℝ) else 0) * term q q' v v' x y with hD
  have hch : ∑ x, ∑ y, (140 * nbr x y + 2744 * if x = y then 1 else 0) * term q q' v v' x y =
      140 * B + 2744 * D := by
    simp only [hB, hD, Finset.mul_sum, ← Finset.sum_add_distrib, add_mul, mul_assoc]
  have hkap : ∑ x, ∑ y, kap W x y * term q q' v v' x y = A + B + D := by
    simp only [hA, hB, hD, kap, ← Finset.sum_add_distrib, add_mul]
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (abs_nonneg _) (term_nonneg q q' v v' x y)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (nbr_nonneg x y) (term_nonneg q q' v v' x y)
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (by split <;> norm_num) (term_nonneg q q' v v' x y)
  rw [hch] at h4
  rw [hkap]
  have h5 : |Kvel * edgeForm q v - Kvel * edgeForm q' v'| =
      Kvel * |edgeForm q v - edgeForm q' v'| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hK]
  have htri : ∀ a b c d a' b' c' d' : ℝ,
      |a + b + c + d - (a' + b' + c' + d')| ≤
        |a - a'| + |b - b'| + |c - c'| + |d - d'| := by
    intro a b c d a' b' c' d'
    rw [show a + b + c + d - (a' + b' + c' + d') =
      (a - a') + (b - b') + (c - c') + (d - d') by ring]
    exact (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans
      (add_le_add_left (abs_add_le _ _) _)) _)
  unfold metric
  refine (htri _ _ _ _ _ _ _ _).trans ?_
  rw [h5]
  nlinarith [mul_nonneg hK hA0, mul_nonneg hK hD0]

theorem metric_zero (Kvel : ℝ) (W : Matrix (Site R R) (Site R R) ℝ) :
    metric Kvel W q (0 : Site R R → Amb n) = 0 := by
  simp [metric, pairForm, area, edgeForm, projectedEdge, chordForm, Bg.spinProj]

/-- The metric is a bounded local quadratic form. -/
theorem abs_metric_le (Kvel : ℝ) (hK : 0 ≤ Kvel) (W : Matrix (Site R R) (Site R R) ℝ) :
    |metric Kvel W q v| ≤
      (4 * Kvel + 3000) * ∑ x, ∑ y, kap W x y * (‖v x‖ + ‖v y‖) ^ 2 := by
  have h := abs_metric_sub q q v 0 Kvel hK W
  rw [metric_zero, sub_zero] at h
  refine h.trans (le_of_eq ?_)
  refine congrArg _ (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_)
  simp [term, sq]

end

end SigmaModel.GradHistoryCoupling
