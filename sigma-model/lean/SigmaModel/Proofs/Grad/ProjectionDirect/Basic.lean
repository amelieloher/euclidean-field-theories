module

public import SigmaModel.Defs.Grad.Lift
public import SigmaModel.Proofs.Stiff.Inverse.Weights
public import SigmaModel.Proofs.Stiff.Prediction.Basics
public import SigmaModel.Proofs.Spin.ActionExpansion.Chart

/-!
# GradProjectionDirect: metric, dual norm and block sums
P2:L3499, L3557, L3562–3575. Homogeneity of the velocity metric, the dual
pairing, a coarse upper bound for the metric on any spins, the sum of the squares
of the exponential kernel `H`, and two elementary scalar inequalities.
-/

public section

namespace SigmaModel.GradProjectionDirect

open Compact Stiff Grad

noncomputable section

/-! ### Scalar inequalities -/

/-- Optimising the parameter in a Young inequality gives Cauchy–Schwarz. -/
theorem sq_le_mul_of_forall {a m d : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d)
    (h : ∀ t : ℝ, 0 < t → |a| ≤ (t * m + d / t) / 2) : a ^ 2 ≤ m * d := by
  by_contra hc
  push Not at hc
  have ha : 0 < |a| := by
    rcases eq_or_ne a 0 with rfl | h0
    · have : (0 : ℝ) ≤ m * d := mul_nonneg hm hd
      simp at hc
      linarith
    · exact abs_pos.mpr h0
  have hsq : |a| ^ 2 = a ^ 2 := sq_abs a
  rcases hm.eq_or_lt with h0 | hm0
  · have ht : 0 < (d + 1) / |a| := by positivity
    have h1 := h _ ht
    rw [← h0, mul_zero, zero_add, div_div_eq_mul_div] at h1
    have h2 : d * |a| / (d + 1) ≤ |a| := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · have h1 := h (|a| / m) (div_pos ha hm0)
    have h2 : |a| / m * m = |a| := div_mul_cancel₀ _ hm0.ne'
    have h3 : d / (|a| / m) < |a| := by
      rw [div_div_eq_mul_div, div_lt_iff₀ ha]
      nlinarith
    rw [h2] at h1
    linarith

theorem add_sq_le_young (a s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (a + s) ^ 2 ≤ (1 + ε) * a ^ 2 + (1 + 1 / ε) * s ^ 2 := by
  have h : 0 ≤ (ε * a - s) ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
  have he : (ε * a - s) ^ 2 / ε = ε * a ^ 2 - 2 * a * s + s ^ 2 / ε := by
    field_simp
    ring
  have hs : (1 + 1 / ε) * s ^ 2 = s ^ 2 + s ^ 2 / ε := by ring
  nlinarith

theorem sqrt_mul_le_young {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    Real.sqrt (a * b) ≤ (t * a + b / t) / 2 := by
  have h1 : a * b = (t * a) * (b / t) := by field_simp
  have h2 : 0 ≤ t * a := mul_nonneg ht.le ha
  have h3 : 0 ≤ b / t := div_nonneg hb ht.le
  rw [h1, Real.sqrt_le_left (by linarith)]
  nlinarith [sq_nonneg (t * a - b / t)]

theorem abs_le_young {x a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t)
    (h : x ^ 2 ≤ b * a) : |x| ≤ (t * a + b / t) / 2 := by
  refine le_trans ?_ (sqrt_mul_le_young ha hb ht)
  rw [mul_comm a b]
  exact Real.abs_le_sqrt h

/-! ### Homogeneity of the metric -/

theorem area_smul {n : ℕ} (c : ℝ) (u s : Amb n) : area (c • u) s = c ^ 2 * area u s := by
  unfold area
  rw [norm_smul, real_inner_smul_left, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem metric_smul {R n : ℕ} [NeZero R] (K : ℝ) (W : Matrix (Site R R) (Site R R) ℝ)
    (q : Config (Site R R) n) (c : ℝ) (v : Site R R → Amb n) :
    metric K W q (c • v) = c ^ 2 * metric K W q v := by
  have hn (x : Amb n) : ‖c • x‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hp (x y : Site R R) : Bg.spinProj (q x : Amb n) (c • v y - c • v x) =
      c • Bg.spinProj (q x : Amb n) (v y - v x) := by
    simp only [Bg.spinProj, ← smul_sub, real_inner_smul_right]
    conv_rhs => rw [smul_sub, smul_smul]
  have h1 : (∑ x, rowMass W x * ‖(c • v) x‖ ^ 2) =
      c ^ 2 * ∑ x, rowMass W x * ‖v x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.smul_apply, hn]
    ring
  have h2 : pairForm W q (c • v) = c ^ 2 * pairForm W q v := by
    unfold pairForm
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Pi.smul_apply, area_smul]
    ring
  have h3 : edgeForm q (c • v) = c ^ 2 * edgeForm q v := by
    unfold edgeForm projectedEdge
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    split
    · rw [Pi.smul_apply, Pi.smul_apply, hp, hn]
    · rw [mul_zero]
  have h4 : chordForm q (c • v) = c ^ 2 * chordForm q v := by
    unfold chordForm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.smul_apply, hn]
    ring
  unfold metric
  rw [h1, h2, h3, h4]
  ring

theorem metric_zero {R n : ℕ} [NeZero R] (K : ℝ) (W : Matrix (Site R R) (Site R R) ℝ)
    (q : Config (Site R R) n) : metric K W q 0 = 0 := by
  simpa using metric_smul K W q 0 (0 : Site R R → Amb n)

/-! ### The dual norm -/

theorem tangent_zero {X : Type*} {n : ℕ} (q : Config X n) : Tangent q 0 :=
  fun x => by simp

theorem tangent_smul {X : Type*} {n : ℕ} {q : Config X n} {v : X → Amb n}
    (h : Tangent q v) (c : ℝ) : Tangent q (c • v) := fun x => by
  rw [Pi.smul_apply, real_inner_smul_right, h x, mul_zero]

theorem countSq_nonneg {X : Type*} [Fintype X] {n : ℕ} (v : X → Amb n) : 0 ≤ countSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem dualSq_le {R n : ℕ} [NeZero R] (K : ℝ) (W : Matrix (Site R R) (Site R R) ℝ)
    (q : Config (Site R R) n) (ξ : (Site R R → Amb n) →ₗ[ℝ] ℝ) (C : ℝ)
    (h : ∀ v, Tangent q v → metric K W q v ≤ 1 → ξ v ^ 2 ≤ C) :
    dualSq q (metric K W q) ξ ≤ C := by
  refine csSup_le ⟨0, 0, tangent_zero q, ?_, by simp⟩ ?_
  · rw [metric_zero]
    exact zero_le_one
  · rintro a ⟨v, hv, h1, rfl⟩
    exact h v hv h1

/-- The pairing inequality of the dual norm, on a base point of uniform positivity. -/
theorem sq_le_dualSq_mul {R n : ℕ} [NeZero R] (K : ℝ) (W : Matrix (Site R R) (Site R R) ℝ)
    (q : Config (Site R R) n)
    (hco : ∀ v, Tangent q v → countSq v / 2 ≤ metric K W q v)
    (ξ : (Site R R → Amb n) →ₗ[ℝ] ℝ) (v : Site R R → Amb n) (hv : Tangent q v) :
    ξ v ^ 2 ≤ dualSq q (metric K W q) ξ * metric K W q v := by
  have hbdd : BddAbove (dualSet q (metric K W q) ξ) := by
    refine ⟨(‖ξ.toContinuousLinearMap‖ * Real.sqrt 2) ^ 2, ?_⟩
    rintro a ⟨w, hw, h1, rfl⟩
    have h2 : countSq w ≤ 2 := by
      have := hco w hw
      linarith
    have h3 : ‖w‖ ≤ Real.sqrt 2 := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun x => ?_
      refine Real.le_sqrt_of_sq_le (le_trans ?_ h2)
      exact Finset.single_le_sum (f := fun y => ‖w y‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ x)
    have h4 : ‖ξ w‖ ≤ ‖ξ.toContinuousLinearMap‖ * Real.sqrt 2 :=
      ξ.toContinuousLinearMap.le_of_opNorm_le_of_le le_rfl h3
    rw [← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) h4 2
  have hM : 0 ≤ metric K W q v :=
    le_trans (div_nonneg (countSq_nonneg v) two_pos.le) (hco v hv)
  rcases hM.eq_or_lt with h0 | h0
  · have hc : countSq v = 0 := by
      have := hco v hv
      have := countSq_nonneg v
      linarith
    have hv0 : v = 0 := by
      funext x
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 hc x
        (Finset.mem_univ x)
      simpa using pow_eq_zero_iff two_ne_zero |>.1 this
    rw [hv0, map_zero, metric_zero]
    simp
  · set s := Real.sqrt (metric K W q v) with hs
    have hs0 : 0 < s := Real.sqrt_pos.mpr h0
    have hs2 : s ^ 2 = metric K W q v := Real.sq_sqrt hM
    have hmem : (ξ (s⁻¹ • v)) ^ 2 ∈ dualSet q (metric K W q) ξ := by
      refine ⟨s⁻¹ • v, tangent_smul hv _, ?_, rfl⟩
      rw [metric_smul, inv_pow, hs2, inv_mul_cancel₀ h0.ne']
    have h := le_csSup hbdd hmem
    rw [map_smul, smul_eq_mul, mul_pow, inv_pow, hs2] at h
    rw [inv_mul_eq_div, div_le_iff₀ h0] at h
    exact h

/-! ### Upper bound of the metric at arbitrary spins -/

/-- A bound for the number of nearest neighbours of a site. -/
def degreeBound : ℝ := 16 * Real.exp 1

theorem one_le_degreeBound : 1 ≤ degreeBound := by
  have := Real.one_le_exp (zero_le_one' ℝ)
  unfold degreeBound
  linarith

theorem sum_adjacent_le {R : ℕ} [NeZero R] (x : Site R R) :
    (∑ y : Site R R, if siteDist x y = 1 then (1 : ℝ) else 0) ≤ degreeBound := by
  have h (y : Site R R) : (if siteDist x y = 1 then (1 : ℝ) else 0) ≤
      Real.exp 1 * Real.exp (-1 * (siteDist x y : ℝ)) := by
    split
    · rename_i h
      rw [h, ← Real.exp_add]
      norm_num
    · positivity
  refine (Finset.sum_le_sum fun y _ => h y).trans ?_
  rw [← Finset.mul_sum]
  have h1 := UniformPrediction.site_exp_sum (R := R) one_pos x
  have h2 : (2 * (1 + 1 / (1 : ℝ))) ^ 2 = 16 := by norm_num
  unfold degreeBound
  rw [mul_comm 16]
  exact mul_le_mul_of_nonneg_left (h1.trans_eq h2) (Real.exp_pos _).le

/-- The constant of the upper bound of the metric. -/
def metricBound (BW K : ℝ) : ℝ :=
  3 * BW + K * (4 * degreeBound) + (4 * degreeBound) ^ Compact.p

theorem metricBound_nonneg {BW K : ℝ} (hBW : 0 ≤ BW) (hK : 0 ≤ K) :
    0 ≤ metricBound BW K := by
  have h := one_le_degreeBound
  unfold metricBound
  have : 0 ≤ (4 * degreeBound) ^ Compact.p := Real.rpow_nonneg (by linarith) _
  have : 0 ≤ K * (4 * degreeBound) := mul_nonneg hK (by linarith)
  linarith

variable {R n : ℕ} [NeZero R]

private theorem norm_spin_sub_le (a b : Sph n) : ‖(a : Amb n) - (b : Amb n)‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
  norm_num

private theorem edge_le (q : Config (Site R R) n) (v : Site R R → Amb n) :
    edgeForm q v ≤ 4 * degreeBound * countSq v := by
  let A : Site R R → Site R R → ℝ := fun x y => if siteDist x y = 1 then 1 else 0
  have hsymm (x y : Site R R) : A x y = A y x := by
    simp only [A, Bg.PathGeometry.dist_comm x y]
  have h (x y : Site R R) : (if siteDist x y = 1 then
        ‖Bg.spinProj (q x : Amb n) (v y - v x)‖ ^ 2 else 0) ≤
      2 * (A x y * ‖v y‖ ^ 2) + 2 * (A x y * ‖v x‖ ^ 2) := by
    by_cases hxy : siteDist x y = 1
    · simp only [A, hxy, ite_true, one_mul]
      have h1 := (SpinActionExpansion.spinProj_norm_le (q x) (v y - v x)).trans (norm_sub_le _ _)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖v y‖ - ‖v x‖)]
    · simp [A, hxy]
  unfold edgeForm projectedEdge
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h x y).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : (∑ x, ∑ y, A x y * ‖v y‖ ^ 2) ≤ degreeBound * countSq v := by
    rw [Finset.sum_comm, countSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    simp only [hsymm _ y]
    exact sum_adjacent_le y
  have h2 : (∑ x, ∑ y, A x y * ‖v x‖ ^ 2) ≤ degreeBound * countSq v := by
    rw [countSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_adjacent_le x) (sq_nonneg _)
  linarith

private theorem chord_le (q : Config (Site R R) n) (v : Site R R → Amb n) :
    chordForm q v ≤ (4 * degreeBound) ^ Compact.p * countSq v := by
  have hN := one_le_degreeBound
  unfold chordForm countSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine Real.rpow_le_rpow (Real.sqrt_nonneg _) ?_ (by unfold Compact.p; norm_num)
  unfold edgeVariation
  rw [Real.sqrt_le_left (by linarith)]
  have h (y : Site R R) : (if siteDist x y = 1 then
        ‖Bg.ambientConfig q y - Bg.ambientConfig q x‖ ^ 2 else 0) ≤
      4 * (if siteDist x y = 1 then (1 : ℝ) else 0) := by
    split
    · have h1 : ‖Bg.ambientConfig q y - Bg.ambientConfig q x‖ ≤ 2 :=
        norm_spin_sub_le (q y) (q x)
      nlinarith [norm_nonneg (Bg.ambientConfig q y - Bg.ambientConfig q x)]
    · simp
  refine (Finset.sum_le_sum fun y _ => h y).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_adjacent_le x) (by norm_num)).trans ?_
  nlinarith

theorem metric_le_countSq {K BW : ℝ} (hK : 0 ≤ K)
    (W : Matrix (Site R R) (Site R R) ℝ) (hW : ∀ x, ∑ y, |W x y| ≤ BW)
    (q : Config (Site R R) n) (v : Site R R → Amb n) :
    metric K W q v ≤ metricBound BW K * countSq v := by
  have hrow : (∑ x, rowMass W x * ‖v x‖ ^ 2) ≤ BW * countSq v := by
    unfold countSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact (Finset.sum_le_sum fun y _ => le_abs_self _).trans (hW x)
  have hpair : pairForm W q v ≤ 2 * BW * countSq v := by
    have h (x y : Site R R) : W x y * area (v x) ((q y : Amb n) - (q x : Amb n)) ≤
        |W x y| * (4 * ‖v x‖ ^ 2) := by
      have h0 : 0 ≤ area (v x) ((q y : Amb n) - (q x : Amb n)) := by
        have h1 := abs_real_inner_le_norm (v x) ((q y : Amb n) - (q x : Amb n))
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs, mul_pow] at h2
        unfold area
        linarith
      have h1 : area (v x) ((q y : Amb n) - (q x : Amb n)) ≤ 4 * ‖v x‖ ^ 2 := by
        have h2 := norm_spin_sub_le (q y) (q x)
        have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖v x‖)
        unfold area
        nlinarith [sq_nonneg (inner ℝ (v x) ((q y : Amb n) - (q x : Amb n)))]
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) h0).trans
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
    have h2 : (∑ x, ∑ y, W x y * area (v x) ((q y : Amb n) - (q x : Amb n))) ≤
        4 * BW * countSq v := by
      unfold countSq
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      refine (Finset.sum_le_sum fun y _ => h x y).trans ?_
      rw [← Finset.sum_mul]
      refine (mul_le_mul_of_nonneg_right (hW x) (by positivity)).trans_eq ?_
      ring
    unfold pairForm
    linarith
  have hedge := mul_le_mul_of_nonneg_left (edge_le q v) hK
  have hchord := chord_le q v
  unfold metric metricBound
  linear_combination hrow + hpair + hedge + hchord

/-! ### The exponential kernel of the velocities -/

/-- The constant of the square sum of `H`. -/
def kernelBound (a : ℝ) (L : ℕ) : ℝ :=
  (2 * (1 + 1 / a)) ^ 2 * (((L + 1 : ℕ) : ℝ) ^ 2 * DriftHighPrediction.latticeExpSum a)

theorem sum_H_sq_le {g : Grid} {d : ℕ} (D : ConditionalData g d) (hg : g.Legal) {a : ℝ}
    (ha : 0 < a) (w : g.Y → Amb (d + 1)) :
    ∑ x, D.H a w x ^ 2 ≤ kernelBound a g.L * countSq w := by
  let k : g.X → g.Y → ℝ := fun x Y => Real.exp (-a * siteDist (g.index x) Y)
  have hS : (0 : ℝ) ≤ (2 * (1 + 1 / a)) ^ 2 := sq_nonneg _
  have h1 (x : g.X) : D.H a w x ^ 2 ≤ (2 * (1 + 1 / a)) ^ 2 * ∑ Y, k x Y * ‖w Y‖ ^ 2 := by
    have h2 : (∑ Y, k x Y * ‖w Y‖) ^ 2 ≤ (∑ Y, k x Y) * ∑ Y, k x Y * ‖w Y‖ ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (fun Y _ => (Real.exp_pos _).le)
        (fun Y _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        (fun Y _ => le_of_eq (by ring))
    refine h2.trans (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun Y _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
    exact UniformPrediction.site_exp_sum ha (g.index x)
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, kernelBound, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hS
  rw [countSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h := ConditionalInverse.block_exp_sum hg a ha Y
  refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => ?_) h
  simp only [k, Bg.PathGeometry.dist_comm (g.index x) Y]

theorem H_nonneg {g : Grid} {d : ℕ} (D : ConditionalData g d) (a : ℝ)
    (w : g.Y → Amb (d + 1)) (x : g.X) : 0 ≤ D.H a w x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

end

end SigmaModel.GradProjectionDirect
