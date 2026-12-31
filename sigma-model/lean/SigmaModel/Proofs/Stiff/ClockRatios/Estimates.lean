module

public import SigmaModel.Proofs.Stiff.ClockRatios.Step
import SigmaModel.Proofs.Drift.HighPrediction.Geometry
import SigmaModel.Proofs.Lift.Chart.Fourier

/-!
# Elementary estimates for `ClockRatios`

P2:L2995–3032. The sizes of the three errors at a small coupling, the plane weights of a predicted
kernel, the row sum of a folded kernel, and the dependence of the regular errors on their constant.
-/

public section

namespace SigmaModel.ClockRatios

open SigmaModel.Pred SigmaModel.Stiff SigmaModel.Compact

/-- The sizes of the three errors when the coupling is small against their weights. -/
theorem error_sizes {t u₂ w₄ w₆ E : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hE : 1 ≤ E)
    (hsq : E ^ 2 * t ≤ 1) (h20 : 0 ≤ u₂) (h2 : u₂ ≤ E * t ^ (5 / 2 : ℝ)) (h4 : w₄ ≤ E)
    (h6 : w₆ ≤ E) :
    u₂ ≤ t ∧ u₂ ≤ 1 ∧ w₄ * t ^ (3 / 2 : ℝ) ≤ 1 ∧ w₆ * t ^ (1 / 2 : ℝ) ≤ 1 ∧
      t * u₂ + t * (w₄ * t ^ (3 / 2 : ℝ)) + t ^ 2 * (w₆ * t ^ (1 / 2 : ℝ)) +
        t ^ (5 / 2 : ℝ) ≤ 4 * t ∧
      t * u₂ + t * (w₄ * t ^ (3 / 2 : ℝ)) + t ^ 2 * (w₆ * t ^ (1 / 2 : ℝ)) +
        t ^ (5 / 2 : ℝ) ≤ (3 * E + 1) * t ^ (5 / 2 : ℝ) := by
  have p1 : 0 ≤ t ^ (1 / 2 : ℝ) := Real.rpow_nonneg ht.le _
  have p5 : 0 ≤ t ^ (5 / 2 : ℝ) := Real.rpow_nonneg ht.le _
  have hp3 : t * t ^ (1 / 2 : ℝ) = t ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht, Real.rpow_one]
  have hp5 : t * t ^ (3 / 2 : ℝ) = t ^ (5 / 2 : ℝ) := by
    rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add ht, Real.rpow_one]
  have h31 : t ^ (3 / 2 : ℝ) ≤ t ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
  have hE1 : E * t ^ (1 / 2 : ℝ) ≤ 1 := by
    have h : (E * t ^ (1 / 2 : ℝ)) ^ 2 ≤ 1 := by
      rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt ht.le]
      exact hsq
    exact (sq_le_one_iff₀ (mul_nonneg (zero_le_one.trans hE) p1)).1 h
  have hE3 : E * t ^ (3 / 2 : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h31 (zero_le_one.trans hE)).trans hE1
  have hE5 : E * t ^ (5 / 2 : ℝ) ≤ t := by
    rw [← hp5, mul_left_comm]
    exact mul_le_of_le_one_right ht.le hE3
  have a2 : u₂ ≤ t := h2.trans hE5
  have a4 : w₄ * t ^ (3 / 2 : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg ht.le _)).trans hE3
  have a6 : w₆ * t ^ (1 / 2 : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_right h6 p1).trans hE1
  have b2 : t * u₂ ≤ u₂ := mul_le_of_le_one_left h20 ht1
  have b4 : t * (w₄ * t ^ (3 / 2 : ℝ)) = w₄ * t ^ (5 / 2 : ℝ) := by
    rw [← hp5]; ring
  have b6 : t ^ 2 * (w₆ * t ^ (1 / 2 : ℝ)) = w₆ * t ^ (5 / 2 : ℝ) := by
    rw [← hp5, ← hp3]; ring
  refine ⟨a2, a2.trans ht1, a4, a6, ?_, ?_⟩
  · have c4 : t * (w₄ * t ^ (3 / 2 : ℝ)) ≤ t := mul_le_of_le_one_right ht.le a4
    have c6 : t ^ 2 * (w₆ * t ^ (1 / 2 : ℝ)) ≤ t := by
      refine (mul_le_of_le_one_right (sq_nonneg _) a6).trans ?_
      rw [sq]
      exact mul_le_of_le_one_left ht.le ht1
    have c5 : t ^ (5 / 2 : ℝ) ≤ t := by
      conv_rhs => rw [← Real.rpow_one t]
      exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
    linarith
  · rw [b4, b6]
    have c4 := mul_le_mul_of_nonneg_right h4 p5
    have c6 := mul_le_mul_of_nonneg_right h6 p5
    linarith

/-- The new error of the second jet is at most half of the coupling. -/
theorem second_small {t u₂ e₄ e₆ E C : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hE : 1 ≤ E)
    (hC : 0 ≤ C) (hsmall : 2 * E * (1 + 4 * C) * t ≤ 1) (h2 : u₂ ≤ E * t ^ (5 / 2 : ℝ))
    (herr : t * u₂ + t * e₄ + t ^ 2 * e₆ + t ^ (5 / 2 : ℝ) ≤ (3 * E + 1) * t ^ (5 / 2 : ℝ))
    (h0 : 0 ≤ t * u₂) : u₂ / 4 + C * (t * e₄ + t ^ 2 * e₆ + t ^ (5 / 2 : ℝ)) ≤ t / 2 := by
  have p5 : 0 ≤ t ^ (5 / 2 : ℝ) := Real.rpow_nonneg ht.le _
  have h52 : t ^ (5 / 2 : ℝ) ≤ t * t := by
    rw [← sq, ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
  have h1 : C * (t * e₄ + t ^ 2 * e₆ + t ^ (5 / 2 : ℝ)) ≤
      C * ((3 * E + 1) * t ^ (5 / 2 : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hC
  have h3 : E / 4 + C * (3 * E + 1) ≤ E * (1 + 4 * C) := by
    have := mul_le_mul_of_nonneg_left hE hC
    linarith
  have h4 : u₂ / 4 + C * (t * e₄ + t ^ 2 * e₆ + t ^ (5 / 2 : ℝ)) ≤
      E * (1 + 4 * C) * t ^ (5 / 2 : ℝ) := by
    have := mul_le_mul_of_nonneg_right h3 p5
    linarith
  have h5 : E * (1 + 4 * C) * t ^ (5 / 2 : ℝ) ≤ (E * (1 + 4 * C) * t) * t := by
    refine (mul_le_mul_of_nonneg_left h52 ?_).trans_eq (by ring)
    exact mul_nonneg (zero_le_one.trans hE) (by linarith)
  have h6 : (E * (1 + 4 * C) * t) * t ≤ 1 / 2 * t :=
    mul_le_mul_of_nonneg_right (by linarith) ht.le
  linarith

/-- A kernel with the decay of a predicted form is summable in the lattice weight. -/
theorem weighted_predicted {N : Lattice → ℝ} {h c : ℝ} (hh : 0 ≤ h) (hc : h ≤ c)
    (hN : Summable fun x => |N x| * Real.exp (2 * c * euclNorm x)) :
    Summable fun x => |N x| * Real.exp (h * stepNorm x) := by
  refine hN.of_nonneg_of_le (fun _ => by positivity) fun x => ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
  have h1 : (stepNorm x : ℝ) ≤ 2 * euclNorm x := DriftHighPrediction.stepNorm_le_two_eucl x
  have h2 : 0 ≤ euclNorm x := Real.sqrt_nonneg _
  have h3 := mul_le_mul_of_nonneg_left h1 hh
  have h4 := mul_le_mul_of_nonneg_right hc h2
  linarith

/-- A row sum of a folded convolution is the total sum of the kernel. -/
theorem sum_planeFold {s : ℕ} [NeZero s] {f : Lattice → ℝ} (hf : Summable f) :
    ∑ z : Site s s, planeFold s (convKer f) 0 z = ∑' x, f x := by
  have h := (hf.hasSum.tsum_fiberwise (Periods.square s s).proj).tsum_eq
  rw [tsum_fintype] at h
  rw [← h]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold planeFold
  rw [LiftChartBounds.fold_conv_displacement, sub_zero]
  rfl

/-- The regular errors may be stated with a larger constant. -/
theorem jetErrors_mono {g : Grid} {d : ℕ} {D : ConditionalData g d} {θ C C' rate : ℝ}
    {K : Matrix g.Y g.Y ℝ} (h : RegularJetErrors D θ C rate K) (hC : C ≤ C') (hb : 0 ≤ D.b) :
    RegularJetErrors D θ C' rate K := by
  refine ⟨fun m hm I v hv => (h.1 m hm I v hv).trans ?_, fun Y Z => (h.2 Y Z).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC
      (Real.rpow_nonneg hb _)) (Real.exp_pos _).le
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC hb) (Real.exp_pos _).le

end SigmaModel.ClockRatios
