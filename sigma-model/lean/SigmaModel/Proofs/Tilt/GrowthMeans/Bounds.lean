module

public import SigmaModel.Proofs.Tilt.GrowthMeans.Chain
public import SigmaModel.Proofs.Tilt.GrowthMeans.Prediction
public import SigmaModel.Proofs.Tilt.GrowthMeans.Sums
public import SigmaModel.Proofs.Stiff.GluedGeometry.Patch

/-!
# The two inequalities of TiltGrowthMeans at one step, P2:L5498–5506

The pair moments of the step, the bounds of the predictions and the two covariance bounds give
the mean of the logarithm of the gain and the mean of the local cost. The constants are abstract.
-/

public section

noncomputable section

namespace SigmaModel.TiltGrowthMeans

open MeasureTheory Finset Compact Tilt

variable {d : ℕ} {g : Grid} {φ : ℝ → ℝ} {K : Matrix g.X g.X ℝ} {V : Config g.Y (d+1)}
  {μ : Measure (Config g.X (d+1))} {b τ α M Kp aPred B : ℝ}

/-- The bounds of the predictions near the coarse spins at the rate `α`. -/
structure PredictNear (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ) (V : Config g.Y (d+1))
    (Kp α : ℝ) : Prop where
  near : ∀ x, ‖g.predict φ K V x - (V (g.index x) : Amb (d+1))‖ ≤ Kp * tav α V (g.index x)
  step : ∀ w w', siteDist w w' = 1 → ‖g.predict φ K V w' - g.predict φ K V w‖ ≤
    Kp / g.L * (tav α V (g.index w) + tav α V (g.index w'))

private theorem norm_T_block (far : ∀ x, 3/4 ≤ ‖g.predict φ K V x‖)
    (hP : PredictNear g φ K V Kp α) (a c : g.X) (h : g.index a = g.index c) :
    ‖g.T φ K V a - g.T φ K V c‖ ≤ 4 * Kp * tav α V (g.index a) := by
  have h1 (x : g.X) : ‖g.T φ K V x - (V (g.index x) : Amb (d+1))‖ ≤
      2 * (Kp * tav α V (g.index x)) := by
    have h0 : g.predict φ K V x ≠ 0 := by
      intro h0
      have := far x
      rw [h0, norm_zero] at this
      norm_num at this
    exact (norm_hat_sub_le h0 (mem_sphere_zero_iff_norm.mp (V (g.index x)).2)).trans
      (mul_le_mul_of_nonneg_left (hP.near x) two_pos.le)
  have h2 := norm_sub_le_norm_sub_add_norm_sub (g.T φ K V a) (V (g.index a) : Amb (d+1))
    (g.T φ K V c)
  have h3 := h1 c
  rw [← h, norm_sub_rev] at h3
  have h4 := h1 a
  linarith

private theorem norm_T_step (far : ∀ x, 3/4 ≤ ‖g.predict φ K V x‖)
    (hP : PredictNear g φ K V Kp α) (w w' : g.X) (h : siteDist w w' = 1) :
    ‖g.T φ K V w' - g.T φ K V w‖ ≤
      3 * Kp / g.L * (tav α V (g.index w') + tav α V (g.index w)) := by
  have h1 : ‖g.T φ K V w' - g.T φ K V w‖ ≤
      3 * ‖g.predict φ K V w' - g.predict φ K V w‖ := norm_hat_sub_hat_le (far w') (far w)
  refine (h1.trans (mul_le_mul_of_nonneg_left (hP.step w w' h) (by norm_num))).trans
    (le_of_eq (by ring))

/-- The inverse square of a strength at least one is at most its power `-3/2`. -/
private theorem inv_sq_le_rpow {b : ℝ} (hb : 1 ≤ b) : (b^2)⁻¹ ≤ b ^ (-(3/2 : ℝ)) := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  rw [← Real.rpow_natCast b 2, ← Real.rpow_neg hb0]
  exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)

/-- The mean of the logarithm of the gain of one block. -/
theorem step_gain_bound (hφ : IsBump φ) (S : StepPairs g φ K V μ b τ α M (4*Kp) aPred B)
    {αP KP Kα Cbv CLbv : ℝ} (hKp : 0 ≤ Kp) (hM : 0 ≤ M) (hτ : 0 ≤ τ) (hCL : 0 ≤ CLbv)
    (hP : PredictNear g φ K V Kp αP) (hPα : PredictNear g φ K V Kp α) (y : g.Y)
    (hKP : tav αP V y ^ 2 ≤ KP * edgeCost V y) (hKα : tav α V y ^ 2 ≤ Kα * edgeCost V y)
    (hvar : (∑ z, g.Q φ y z * g.C φ K z z) -
      (∑ z, ∑ z', g.Q φ y z * g.C φ K z z' * g.Q φ y z') ≤
        Real.log g.L / (2*Real.pi) + Cbv + CLbv / b) :
    ∫ v, Real.log (gain g φ v y) ∂μ ≤
      (d * (Real.log g.L / (2*Real.pi)) / 2 + d * Cbv / 2) / b +
        4 * Kp^2 * KP * edgeCost V y + (d * CLbv / 2 + M) * b ^ (-(3/2 : ℝ)) +
        2 * M * Kα * (τ * edgeCost V y) := by
  have := S.prob
  have hb : 0 < b := zero_lt_one.trans_le S.strength
  set e := edgeCost V y with he
  set R := b ^ (-(3/2 : ℝ)) with hR
  have hR0 : 0 ≤ R := Real.rpow_nonneg hb.le _
  have hD (a c : g.X) (ha : g.index a = y) (hc : g.index c = y) :
      ‖g.T φ K V a - g.T φ K V c‖^2 ≤ 16 * Kp^2 * KP * e := by
    have h1 := norm_T_block S.far hP a c (ha.trans hc.symm)
    rw [ha] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine h2.trans ?_
    have h3 := mul_le_mul_of_nonneg_left hKP (by positivity : 0 ≤ 16 * Kp^2)
    rw [mul_pow, mul_pow]
    linarith
  have hpair (a c : g.X) (ha : g.index a = y) (hc : g.index c = y) :
      PairMoments g φ K V μ b τ α M 0 a c := by
    refine S.pair a c ?_ ?_
    · rw [ha, hc]
      simp [siteDist]
    · have h1 := norm_T_block S.far hPα a c (ha.trans hc.symm)
      rw [ha] at h1
      rw [ha, hc]
      have h2 := mul_nonneg hKp (tav_nonneg α V y)
      linarith
  have herr (a c : g.X) (ha : g.index a = y) (hc : g.index c = y) :
      M * (R + τ * (tav α V (g.index a)^2 + tav α V (g.index c)^2)) ≤
        M * (R + τ * (2 * (Kα * e))) := by
    rw [ha, hc]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hτ)) hM
    linarith
  have h := integral_log_gain_le g S.legal S.side φ hφ μ y (S.mean.mono fun v hv => hv y)
    (g.C φ K) (g.T φ K V) (A := b⁻¹ * d) (B₁ := M * (R + τ * (2 * (Kα * e))))
    (B₂ := M * (R + τ * (2 * (Kα * e)))) (D := 16 * Kp^2 * KP * e)
    (Vbv := Real.log g.L / (2*Real.pi) + Cbv + CLbv / b)
    (mul_nonneg (inv_nonneg.mpr hb.le) (Nat.cast_nonneg _)) hvar hD
    (fun a c ha hc => by
      have h1 := (hpair a c ha hc).1
      have h2 := herr a c ha hc
      have e1 : (((d+1 : ℕ) : ℝ) - 1) = d := by
        push_cast
        ring
      rw [e1, ← hR] at h1
      linarith)
    (fun a c ha hc => by
      have h1 := (hpair a c ha hc).2
      have h2 := herr a c ha hc
      rw [← hR] at h1
      linarith)
  refine h.trans ?_
  have h5 : d * CLbv / 2 * (b^2)⁻¹ ≤ d * CLbv / 2 * R :=
    mul_le_mul_of_nonneg_left (inv_sq_le_rpow S.strength) (by positivity)
  have h6 : b⁻¹ * d / 2 * (Real.log g.L / (2*Real.pi) + Cbv + CLbv / b) =
      (d * (Real.log g.L / (2*Real.pi)) / 2 + d * Cbv / 2) / b + d * CLbv / 2 * (b^2)⁻¹ := by
    field_simp
  have h7 : 0 ≤ M * R := mul_nonneg hM hR0
  have h8 : 0 ≤ M * (τ * (Kα * e)) :=
    mul_nonneg hM (mul_nonneg hτ (le_trans (sq_nonneg _) hKα))
  rw [h6]
  linarith

/-- The mean of the local cost at a fine site. -/
theorem step_cost_bound (S : StepPairs g φ K V μ b τ α M (4*Kp) aPred B)
    {αP KP Kα Cbv CLbv : ℝ} (hKp : 0 ≤ Kp) (hM : 0 ≤ M) (hτ : 0 ≤ τ) (hKP0 : 0 ≤ KP)
    (hKα0 : 0 ≤ Kα) (hCbv : 0 ≤ Cbv) (hCL : 0 ≤ CLbv)
    (hP : PredictNear g φ K V Kp αP) (hPα : PredictNear g φ K V Kp α)
    (hKP : ∀ y, tav αP V y ^ 2 ≤ KP * edgeCost V y)
    (hKα : ∀ y, tav α V y ^ 2 ≤ Kα * edgeCost V y)
    (hcov : ∀ z z' : g.X, siteDist z z' = 1 →
      g.C φ K z z + g.C φ K z' z' - 2 * g.C φ K z z' ≤ Cbv + CLbv / b) (x : g.X) :
    ∫ v, edgeCost v x ∂μ ≤
      4 * S0 * d * Cbv / b +
        132 * 18 * 64 * Kp^2 * KP * C4 * S0 / (g.L : ℝ)^2 * edgeCost V (g.index x) +
        4 * S0 * (d * CLbv + M) * b ^ (-(3/2 : ℝ)) +
        132 * 64 * C4 * S0 * M * Kα * (τ * edgeCost V (g.index x)) := by
  have := S.prob
  have hb : 0 < b := zero_lt_one.trans_le S.strength
  set R := b ^ (-(3/2 : ℝ)) with hR
  have hR0 : 0 ≤ R := Real.rpow_nonneg hb.le _
  have hS0 := S0_nonneg
  have hC4 := C4_pos
  have hL0 : (0 : ℝ) < g.L := by
    have := S.side
    exact_mod_cast (by omega : 0 < g.L)
  set c0 : ℝ := d * Cbv / b + (d * CLbv + M) * R with hc0
  set c1 : ℝ := 18 * Kp^2 * KP / (g.L : ℝ)^2 + M * Kα * τ with hc1
  have hc00 : 0 ≤ c0 := by positivity
  have hc10 : 0 ≤ c1 := by positivity
  have hpair : ∀ w w' : g.X, siteDist w w' = 1 → ∫ v, pairPow w' w 1 v ∂μ ≤
      c0 + c1 * (edgeCost V (g.index w') + edgeCost V (g.index w)) := by
    intro w w' hw
    have hw' : siteDist w' w = 1 := by
      rw [Bg.PathGeometry.dist_comm]
      exact hw
    have hblk : siteDist (g.index w') (g.index w) ≤ 3 :=
      (GluedGeometry.siteDist_index_le_two g S.legal w' w hw'.le).trans (by norm_num)
    have htα : ‖g.T φ K V w' - g.T φ K V w‖ ≤
        4 * Kp * (tav α V (g.index w') + tav α V (g.index w)) := by
      refine (norm_T_step S.far hPα w w' hw).trans
        (mul_le_mul_of_nonneg_right ?_ (add_nonneg (tav_nonneg _ _ _) (tav_nonneg _ _ _)))
      rw [div_le_iff₀ hL0]
      have h10 : (10 : ℝ) ≤ g.L := by exact_mod_cast S.side
      have := mul_le_mul_of_nonneg_left h10 hKp
      linarith
    have h1 := (S.pair w' w hblk htα).1
    have hsq : ‖g.T φ K V w' - g.T φ K V w‖^2 ≤
        18 * Kp^2 * KP / (g.L : ℝ)^2 * (edgeCost V (g.index w') + edgeCost V (g.index w)) := by
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_T_step S.far hP w w' hw) 2
      rw [mul_pow, div_pow] at h2
      refine h2.trans ?_
      have h3 : (tav αP V (g.index w') + tav αP V (g.index w))^2 ≤
          2 * (KP * edgeCost V (g.index w') + KP * edgeCost V (g.index w)) :=
        add_sq_le.trans (mul_le_mul_of_nonneg_left (add_le_add (hKP _) (hKP _)) two_pos.le)
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq (by ring))
    have h4 : b⁻¹ * d * (g.C φ K w' w' + g.C φ K w w - 2 * g.C φ K w' w) ≤
        d * Cbv / b + d * CLbv * R := by
      refine (mul_le_mul_of_nonneg_left (hcov w' w hw')
        (mul_nonneg (inv_nonneg.mpr hb.le) (Nat.cast_nonneg _))).trans ?_
      have h5 : d * CLbv * (b^2)⁻¹ ≤ d * CLbv * R :=
        mul_le_mul_of_nonneg_left (inv_sq_le_rpow S.strength) (by positivity)
      have h6 : b⁻¹ * d * (Cbv + CLbv / b) = d * Cbv / b + d * CLbv * (b^2)⁻¹ := by
        field_simp
      linarith
    have h7 : M * (R + τ * (tav α V (g.index w')^2 + tav α V (g.index w)^2)) ≤
        M * R + M * Kα * τ * (edgeCost V (g.index w') + edgeCost V (g.index w)) := by
      have h8 := mul_le_mul_of_nonneg_left (add_le_add (hKα (g.index w')) (hKα (g.index w)))
        (mul_nonneg hM hτ)
      linarith
    have e1 : (((d+1 : ℕ) : ℝ) - 1) = d := by
      push_cast
      ring
    rw [e1, ← hR] at h1
    rw [hc0, hc1]
    linarith
  refine (integral_edgeCost_le μ x (fun w => edgeCost V (g.index w))
    (fun w => GrowthAsm.edgeCost_nonneg V _) hc00 hc10 hpair).trans ?_
  have hsum := mul_le_mul_of_nonneg_left (sum_wt_edgeCost_le g S.legal x V)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 132) hc10)
  refine (add_le_add le_rfl hsum).trans (le_of_eq ?_)
  rw [hc0, hc1]
  ring

end SigmaModel.TiltGrowthMeans
