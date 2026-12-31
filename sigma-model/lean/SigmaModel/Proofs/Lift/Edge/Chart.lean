module

public import SigmaModel.Proofs.Lift.Edge.Geometry
public import SigmaModel.Proofs.Lift.Chart.Readout
public import SigmaModel.Proofs.Lift.Velocity.Chart
public import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry
public import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation

/-! Common chart of the completed patch for LiftOneEdge, L4018 and L4044. -/

public section

open scoped Matrix RealInnerProductSpace

namespace SigmaModel.LiftEdge

open LiftOneProof Tools Bg

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
    {H : Patch D X i} (R : Receiver H)

noncomputable def Receiver.coords : D.CommonCoords :=
  (fun j => ((spinNoise D.strength)⁻¹ • Bg.spinProj (R.pole : Amb n)
    (R.W j.1 : Amb n) : Amb n) j.2,
    (D.chart.commonFrame R.pole R.W)ᵀ *ᵥ D.chart.coordinates R.Q R.W)

private theorem positive_of_scaled {e q : Sph n} {b t : ℝ} (hb : 0 < b)
    (ht : t ≤ Real.sqrt b) (h : Real.sqrt b * ‖(q : Amb n) - e‖ ≤ t) :
    0 < inner ℝ (e : Amb n) (q : Amb n) := by
  have hn : ‖(q : Amb n) - e‖ ≤ 1 := by
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.2 hb)
    simpa only [mul_one] using h.trans ht
  exact (by norm_num : 0 < (1 / 2 : ℝ)).trans_le (inner_ge_half_of_chord e q hn)

theorem Receiver.output_positive (j : AuxCoarse D) :
    0 < inner ℝ (R.pole : Amb n) (R.W j : Amb n) :=
  positive_of_scaled H.strength_pos H.scale (R.complete_output_small j)

theorem Receiver.parent_positive (y : AuxFine D) :
    0 < inner ℝ (R.W (D.chart.parent y) : Amb n) (R.Q y : Amb n) := by
  have hs : 1 ≤ H.s := by linarith [H.log]
  have ht : 2 * H.s ≤ H.s ^ 45 := by
    calc
      _ ≤ H.s ^ 2 := by nlinarith [H.log]
      _ ≤ _ := pow_le_pow_right₀ hs (by decide)
  exact positive_of_scaled H.strength_pos (ht.trans H.scale) (R.complete_parent_small y)

theorem Receiver.coord_output (j : D.OutputCoord) :
    |R.coords.1 j| ≤ Real.sqrt D.strength * ‖(R.W j.1 : Amb n) - R.pole‖ := by
  change ‖((spinNoise D.strength)⁻¹ • Bg.spinProj (R.pole : Amb n)
    (R.W j.1 : Amb n) : Amb n) j.2‖ ≤ _
  exact (PiLp.norm_apply_le _ _).trans (by
    simpa only [LocScore.chartCoord, spinNoise, inv_inv] using
      chartCoord_norm_le_chord D.strength R.pole (R.W j.1))

theorem Receiver.coord_input (j : D.InputCoord) :
    |R.coords.2 j| ≤ Real.sqrt D.strength * ‖(R.Q j.1 : Amb n) - R.W (D.chart.parent j.1)‖ := by
  let z := D.chart.coordinates R.Q R.W
  let O := D.chart.commonFrame R.pole R.W
  have h := LiftVelocity.coordinatesAt_frame_transpose D.chart R.pole R.W z j.1
  have hanti : -1 < inner ℝ (R.W (D.chart.parent j.1) : Amb n) (R.pole : Amb n) := by
    rw [real_inner_comm]
    linarith [R.output_positive (D.chart.parent j.1)]
  have hh := (ShortestRotation.proof n (R.W (D.chart.parent j.1)) R.pole hanti).1
  change |(Oᵀ *ᵥ z) j| ≤ _
  calc
    _ ≤ ‖LiftFlat.coordinatesAt (Oᵀ *ᵥ z) j.1‖ := PiLp.norm_apply_le _ _
    _ = ‖LiftFlat.coordinatesAt z j.1‖ := by rw [h, hh]
    _ ≤ _ := by
      change ‖(spinNoise D.strength)⁻¹ • Bg.spinProj (R.W (D.chart.parent j.1) : Amb n)
        (R.Q j.1 : Amb n)‖ ≤ _
      simpa only [LocScore.chartCoord, spinNoise, inv_inv] using
        chartCoord_norm_le_chord D.strength (R.W (D.chart.parent j.1)) (R.Q j.1)

theorem Receiver.coords_box : R.coords ∈ D.commonBox 55 := by
  have hs : 1 ≤ H.s := by linarith [H.log]
  have ht : 2 * H.s ≤ H.s ^ 55 := by
    calc
      _ ≤ H.s ^ 2 := by nlinarith [H.log]
      _ ≤ _ := pow_le_pow_right₀ hs (by decide)
  change ‖R.coords.1‖ ≤ H.s ^ 45 ∧ ‖R.coords.2‖ ≤ H.s ^ (55 : ℝ)
  rw [show (55 : ℝ) = (55 : ℕ) by norm_num, Real.rpow_natCast]
  refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_,
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_⟩
  · exact (R.coord_output j).trans (R.complete_output_small j.1)
  · exact (R.coord_input j).trans ((R.complete_parent_small j.1).trans ht)

theorem Receiver.output_read : D.chart.outputAt R.pole R.coords.1 = R.W := by
  classical
  funext j
  have hg : spinNoise D.strength ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 H.strength_pos).ne'
  have hp : (spinChartProject R.pole R.coords.1 j : Amb n) =
      (spinNoise D.strength)⁻¹ • Bg.spinProj (R.pole : Amb n) (R.W j : Amb n) := by
    change Bg.spinProj (R.pole : Amb n) ((spinNoise D.strength)⁻¹ •
      Bg.spinProj (R.pole : Amb n) (R.W j : Amb n)) = _
    rw [Bg.ZonalWeighted.proj_smul]
    have hz := Bg.ZonalWeighted.height_proj R.pole (R.W j : Amb n)
    change inner ℝ (R.pole : Amb n) (Bg.spinProj (R.pole : Amb n) (R.W j : Amb n)) = 0 at hz
    conv_lhs => rw [Bg.spinProj, hz, zero_smul, sub_zero]
  have hv : Bg.spinGraphChart R.pole
      (spinNoise D.strength • spinChartProject R.pole R.coords.1 j) = (R.W j : Amb n) := by
    change Bg.ZonalWeighted.graph R.pole
      (spinNoise D.strength • (spinChartProject R.pole R.coords.1 j : Amb n)) = _
    rw [hp, smul_smul, mul_inv_cancel₀ hg, one_smul]
    exact Bg.ZonalWeighted.graph_proj R.pole (R.W j) (R.output_positive j).le
  unfold LiftChart.outputAt
  change (if h : Bg.spinGraphChart R.pole
    (spinNoise D.strength • spinChartProject R.pole R.coords.1 j) ∈ Metric.sphere 0 1 then
      ⟨_, h⟩ else R.pole) = R.W j
  simp only [hv, (R.W j).property, dite_true]

theorem Receiver.common_read : D.commonRead R.pole R.coords = (R.Q, R.W) := by
  unfold LiftStepData.commonRead
  rw [R.output_read]
  have hanti (x : AuxFine D) :
      -1 < inner ℝ (R.pole : Amb n) (R.W (D.chart.parent x) : Amb n) := by
    linarith [R.output_positive (D.chart.parent x)]
  change (D.chart.read R.W (D.chart.commonFrame R.pole R.W *ᵥ
    ((D.chart.commonFrame R.pole R.W)ᵀ *ᵥ D.chart.coordinates R.Q R.W)), R.W) = _
  rw [LiftVelocity.frame_mul_transpose D.chart R.pole R.W hanti]
  congr 1
  apply LiftChartReadout.proof D.chart
  · change Real.exp 1 ≤ D.strength
    calc
      _ ≤ Real.exp (Real.log D.strength) := Real.exp_le_exp.mpr (by linarith [H.log])
      _ = _ := Real.exp_log H.strength_pos
  · intro x
    refine ⟨R.parent_positive x, ?_⟩
    have h := (chartCoord_norm_le_chord D.strength (R.W (D.chart.parent x)) (R.Q x)).trans
      (R.complete_parent_small x)
    have hs : 1 ≤ H.s := by linarith [H.log]
    change ‖(spinNoise D.strength)⁻¹ • Bg.spinProj (R.W (D.chart.parent x) : Amb n)
      (R.Q x : Amb n)‖ ≤ H.s ^ 60
    rw [spinNoise, inv_inv]
    refine h.trans ?_
    calc
      _ ≤ H.s ^ 2 := by nlinarith [H.log]
      _ ≤ _ := pow_le_pow_right₀ hs (by decide)

/-- Uniform coefficient for the exponentially weighted coordinate bounds. -/
noncomputable def coordConstant (a : ℝ) (L : ℕ) : ℝ :=
  8 * (2 + a⁻¹) * Real.exp (3 * a * L)

theorem coordConstant_one {a : ℝ} (ha : 0 < a) (L : ℕ) :
    1 ≤ coordConstant a L := by
  unfold coordConstant
  have h := Real.one_le_exp (show 0 ≤ 3 * a * L by positivity)
  have hi := inv_nonneg.mpr ha.le
  nlinarith

omit [NeZero L] in
private theorem length_exp {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (hL : (1 : ℝ) ≤ L) :
    2 + d ≤ (2 + a⁻¹) * Real.exp (a * L * d) := by
  have he := Real.add_one_le_exp (a * L * d)
  have he' : 1 ≤ Real.exp (a * L * d) := Real.one_le_exp (by positivity)
  have hm := mul_le_mul_of_nonneg_right hL (mul_nonneg ha.le hd)
  have h : d ≤ a⁻¹ * Real.exp (a * L * d) := by
    rw [← div_eq_inv_mul, le_div_iff₀ ha]
    nlinarith
  nlinarith

theorem Receiver.output_coord_weight (a : ℝ) (ha : 0 < a) (j : D.OutputCoord) :
    |R.coords.1 j| ≤ coordConstant a L * R.weight a *
      Real.exp (2 * a * L * H.B.dist 0 j.1) := by
  refine (R.coord_output j).trans ((R.complete_output_bound a ha.le j.1).trans ?_)
  let d := H.B.dist 0 j.1
  have hd : 0 ≤ d := dist_nonneg _ _ _
  have hz : 0 ≤ R.weight a := (R.weight_one a).trans' zero_le_one
  have h := length_exp (L := L) ha hd H.side
  change 8 * (2 + d) * Real.exp (a * L * (3 + d)) * R.weight a ≤ _
  calc
    _ ≤ 8 * ((2 + a⁻¹) * Real.exp (a * L * d)) *
        Real.exp (a * L * (3 + d)) * R.weight a := by gcongr
    _ = _ := by
      change _ = coordConstant a L * R.weight a * Real.exp (2 * a * L * d)
      unfold coordConstant
      rw [show a * L * (3 + d) = 3 * a * L + a * L * d by ring, Real.exp_add,
        show 2 * a * L * d = a * L * d + a * L * d by ring, Real.exp_add]
      ring

theorem Receiver.input_coord_weight (a : ℝ) (ha : 0 < a) (j : D.InputCoord) :
    |R.coords.2 j| ≤ coordConstant a L * R.weight a *
      Real.exp (2 * a * L * H.B.dist 0 (D.chart.parent j.1)) := by
  refine (R.coord_input j).trans ((R.complete_parent_bound a ha.le j.1).trans ?_)
  let d := H.B.dist 0 (D.chart.parent j.1)
  have hd : 0 ≤ d := dist_nonneg _ _ _
  have hz : 0 ≤ R.weight a := (R.weight_one a).trans' zero_le_one
  change 2 * Real.exp (a * L * (2 + d)) * R.weight a ≤ _
  have he : Real.exp (a * L * (2 + d)) ≤
      Real.exp (3 * a * L) * Real.exp (2 * a * L * d) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_nonneg (mul_nonneg ha.le (Nat.cast_nonneg L)) hd]
  calc
    _ ≤ 2 * (Real.exp (3 * a * L) * Real.exp (2 * a * L * d)) * R.weight a := by gcongr
    _ ≤ _ := by
      change _ ≤ coordConstant a L * R.weight a * Real.exp (2 * a * L * d)
      unfold coordConstant
      have h : 2 ≤ 8 * (2 + a⁻¹) := by linarith [inv_nonneg.mpr ha.le]
      calc
        _ = 2 * (Real.exp (3 * a * L) * R.weight a * Real.exp (2 * a * L * d)) := by ring
        _ ≤ (8 * (2 + a⁻¹)) * _ := mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by ring

theorem Receiver.coords_weight (a : ℝ) (ha : 0 < a) (Y : AuxCoarse D)
    (j : D.InputCoord ⊕ D.OutputCoord) :
    |Sum.elim R.coords.2 R.coords.1 j| ≤
      (coordConstant a L * Real.exp (2 * a * L) * R.weight a *
        Real.exp (2 * a * L * H.B.dist 0 Y)) * D.polyWeight (4 * a) Y j := by
  have hZ : 0 ≤ H.B.dist 0 Y := dist_nonneg _ _ _
  have hz : 0 ≤ R.weight a := (R.weight_one a).trans' zero_le_one
  have hC : 0 ≤ coordConstant a L := (coordConstant_one ha L).trans' zero_le_one
  cases j with
  | inl j =>
    refine (R.input_coord_weight a ha j).trans ?_
    have hb := LiftChordProof.parentDist_lower (liftAux L D.strength) H.lawful 0 H.auxCoarse
      j.1 Y
    rw [H.side_eq] at hb
    change H.B.dist (D.chart.parent j.1) Y * L ≤ _ at hb
    have ht := dist_triangle H.B 0 Y (D.chart.parent j.1)
    rw [dist_symm H.B Y (D.chart.parent j.1)] at ht
    have hd := parentDist_nonneg (liftAux L D.strength) D.grid 0 j.1 Y
    have hle : 2 * a * L * H.B.dist 0 (D.chart.parent j.1) ≤
        2 * a * L + 2 * a * L * H.B.dist 0 Y +
          4 * a * (liftAux L D.strength).liftParentDist D.grid 0 j.1 Y := by
      nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 * a * L by positivity),
        mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * a by positivity), mul_nonneg ha.le hd]
    change _ ≤ _ * Real.exp (4 * a * (liftAux L D.strength).liftParentDist D.grid 0 j.1 Y)
    calc
      _ ≤ coordConstant a L * R.weight a * Real.exp
          (2 * a * L + 2 * a * L * H.B.dist 0 Y +
            4 * a * (liftAux L D.strength).liftParentDist D.grid 0 j.1 Y) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by positivity)
      _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
  | inr j =>
    refine (R.output_coord_weight a ha j).trans ?_
    have ht := dist_triangle H.B 0 Y j.1
    rw [dist_symm H.B Y j.1] at ht
    have hd := dist_nonneg H.B j.1 Y
    have hle : 2 * a * L * H.B.dist 0 j.1 ≤
        2 * a * L + 2 * a * L * H.B.dist 0 Y + 4 * a * L * H.B.dist j.1 Y := by
      nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 * a * L by positivity),
        mul_nonneg (mul_nonneg ha.le (Nat.cast_nonneg L)) hd]
    change _ ≤ _ * Real.exp (4 * a * L * H.B.dist j.1 Y)
    calc
      _ ≤ coordConstant a L * R.weight a * Real.exp
          (2 * a * L + 2 * a * L * H.B.dist 0 Y + 4 * a * L * H.B.dist j.1 Y) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by positivity)
      _ = _ := by rw [Real.exp_add, Real.exp_add]; ring

end SigmaModel.LiftEdge
