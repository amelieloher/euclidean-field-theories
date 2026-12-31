module

public import KPZ.Proofs.Sec11.LimitHeights.Spatial
import KPZ.Proofs.Sec11.Kernels.CutGeometry
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.PathEvents.Laplace
import KPZ.Proofs.Sec08.BoundedInput.PlaneConvex
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! Quadratic confinement and the Laplace estimate for the stationary update
(Step 1 of the proof of Theorem 11.1). -/

public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

namespace KPZ.LimitHeights

variable {η : Mollifier} {Cw : ℝ} (B : StationaryScale η Cw)

@[expose] def objective (u s t : ℝ) (ω : B.Ω) (y x : Plane) : ℝ :=
  B.heightSlice u ω x + B.landscape η s t x y ω

@[expose] def maximum (u s t : ℝ) (ω : B.Ω) (y : Plane) : ℝ :=
  ⨆ x, objective B u s t ω y x

@[expose] def confineRadius (M s t V : ℝ) : ℝ :=
  1 + 80 * (t - s) * M * V

private theorem weighted_readout {u V : ℝ} {ω : B.Ω} (hV : 0 ≤ V)
    (hW : spatialWeight B u 0 1 ω ≤ ENNReal.ofReal V) (x : Plane) :
    |B.heightSlice u ω x - B.heightSlice u ω 0| ≤ V * (1 + ‖x‖) := by
  have he : |B.heightSlice u ω x - B.heightSlice u ω 0| ≤ V * (1 + ‖x‖) ^ (9 / 10 : ℝ) := by
    refine (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mp
      ((ENNReal.ofReal_le_ofReal_iff hV).mp ?_)
    exact (le_iSup_of_le x (by rw [sub_zero, one_mul])).trans hW
  refine he.trans (mul_le_mul_of_nonneg_left ?_ hV)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
    (le_add_of_nonneg_right (norm_nonneg x) : 1 ≤ 1 + ‖x‖) (by norm_num : (9 / 10 : ℝ) ≤ 1)

theorem quadratic_outside {u s t M V α : ℝ} {ω : B.Ω}
    (hst : s < t) (hM : 1 ≤ M) (hV : 0 ≤ V) (hα : α ≤ 1)
    (hW : spatialWeight B u 0 1 ω ≤ ENNReal.ofReal V)
    (hG : weightedGain α (fun x y => B.gain η s t x y ω) ≤ ENNReal.ofReal V)
    {x y : Plane} (hy : ‖y‖ < M) (hx : confineRadius M s t V ≤ ‖x - y‖) :
    objective B u s t ω y x ≤ objective B u s t ω y y -
      (1 / (4 * (t - s))) * ‖x - y‖ ^ 2 := by
  let d := t - s
  let r := ‖x - y‖
  have hd : 0 < d := sub_pos.mpr hst
  have hN : 1 ≤ confineRadius M s t V := le_add_of_nonneg_right (by positivity)
  have hr : 1 ≤ r := hN.trans hx
  have hxy : ‖x‖ ≤ M + r := by
    have hh := norm_add_le (x - y) y
    rw [sub_add_cancel] at hh
    linarith only [hh, hy]
  have hg (z : Plane) : |B.gain η s t z y ω| ≤ V * (1 + ‖z‖ + ‖y‖) := by
    refine (KernelEstimates.weighted_pointwise hV hG z y).trans
      (mul_le_mul_of_nonneg_left ?_ hV)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      ((le_add_of_nonneg_right (norm_nonneg z)).trans (le_add_of_nonneg_right (norm_nonneg y))) hα
  have hh₁ := weighted_readout B hV hW x
  have hh₂ := weighted_readout B hV hW y
  have hg₁ := hg x
  have hg₂ := hg y
  have hlin : (B.heightSlice u ω x - B.heightSlice u ω y) +
      (B.gain η s t x y ω - B.gain η s t y y ω) ≤ 10 * M * V * (1 + r) := by
    have hp₁ := (le_abs_self _).trans hh₁
    have hp₂ := (neg_le_abs _).trans hh₂
    have hp₃ := (le_abs_self _).trans hg₁
    have hp₄ := (neg_le_abs _).trans hg₂
    have hsum : (1 + ‖x‖) + (1 + ‖y‖) +
        (1 + ‖x‖ + ‖y‖) + (1 + ‖y‖ + ‖y‖) ≤ 10 * M * (1 + r) := by
      nlinarith only [hM, hr, hy, hxy, mul_nonneg (sub_nonneg.mpr hM) (show 0 ≤ r by positivity)]
    nlinarith only [hp₁, hp₂, hp₃, hp₄, mul_le_mul_of_nonneg_left hsum hV]
  have hquad : 10 * M * V * (1 + r) ≤ (1 / (4 * d)) * r ^ 2 := by
    have hx' : 80 * d * M * V ≤ r := by
      change 1 + 80 * d * M * V ≤ r at hx
      linarith only [hx]
    rw [div_mul_eq_mul_div, one_mul]
    apply (le_div_iff₀ (show 0 < 4 * d by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_right hx' (show 0 ≤ r by positivity)
    have h : 0 ≤ (r - 1) * (40 * d * M * V) := mul_nonneg (sub_nonneg.mpr hr) (by positivity)
    nlinarith only [hh, h]
  change B.heightSlice u ω x + B.landscape η s t x y ω ≤
    B.heightSlice u ω y + B.landscape η s t y y ω - (1 / (4 * d)) * r ^ 2
  change _ + ((B.landscape η s t x y ω + r ^ 2 / (2 * d)) -
    (B.landscape η s t y y ω + ‖y - y‖ ^ 2 / (2 * d))) ≤ _ at hlin
  rw [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero] at hlin
  have he : r ^ 2 / (2 * d) = 2 * ((1 / (4 * d)) * r ^ 2) := by ring_nf
  rw [he] at hlin
  linarith only [hlin, hquad]

private theorem height_semiconvex {u : ℝ} {ω : B.Ω} (hT : 0 < B.T)
    (hper : IsPeriodic B.side (B.H (B.T * u) ω))
    (hval : ∀ x, B.heightSlice u ω x =
      (smoothedHeight 1 (B.H (B.T * u) ω) (B.radius η • x) -
        smoothedHeight 1 (B.H 0 ω) 0 -
        velocity η B.d B.v B.Pp B.ξp * (B.T * u)) / B.size η B.T) :
    ConvexOn ℝ univ fun x => B.heightSlice u ω x + B.T * ‖x‖ ^ 2 := by
  let R := B.radius η
  let A := B.size η B.T
  let H := B.H (B.T * u) ω
  let c := smoothedHeight 1 (B.H 0 ω) 0 + velocity η B.d B.v B.Pp B.ξp * (B.T * u)
  obtain ⟨C, hC⟩ := KPZ.Foundations.Tools.bounded_of_periodic (side_pos B) B.side_lt (h := _) hper
  have hc := BoundedInputProof.smooth_one_semiconvex H.continuous.measurable
    (fun z => (le_abs_self _).trans (hC z))
  let L : Plane →ₗ[ℝ] Plane := R • LinearMap.id
  have hL := hc.comp_linearMap L
  rw [preimage_univ] at hL
  have hh := (hL.add_const (-c)).smul (inv_nonneg.mpr (size_pos B B.T).le)
  have hq : ConvexOn ℝ (univ : Set Plane) (fun x => ‖x‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2
  convert hh.add (hq.smul (by positivity : 0 ≤ B.T / 2)) using 1
  funext x
  rw [hval x]
  change (smoothedHeight 1 H (R • x) - smoothedHeight 1 (B.H 0 ω) 0 -
      velocity η B.d B.v B.Pp B.ξp * (B.T * u)) / A + B.T * ‖x‖ ^ 2 =
    A⁻¹ * (smoothedHeight 1 H (R • x) + ‖R • x‖ ^ 2 / 2 + -c) + B.T / 2 * ‖x‖ ^ 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (radius_pos B hT), mul_pow,
    show R ^ 2 = B.T * A from KernelEstimates.radius_sq B.toKernelScale η hT.le]
  dsimp only [c]
  field_simp [show A ≠ 0 from (size_pos B _).ne']
  ring

theorem attained_laplace {u s t M V α : ℝ} {ω : B.Ω}
    (hT : 0 < B.T) (htime : B.T * s + 2 ≤ B.T * t) (hst : s < t)
    (hM : 1 ≤ M) (hV : 0 ≤ V) (hα : α ≤ 1)
    (hW : spatialWeight B u 0 1 ω ≤ ENNReal.ofReal V)
    (hG : weightedGain α (fun x y => B.gain η s t x y ω) ≤ ENNReal.ofReal V)
    (hper : IsPeriodic B.side (B.H (B.T * u) ω))
    (hval : ∀ x, B.heightSlice u ω x =
      (smoothedHeight 1 (B.H (B.T * u) ω) (B.radius η • x) -
        smoothedHeight 1 (B.H 0 ω) 0 -
        velocity η B.d B.v B.Pp B.ξp * (B.T * u)) / B.size η B.T)
    {y : Plane} (hy : ‖y‖ < M) :
    let A := B.size η B.T
    let r := B.radius η
    let N := confineRadius M s t V
    let κ := 1 / (4 * (t - s))
    let J := ∫ x, Real.exp (A * objective B u s t ω y x)
    IsAttainedMax (objective B u s t ω y) (maximum B u s t ω y) ∧
    (∀ x, objective B u s t ω y x = maximum B u s t ω y → ‖x‖ < M + N) ∧
    Integrable (fun x => Real.exp (A * objective B u s t ω y x)) ∧ 0 < J ∧
    -1 / A ≤ Real.log (r ^ 2 * J) / A - maximum B u s t ω y ∧
    Real.log (r ^ 2 * J) / A - maximum B u s t ω y ≤
      Real.log (Real.pi * r ^ 2 * (N ^ 2 + 1 / (A * κ))) / A := by
  dsimp only
  let N := confineRadius M s t V
  let κ := 1 / (4 * (t - s))
  have hk : 0 < κ := by dsimp [κ]; positivity
  have hN : 1 ≤ N := le_add_of_nonneg_right (by positivity [sub_pos.mpr hst])
  let f := objective B u s t ω y
  let L : Plane →ᵃ[ℝ] Plane × Plane := (AffineMap.id ℝ Plane).prod (AffineMap.const ℝ Plane y)
  have hh := (KernelEstimates.endpoint_semiconvex (η := η) B.toKernelScale hT htime ω).comp_affineMap L
  rw [preimage_univ] at hh
  have hc : ConvexOn ℝ univ (fun x => f x + 2 * B.T * ‖x‖ ^ 2) := by
    have h := (hh.add (height_semiconvex B hT hper hval)).add_const (-B.T * ‖y‖ ^ 2)
    convert h using 1
    funext x
    change (B.heightSlice u ω x + B.landscape η s t x y ω) + 2 * B.T * ‖x‖ ^ 2 =
      (B.landscape η s t x y ω + B.T * (‖x‖ ^ 2 + ‖y‖ ^ 2)) +
        (B.heightSlice u ω x + B.T * ‖x‖ ^ 2) + (-B.T * ‖y‖ ^ 2)
    ring
  have hquad := fun x => quadratic_outside B hst hM hV hα hW hG hy (x := x)
  obtain ⟨hi, hj, z, hz, hlo, hhi⟩ :=
    Foundations.semiconvexLaplace B.T (B.size η B.T) (B.radius η) κ N
      hT (size_pos B _) (radius_pos B hT) (KernelEstimates.radius_sq B.toKernelScale η hT.le)
      hk hN f y hc hquad
  have he : maximum B u s t ω y = f z := IsGreatest.csSup_eq
    ⟨mem_range_self _, forall_mem_range.mpr hz⟩
  rw [he]
  refine ⟨⟨hz, z, rfl⟩, fun x hx => ?_, hi, hj, hlo, hhi⟩
  have hxy : ‖x - y‖ < N := by
    by_contra! h
    have hp : 0 < κ * ‖x - y‖ ^ 2 :=
      mul_pos hk (pow_pos (zero_lt_one.trans_le (hN.trans h)) _)
    have hd := hquad x h
    change f x ≤ f y - κ * ‖x - y‖ ^ 2 at hd
    change f x = f z at hx
    linarith only [hp, hd, hx, hz y]
  have hh' := norm_add_le (x - y) y
  rw [sub_add_cancel] at hh'
  exact hh'.trans_lt (by linarith only [hxy, hy])

end KPZ.LimitHeights
