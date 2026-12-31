module

public import KPZ.Proofs.Sec11.Derivative.DiskSandwich
public import KPZ.Proofs.Sec11.Derivative.Parabolic
import KPZ.Proofs.Sec11.Derivative.AreaScale
import KPZ.Proofs.Sec11.Derivative.GaussianIntegral
import KPZ.Proofs.Sec11.Derivative.HeightReadout
import KPZ.Proofs.Sec11.Derivative.RemovedMass
import KPZ.Proofs.Sec11.Derivative.RemovedReadout
import KPZ.Proofs.Sec11.Derivative.StationaryUpper
import KPZ.Proofs.Sanity

/-! # The initial displacement is exponentially negligible

Remove two units of initial noise. At the one-unit observation, enlarge the
free heat segment by one more unit for the large-displacement bound. The
normalized mass with this additional free unit has the same parabolic envelope.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.DerivativeProof

/-- The probability of failure of the exponentially small displacement bound
tends to zero. -/
public theorem jump_mass_tendsto {η : Mollifier} {Cw : ℝ} (hCw : 1 ≤ Cw)
    (hbox : PeriodicBoxBounds.Stmt) (hheight : StationaryHeightBounds.Stmt)
    {δ c G : ℝ} (hG : HasUniformGrowthBounds η Cw δ c G)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Landscape × LimitHeight} {S : ℕ → StationaryScale η Cw}
    (hS : StrongLimitAlong P Z S) (d : DerivativeDisk) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n => (S n).P {ω |
      let a := (S n).T * d.times.1.1
      let b := (S n).T * d.times.1.2
      let D := (S n).radius η * κ
      ENNReal.ofReal (Real.exp (-(D ^ 2) / 16)) <
        diskInitialMass (S n) d (Icc a b) (jumpFactor a D) ω /
          diskInitialMass (S n) d (Icc a b) 1 ω}) atTop (𝓝 0) := by
  let τ := d.times.1.2 - d.times.1.1
  let D (n : ℕ) := (S n).radius η * κ
  let k (n : ℕ) := ENNReal.ofReal (Real.exp (D n ^ 2 / 8))
  let C := ∫ x : Plane, Real.exp (-(1 / (8 * τ)) * ‖x‖ ^ 2)
  have hτ : 0 < τ := sub_pos.mpr d.times.2
  have hc : 0 < 1 / (8 * τ) := by positivity
  have htail : Tendsto (fun n => (k n)⁻¹) atTop (𝓝 0) := by
    have hD : Tendsto D atTop atTop := (radius_tendsto_atTop hS.1).atTop_mul_const hκ
    have hQ : Tendsto (fun n => D n ^ 2 / 8) atTop atTop :=
      ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hD).atTop_div_const (by norm_num)
    have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp hQ
    simpa only [k, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, ENNReal.ofReal_zero,
      Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  apply ENNReal.tendsto_nhds_zero.2
  intro p hp
  let e := min (p / 3) 1
  have he : 0 < e := lt_min (ENNReal.div_pos hp.ne' (by norm_num)) zero_lt_one
  have hep : e + e < p := by
    by_cases hpt : p = ⊤
    · simp [e, hpt, ENNReal.add_lt_top]
    · have hq : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpt
      have hh : p / 3 + p / 3 < p := by
        rw [← ENNReal.ofReal_toReal hpt, ← ENNReal.ofReal_ofNat (n := 3),
          ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by linarith, hq⟩
      exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans_lt hh
  obtain ⟨V, _, henv⟩ := eventually_normalized_parabolic hCw hbox hheight hG hS d he
  filter_upwards [henv, htail.eventually_lt_const he,
    (time_mul_tendsto hS.1 hτ).eventually_ge_atTop (2 : ℝ),
    hS.1.1.eventually_gt_atTop 0, eventually_area_le_exp hS.1 hG (C := 2 * C) one_pos,
    (hS.1.1.atTop_mul_const (show 0 < κ ^ 2 / 16 by positivity)).eventually_ge_atTop (V + 1)]
    with n henv htail htime hT hArea hlarge
  let S₀ := S n
  let a := S₀.T * d.times.1.1
  let b := S₀.T * d.times.1.2
  let R := S₀.radius η
  let A := S₀.size η S₀.T
  let y := R • d.endpoint
  let H (ω : S₀.Ω) := center S₀.side (S₀.H a ω)
  let J := Icc (a + 2) b
  let N := Icc a b \ Icc a (a + 2)
  let B (ω : S₀.Ω) := smoothedHeight 1 (S₀.H b ω) y - cellMean S₀.side (S₀.H a ω)
  let X := jumpFactor a (D n)
  have hab : a + 2 ≤ b := by dsimp [τ] at htime; rw [mul_sub] at htime; dsimp [a, b, S₀]; linarith
  have hA₁ : 1 ≤ A := one_le_twoEndedGrowthSize η S₀.v S₀.Pp S₀.d S₀.ξp S₀.T
  have hA : 0 < A := zero_lt_one.trans_le hA₁
  have hR : 0 < R := Real.sqrt_pos.mpr (mul_pos hT hA)
  have hRT : R ^ 2 = S₀.T * A := Real.sq_sqrt (mul_nonneg hT.le hA.le)
  have hD : 0 ≤ D n := mul_nonneg hR.le hκ.le
  let g : Plane × Plane → ℝ≥0∞ := {p | D n < ‖p.2 - p.1‖}.indicator 1
  have hg : Measurable g := measurable_one.indicator
    (isOpen_lt continuous_const (continuous_snd.sub continuous_fst).norm).measurableSet
  have hg₁ (z : Plane × Plane) : g z ≤ 1 := Set.indicator_le_self _ _ _
  have hx : (fun X' : Path => g (X' a, X' (a + 1))) = X := by
    funext X'
    by_cases hh : D n < ‖X' (a + 1) - X' a‖ <;> simp [g, X, jumpFactor, hh]
  have hrem := initialMass_removal_upper_tail hCw S₀ zero_lt_two hab le_rfl y
    (show a ∈ Icc a (b + 1) from ⟨le_rfl, by linarith⟩)
    (show a + 1 ∈ Icc a (b + 1) from ⟨by linarith, by linarith⟩)
    g hg hg₁ (k := k n) (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top
  dsimp only at hrem
  rw [hx] at hrem
  let E₁ : Set S₀.Ω := {ω | k n * diskInitialMass S₀ d N X ω < diskInitialMass S₀ d (Icc a b) X ω}
  have hE₁ : S₀.P E₁ < e := hrem.trans_lt htail
  let E₂ : Set S₀.Ω := {ω | ¬ ∀ (j : ℝ), (j = 1 ∨ j = 2) → ∀ x : Plane,
    smoothedHeight j (H ω) (R • x) +
      freeHeight η S₀.d S₀.v S₀.ξ (a + 1) (b + 1) (R • x) y ω - B ω ≤
        A * (V - ‖x‖ ^ 2 / (8 * τ))}
  have hE₂ : S₀.P E₂ < e := henv
  have hl : 0 < S₀.side := (by norm_num : (0 : ℝ≥0∞) < 8).trans_le S₀.side_ge
  have hread := ae_removed_initialMass_readout S₀ (s := a) (t := b) (b := a - 1)
    (by linarith) hab y 1 measurable_one
  apply le_of_lt
  refine (measure_mono_ae (t := E₁ ∪ E₂) ?_).trans_lt
    ((measure_union_le _ _).trans_lt ((add_le_add hE₁.le hE₂.le).trans_lt hep))
  filter_upwards [hread, ae_centered_initialMass_one S₀ (show a < b by linarith) y]
    with ω hread hnorm hω
  by_contra hb
  have hM : diskInitialMass S₀ d (Icc a b) X ω ≤ k n * diskInitialMass S₀ d N X ω :=
    le_of_not_gt fun h => hb (Or.inl h)
  let M₂ := initialMass η S₀.d S₀.v S₀.ξ J (a - 1) (b + 1) y H 1 ω
  have hN : diskInitialMass S₀ d N X ω ≤
      ENNReal.ofReal (2 * Real.exp (-(D n ^ 2) / 4)) * M₂ := by
    unfold diskInitialMass
    rw [initialMass_cut_eq S₀ (s := a) (t := b) le_rfl y X ω]
    exact initialMass_removed_jump_bound (η := η) S₀.window.d_pos S₀.window.v_pos.le hl
      S₀.white.measurable_uncurry measurableSet_Icc (by linarith : a + 1 < b + 1)
      (Icc_subset_Icc (by linarith) (by linarith)) y H ω hD
  have hF (x : Plane) :
      freeHeight η S₀.d S₀.v S₀.ξ (a + 1) (b + 1) (R • x) y ω +
        smoothedHeight 2 (H ω) (R • x) - B ω ≤ A * (V - (1 / (8 * τ)) * ‖x‖ ^ 2) := by
    have h := not_not.mp (fun h => hb (Or.inr (show ω ∈ E₂ from h))) 2 (Or.inr rfl) x
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm ((8 * τ)⁻¹), add_comm] using h
  have h₂ : M₂ / ENNReal.ofReal (Real.exp (B ω)) ≤
      ENNReal.ofReal (R ^ 2) * ENNReal.ofReal (Real.exp (A * V)) * ENNReal.ofReal C := by
    change M₂ = _ at hread
    simp only [Pi.one_apply, one_mul, show a + 1 - (a - 1) = 2 by ring] at hread
    rw [hread]
    exact normalized_gaussian_upper hR hA₁ hc hF
  have hArea' : 2 * R ^ 2 * C ≤ Real.exp A := by
    rw [one_mul] at hArea
    change 2 * C * R ^ 2 ≤ Real.exp A at hArea
    convert hArea using 1
    ring
  have hh : (V + 1) * A ≤ D n ^ 2 / 16 := by
    have hp := mul_le_mul_of_nonneg_right hlarge hA.le
    change _ ≤ (R * κ) ^ 2 / 16
    rw [mul_pow, hRT]
    linarith only [hp]
  change ENNReal.ofReal (Real.exp (-(D n ^ 2) / 16)) <
    diskInitialMass S₀ d (Icc a b) X ω / diskInitialMass S₀ d (Icc a b) 1 ω at hω
  apply (not_lt_of_ge ?_) hω
  change diskInitialMass S₀ d (Icc a b) 1 ω = ENNReal.ofReal (Real.exp (B ω)) at hnorm
  rw [hnorm]
  calc
    _ ≤ (k n * (ENNReal.ofReal (2 * Real.exp (-(D n ^ 2) / 4)) * M₂)) /
        ENNReal.ofReal (Real.exp (B ω)) :=
      ENNReal.div_le_div_right (hM.trans (mul_le_mul' le_rfl hN)) _
    _ ≤ k n * (ENNReal.ofReal (2 * Real.exp (-(D n ^ 2) / 4)) *
        (ENNReal.ofReal (R ^ 2) * ENNReal.ofReal (Real.exp (A * V)) * ENNReal.ofReal C)) := by
      simp only [div_eq_mul_inv, mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (by simpa only [div_eq_mul_inv, mul_assoc] using h₂))
    _ = ENNReal.ofReal ((2 * R ^ 2 * C) * Real.exp (A * V - D n ^ 2 / 8)) := by
      have hC : 0 ≤ C := integral_nonneg fun _ => (Real.exp_pos _).le
      dsimp only [k]
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity : 0 ≤ R ^ 2 * Real.exp _),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.exp _),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      have hExp : Real.exp (D n ^ 2 / 8) * Real.exp (-(D n ^ 2) / 4) * Real.exp (A * V) =
          Real.exp (A * V - D n ^ 2 / 8) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      congr 1
      calc
        _ = (2 * R ^ 2 * C) *
              (Real.exp (D n ^ 2 / 8) * Real.exp (-(D n ^ 2) / 4) * Real.exp (A * V)) := by ring
        _ = _ := by rw [hExp]
    _ ≤ ENNReal.ofReal (Real.exp (-(D n ^ 2) / 16)) := by
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_right hArea' (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [hh]

end KPZ.DerivativeProof
