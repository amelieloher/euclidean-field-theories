module

public import SigmaModel.Defs.Stiff.Disk
public import SigmaModel.Proofs.Compact.Truncation.PenaltyBasics
public import SigmaModel.Proofs.Compact.Profiles.Growth
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# DiskCovariance: the radial, penalty and wall profiles (P2:L2784–2798)

The extended site term `penExtension + wallApprox / b` of the radial chord is nonnegative,
increases from the wall index zero, is eventually the disk site term inside the disk and
tends to infinity outside it.
-/

public section

open MeasureTheory Set Filter SigmaModel.Compact SigmaModel.Stiff
open scoped Topology

namespace SigmaModel.DiskCovariance

noncomputable section

/-! ## Second order integral remainders -/

/-- Taylor formula with integral remainder for a function with a double zero at the origin. -/
theorem remainder_eq {F G H : ℝ → ℝ} {s : ℝ}
    (hF : ∀ t ∈ uIcc 0 s, HasDerivAt F (G t) t)
    (hG : ∀ t ∈ uIcc 0 s, HasDerivAt G (H t) t)
    (hH : ContinuousOn H (uIcc 0 s)) (hF0 : F 0 = 0) (hG0 : G 0 = 0) :
    ∫ t in (0 : ℝ)..s, (s - t) * H t = F s := by
  have hd : ∀ t ∈ uIcc 0 s, HasDerivAt (fun u => (s - u) * G u + F u) ((s - t) * H t) t := by
    intro t ht
    refine ((((hasDerivAt_id t).const_sub s).mul (hG t ht)).add (hF t ht)).congr_deriv ?_
    simp only [id_eq]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuousOn_const.sub continuousOn_id).mul hH).intervalIntegrable]
  simp [hF0, hG0]

theorem remainder_nonneg {w : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s) (hw : ∀ t ∈ Icc 0 s, 0 ≤ w t) :
    0 ≤ ∫ t in (0 : ℝ)..s, (s - t) * w t :=
  intervalIntegral.integral_nonneg hs fun t ht => mul_nonneg (sub_nonneg.2 ht.2) (hw t ht)

private theorem remainder_integrable {w : ℝ → ℝ} (hw : ContinuousOn w (Ici 0))
    (c : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    IntervalIntegrable (fun t => (c - t) * w t) volume u v := by
  refine ((continuousOn_const.sub continuousOn_id).mul (hw.mono ?_)).intervalIntegrable
  exact fun t ht => (le_min hu hv).trans ht.1

theorem remainder_le {w w' : ℝ → ℝ} (hw : ContinuousOn w (Ici 0))
    (hw' : ContinuousOn w' (Ici 0)) {s : ℝ} (hs : 0 ≤ s) (h : ∀ t ∈ Icc 0 s, w t ≤ w' t) :
    ∫ t in (0 : ℝ)..s, (s - t) * w t ≤ ∫ t in (0 : ℝ)..s, (s - t) * w' t :=
  intervalIntegral.integral_mono_on hs (remainder_integrable hw s le_rfl hs)
    (remainder_integrable hw' s le_rfl hs)
    fun t ht => mul_le_mul_of_nonneg_left (h t ht) (sub_nonneg.2 ht.2)

theorem remainder_mono {w : ℝ → ℝ} (hw : ContinuousOn w (Ici 0))
    (hw0 : ∀ t, 0 ≤ t → 0 ≤ w t) {s s' : ℝ} (hs : 0 ≤ s) (h : s ≤ s') :
    ∫ t in (0 : ℝ)..s, (s - t) * w t ≤ ∫ t in (0 : ℝ)..s', (s' - t) * w t := by
  have hs' : 0 ≤ s' := hs.trans h
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (remainder_integrable hw s' le_rfl hs) (remainder_integrable hw s' hs hs')]
  have h1 : ∫ t in (0 : ℝ)..s, (s - t) * w t ≤ ∫ t in (0 : ℝ)..s, (s' - t) * w t :=
    intervalIntegral.integral_mono_on hs (remainder_integrable hw s le_rfl hs)
      (remainder_integrable hw s' le_rfl hs)
      fun t ht => mul_le_mul_of_nonneg_right (by linarith) (hw0 t ht.1)
  have h2 : 0 ≤ ∫ t in s..s', (s' - t) * w t :=
    intervalIntegral.integral_nonneg h
      fun t ht => mul_nonneg (sub_nonneg.2 ht.2) (hw0 t (hs.trans ht.1))
  linarith

/-! ## The radial chord -/

private def radialWeight (χ : PassProfile (1/4) (1/2)) (t : ℝ) : ℝ :=
  χ.f t * (1 - t^2) ^ (-(3/2 : ℝ)) + (1 - χ.f t)

private theorem radialWeight_continuousOn (χ : PassProfile (1/4) (1/2)) :
    ContinuousOn (radialWeight χ) (Ici 0) := by
  intro t (ht : 0 ≤ t)
  refine ContinuousAt.continuousWithinAt ?_
  by_cases h : t < 3/4
  · have hp : 1 - t^2 ≠ 0 := by nlinarith
    exact (χ.smooth.continuous.continuousAt.mul
      ((continuousAt_const.sub (continuousAt_id.pow 2)).rpow_const (Or.inl hp))).add
      (continuousAt_const.sub χ.smooth.continuous.continuousAt)
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [Ioi_mem_nhds (show (1/2 : ℝ) < t by linarith)] with u hu
    simp [radialWeight, χ.zero u (le_of_lt hu)]

private theorem radialWeight_nonneg (χ : PassProfile (1/4) (1/2)) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ radialWeight χ t := by
  unfold radialWeight
  refine add_nonneg ?_ (sub_nonneg.2 (χ.bounds t).2)
  by_cases h : t < 1/2
  · exact mul_nonneg (χ.bounds t).1 (Real.rpow_nonneg (by nlinarith) _)
  · rw [χ.zero t (not_lt.1 h), zero_mul]

theorem radialG_mono (χ : PassProfile (1/4) (1/2)) {s s' : ℝ} (hs : 0 ≤ s) (h : s ≤ s') :
    radialG χ s ≤ radialG χ s' :=
  remainder_mono (radialWeight_continuousOn χ) (fun _ => radialWeight_nonneg χ) hs h

theorem radialG_nonneg (χ : PassProfile (1/4) (1/2)) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ radialG χ s :=
  remainder_nonneg hs fun _ ht => radialWeight_nonneg χ ht.1

theorem radialG_eq (χ : PassProfile (1/4) (1/2)) {s : ℝ} (hs : 0 ≤ s) (h : s ≤ 1/4) :
    radialG χ s = 1 - Real.sqrt (1 - s^2) := by
  have hb : ∀ t ∈ uIcc 0 s, 0 ≤ t ∧ t ≤ 1/4 := by
    intro t ht
    rw [uIcc_of_le hs] at ht
    exact ⟨ht.1, ht.2.trans h⟩
  have hp : ∀ t ∈ uIcc 0 s, 0 < 1 - t^2 := fun t ht => by nlinarith [hb t ht]
  have hsq : ∀ t : ℝ, HasDerivAt (fun u : ℝ => 1 - u^2) (-(2 * t)) t := fun t => by
    simpa using (hasDerivAt_pow 2 t).const_sub 1
  refine remainder_eq (F := fun t => 1 - Real.sqrt (1 - t^2))
    (G := fun t => t / Real.sqrt (1 - t^2)) (H := radialWeight χ) ?_ ?_
    ((radialWeight_continuousOn χ).mono fun t ht => (hb t ht).1) (by simp) (by simp)
  · intro t ht
    refine (((hsq t).sqrt (hp t ht).ne').const_sub 1).congr_deriv ?_
    field_simp
  · intro t ht
    have h0 := Real.sqrt_pos.2 (hp t ht)
    refine ((hasDerivAt_id t).div ((hsq t).sqrt (hp t ht).ne') h0.ne').congr_deriv ?_
    have h3 : (1 - t^2) ^ (-(3/2 : ℝ)) = (Real.sqrt (1 - t^2) ^ 3)⁻¹ := by
      rw [Real.rpow_neg (hp t ht).le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul_natCast (hp t ht).le]
      norm_num
    rw [radialWeight, χ.one t (hb t ht).2, sub_self, add_zero, one_mul, h3]
    simp only [id_eq]
    field_simp
    rw [Real.sq_sqrt (hp t ht).le]
    ring

theorem radialChord_zero {d : ℕ} (χ : PassProfile (1/4) (1/2)) (z : Amb d) :
    radialChord χ z 0 = radialG χ ‖z‖ := by
  simp [radialChord]

/-! ## The wall -/

private def wallWeight (D : Tests) (ψ : PassProfile 1 2) (M : ℕ) (r : ℝ) : ℝ :=
  if r < 2*D.σ^2 then deriv (deriv D.wall) r * (1 - ψ.f (M*(2*D.σ^2 - r))) else 0

private theorem wall_contDiffOn {D : Tests} (hD : D.Valid) :
    ContDiffOn ℝ (↑(⊤ : ENat)) D.wall (Iio (2*D.σ^2)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hD
  exact h

private theorem wall_deriv_contDiffOn {D : Tests} (hD : D.Valid) :
    ContDiffOn ℝ (↑(⊤ : ENat)) (deriv D.wall) (Iio (2*D.σ^2)) :=
  (wall_contDiffOn hD).deriv_of_isOpen isOpen_Iio (by exact_mod_cast le_top)

private theorem wall_second_nonneg {D : Tests} (hD : D.Valid) {r : ℝ} (hr : r < 2*D.σ^2) :
    0 ≤ deriv (deriv D.wall) r := by
  have hc : ConvexOn ℝ (Iio (2*D.σ^2)) D.wall := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hD
    exact h
  have hm : MonotoneOn (deriv D.wall) (Iio (2*D.σ^2)) :=
    hc.monotoneOn_deriv fun x hx =>
      ((wall_contDiffOn hD).differentiableOn (by simp) x hx).differentiableAt
        (isOpen_Iio.mem_nhds hx)
  have h := hm.derivWithin_nonneg (x := r)
  rwa [derivWithin_of_isOpen isOpen_Iio hr] at h

private theorem wallWeight_nonneg {D : Tests} (hD : D.Valid) (ψ : PassProfile 1 2) (M : ℕ)
    (r : ℝ) : 0 ≤ wallWeight D ψ M r := by
  unfold wallWeight
  split_ifs with h
  · exact mul_nonneg (wall_second_nonneg hD h) (sub_nonneg.2 (ψ.bounds _).2)
  · exact le_rfl

private theorem wallWeight_mono {D : Tests} (hD : D.Valid) (ψ : PassProfile 1 2) {M M' : ℕ}
    (h : M ≤ M') (r : ℝ) : wallWeight D ψ M r ≤ wallWeight D ψ M' r := by
  unfold wallWeight
  split_ifs with hr
  · refine mul_le_mul_of_nonneg_left (sub_le_sub_left (ψ.anti ?_) _) (wall_second_nonneg hD hr)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
  · exact le_rfl

private theorem wallWeight_continuous {D : Tests} (hD : D.Valid) (ψ : PassProfile 1 2) (M : ℕ) :
    Continuous (wallWeight D ψ M) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have h0 : wallWeight D ψ 0 = fun _ => 0 := by
      funext r
      simp [wallWeight, ψ.one 0 zero_le_one]
    rw [h0]
    exact continuous_const
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine continuous_iff_continuousAt.2 fun r => ?_
  by_cases hr : r < 2*D.σ^2
  · have h2 : ContinuousAt (deriv (deriv D.wall)) r :=
      (((wall_deriv_contDiffOn hD).deriv_of_isOpen (m := 0) isOpen_Iio
        (by exact_mod_cast le_top)).continuousOn).continuousAt (isOpen_Iio.mem_nhds hr)
    have hψ : ContinuousAt (fun u => 1 - ψ.f (M*(2*D.σ^2 - u))) r :=
      (continuous_const.sub (ψ.smooth.continuous.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).continuousAt
    refine (h2.mul hψ).congr ?_
    filter_upwards [Iio_mem_nhds hr] with u hu
    have hu' : u < 2*D.σ^2 := hu
    simp [wallWeight, hu']
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    have hlt : 2*D.σ^2 - 1/M < r := by
      have : (0 : ℝ) < 1/M := by positivity
      linarith [not_lt.1 hr]
    filter_upwards [Ioi_mem_nhds hlt] with u (hu : 2*D.σ^2 - 1/M < u)
    unfold wallWeight
    split_ifs with h
    · have h1 : (M : ℝ)*(2*D.σ^2 - u) ≤ 1 := by
        have h2 : 2*D.σ^2 - u ≤ 1/M := by linarith
        rw [le_div_iff₀ hM'] at h2
        linarith
      rw [ψ.one _ h1, sub_self, mul_zero]
    · rfl

private theorem wallApprox_eq (D : Tests) (ψ : PassProfile 1 2) (M : ℕ) (s : ℝ) :
    wallApprox D ψ M s = ∫ r in (0 : ℝ)..s, (s - r) * wallWeight D ψ M r := rfl

theorem wallApprox_zero (D : Tests) (ψ : PassProfile 1 2) (s : ℝ) :
    wallApprox D ψ 0 s = 0 := by
  have h0 : ∀ r, wallWeight D ψ 0 r = 0 := fun r => by
    simp [wallWeight, ψ.one 0 zero_le_one]
  simp [wallApprox_eq, h0]

theorem wallApprox_nonneg {D : Tests} (hD : D.Valid) (ψ : PassProfile 1 2) (M : ℕ) {s : ℝ}
    (hs : 0 ≤ s) : 0 ≤ wallApprox D ψ M s :=
  remainder_nonneg hs fun r _ => wallWeight_nonneg hD ψ M r

private theorem wall_zero_near {D : Tests} (hD : D.Valid) {t : ℝ}
    (ht : t < D.σ^2/2) : D.wall =ᶠ[𝓝 t] fun _ => 0 := by
  have h0 : ∀ u ≤ D.σ^2/2, D.wall u = 0 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hD
    exact h
  filter_upwards [Iio_mem_nhds ht] with u hu using h0 u (le_of_lt hu)

/-- Below the wall the approximation is eventually the wall itself. -/
theorem wallApprox_eventually {D : Tests} (hD : D.Valid) (hσ : 0 < D.σ) (ψ : PassProfile 1 2)
    {s : ℝ} (hs : 0 ≤ s) (h : s < 2*D.σ^2) :
    ∀ᶠ M : ℕ in atTop, wallApprox D ψ M s = D.wall s := by
  have hgap : 0 < 2*D.σ^2 - s := by linarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2/(2*D.σ^2 - s))] with M hM
  rw [div_le_iff₀ hgap] at hM
  have hlt : ∀ t ∈ uIcc 0 s, t < 2*D.σ^2 := by
    intro t ht
    rw [uIcc_of_le hs] at ht
    exact ht.2.trans_lt h
  have hw : ∀ t ∈ uIcc 0 s, wallWeight D ψ M t = deriv (deriv D.wall) t := by
    intro t ht
    have h2 : 2 ≤ (M : ℝ)*(2*D.σ^2 - t) := by
      rw [uIcc_of_le hs] at ht
      exact hM.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (Nat.cast_nonneg M))
    simp [wallWeight, hlt t ht, ψ.zero _ h2]
  have h0 : D.wall 0 = 0 := (wall_zero_near hD (t := 0) (by positivity)).self_of_nhds
  have h1 : deriv D.wall 0 = 0 := by
    rw [(wall_zero_near hD (t := 0) (by positivity)).deriv_eq, deriv_const]
  rw [wallApprox_eq]
  refine remainder_eq (F := D.wall) (G := deriv D.wall) (H := wallWeight D ψ M) ?_ ?_
    (wallWeight_continuous hD ψ M).continuousOn h0 h1
  · intro t ht
    exact (((wall_contDiffOn hD).differentiableOn (by simp) t (hlt t ht)).differentiableAt
      (isOpen_Iio.mem_nhds (hlt t ht))).hasDerivAt
  · intro t ht
    rw [hw t ht]
    exact (((wall_deriv_contDiffOn hD).differentiableOn (by simp) t (hlt t ht)).differentiableAt
      (isOpen_Iio.mem_nhds (hlt t ht))).hasDerivAt

private theorem wall_large {D : Tests} (hD : D.Valid) (hσ : 0 < D.σ) (K : ℝ) :
    ∃ s, 0 ≤ s ∧ s < 2*D.σ^2 ∧ K < D.wall s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a, ha, c₁, c₂, hw⟩ := hD
  have h1 : Tendsto (fun u => 2*D.σ^2 - u) (𝓝[<] (2*D.σ^2)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun u => 2*D.σ^2 - u) (𝓝 (2*D.σ^2)) (𝓝 (2*D.σ^2 - 2*D.σ^2)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u (hu : u < 2*D.σ^2)
      exact sub_pos.2 hu
  have h2 : Tendsto (fun u => (2*D.σ^2 - u)⁻¹ + (c₁*u + c₂)) (𝓝[<] (2*D.σ^2)) atTop := by
    refine (tendsto_inv_nhdsGT_zero.comp h1).atTop_add (C := c₁*(2*D.σ^2) + c₂) ?_
    exact ((tendsto_const_nhds.mul tendsto_id).add tendsto_const_nhds).mono_left
      nhdsWithin_le_nhds
  have hpos : (0 : ℝ) < 2*D.σ^2 := by positivity
  obtain ⟨s, hs, hsK⟩ := (Filter.Eventually.and
    (Ioo_mem_nhdsLT (show max a 0 < 2*D.σ^2 from max_lt ha hpos))
    (h2.eventually_gt_atTop K)).exists
  refine ⟨s, (le_max_right a 0).trans hs.1.le, hs.2, ?_⟩
  rw [hw s ⟨(le_max_left a 0).trans_lt hs.1, hs.2⟩]
  linarith

/-- At and above the wall the approximation tends to infinity. -/
theorem wallApprox_tendsto {D : Tests} (hD : D.Valid) (hσ : 0 < D.σ) (ψ : PassProfile 1 2)
    {r : ℝ} (h : 2*D.σ^2 ≤ r) :
    Tendsto (fun M : ℕ => wallApprox D ψ M r) atTop atTop := by
  have hr : 0 ≤ r := le_trans (by positivity) h
  have hmono : Monotone fun M : ℕ => wallApprox D ψ M r := fun M M' hM =>
    remainder_le (wallWeight_continuous hD ψ M).continuousOn
      (wallWeight_continuous hD ψ M').continuousOn hr fun t _ => wallWeight_mono hD ψ hM t
  refine tendsto_atTop_atTop_of_monotone hmono fun K => ?_
  obtain ⟨s, hs, hs2, hsK⟩ := wall_large hD hσ K
  obtain ⟨M, hM⟩ := (wallApprox_eventually hD hσ ψ hs hs2).exists
  refine ⟨M, hsK.le.trans (hM ▸ ?_)⟩
  exact remainder_mono (wallWeight_continuous hD ψ M).continuousOn
    (fun t _ => wallWeight_nonneg hD ψ M t) hs (hs2.le.trans h)

/-! ## The penalty -/

private def penIntegrand (D : Tests) (v : ℝ) : ℝ :=
  growth (fun u => 1 - D.penProfile.f u) (v / (D.kpen*D.δ)) - 1

private def penValue (D : Tests) (r : ℝ) : ℝ :=
  D.ζ * ∫ v in (0 : ℝ)..r, penIntegrand D v

private theorem penIntegrand_smooth (D : Tests) :
    ContDiff ℝ (↑(⊤ : ENat)) (penIntegrand D) :=
  ((CompactProfiles.growth_smooth D.penProfile).comp
    (contDiff_id.div_const _)).sub contDiff_const

private theorem penIntegrand_zero {D : Tests} (hk : 0 < D.kpen*D.δ) {v : ℝ}
    (hv : v ≤ D.kpen*D.δ) : penIntegrand D v = 0 := by
  rw [penIntegrand, CompactProfiles.growth_one D.penProfile ((div_le_one hk).2 hv), sub_self]

private theorem penValue_eq {D : Tests} (hk : 0 < D.kpen*D.δ) (r : ℝ) :
    D.ζ * D.B (D.kpen*D.δ) (Real.sqrt (2*r)) = penValue D r := by
  unfold penValue Tests.B penalty
  congr 1
  rcases le_total 0 r with hr | hr
  · rw [Real.sq_sqrt (by linarith), mul_div_cancel_left₀ r two_ne_zero]
    rfl
  · rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]
    have h0 : ∫ v in (0 : ℝ)..r, penIntegrand D v = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro v hv
        rw [uIcc_of_ge hr] at hv
        exact penIntegrand_zero hk (hv.2.trans hk.le)
    simp [h0]

private theorem penValue_hasDerivAt (D : Tests) (r : ℝ) :
    HasDerivAt (penValue D) (D.ζ * penIntegrand D r) r := by
  have hc := (penIntegrand_smooth D).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul D.ζ

private theorem penExtension_eq_integral {D : Tests} (hk : 0 < D.kpen*D.δ)
    (χ : PassProfile (2*D.σ^2) (4*D.σ^2)) (s : ℝ) :
    penExtension D χ s =
      ∫ r in (0 : ℝ)..s, (s - r) * (χ.f r * (D.ζ * deriv (penIntegrand D) r)) := by
  have h1 : (fun r => D.ζ * D.B (D.kpen*D.δ) (Real.sqrt (2*r))) = penValue D :=
    funext (penValue_eq hk)
  have h2 : deriv (penValue D) = fun r => D.ζ * penIntegrand D r :=
    funext fun r => (penValue_hasDerivAt D r).deriv
  have h3 : deriv (fun r => D.ζ * penIntegrand D r) =
      fun r => D.ζ * deriv (penIntegrand D) r := by
    funext r
    exact deriv_const_mul_field D.ζ
  unfold penExtension
  simp only [h1, h2, h3, mul_assoc]

private theorem penIntegrand_deriv_nonneg {D : Tests} (hk : 0 < D.kpen*D.δ) (r : ℝ) :
    0 ≤ deriv (penIntegrand D) r := by
  have hg := (CompactProfiles.growth_smooth D.penProfile).differentiable (by simp)
  have hd : HasDerivAt (penIntegrand D)
      (deriv (growth (fun u => 1 - D.penProfile.f u)) (r / (D.kpen*D.δ)) *
        (1 / (D.kpen*D.δ))) r :=
    ((hg _).hasDerivAt.comp r ((hasDerivAt_id r).div_const _)).sub_const 1
  rw [hd.deriv, CompactProfiles.growth_deriv]
  refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg (by norm_num) ?_))
    (by positivity)
  by_cases h : r / (D.kpen*D.δ) ≤ 1
  · rw [D.penProfile.one _ h, sub_self, zero_div]
  · exact div_nonneg (sub_nonneg.2 (D.penProfile.bounds _).2)
      (zero_le_one.trans (not_le.1 h).le)

theorem penExtension_nonneg {D : Tests} (hk : 0 < D.kpen*D.δ) (hζ : 0 ≤ D.ζ)
    (χ : PassProfile (2*D.σ^2) (4*D.σ^2)) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ penExtension D χ s := by
  rw [penExtension_eq_integral hk]
  exact remainder_nonneg hs fun r _ =>
    mul_nonneg (χ.bounds r).1 (mul_nonneg hζ (penIntegrand_deriv_nonneg hk r))

theorem penExtension_eq {D : Tests} (hk : 0 < D.kpen*D.δ)
    (χ : PassProfile (2*D.σ^2) (4*D.σ^2)) {s : ℝ} (hs : 0 ≤ s) (h : s ≤ 2*D.σ^2) :
    penExtension D χ s = D.ζ * D.B (D.kpen*D.δ) (Real.sqrt (2*s)) := by
  have hsm := penIntegrand_smooth D
  rw [penExtension_eq_integral hk, penValue_eq hk]
  have h1 : ∫ r in (0 : ℝ)..s, (s - r) * (χ.f r * (D.ζ * deriv (penIntegrand D) r)) =
      ∫ r in (0 : ℝ)..s, (s - r) * (D.ζ * deriv (penIntegrand D) r) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hs] at hr
    rw [χ.one r (hr.2.trans h), one_mul]
  rw [h1]
  refine remainder_eq (F := penValue D) (G := fun r => D.ζ * penIntegrand D r)
    (H := fun r => D.ζ * deriv (penIntegrand D) r)
    (fun t _ => penValue_hasDerivAt D t)
    (fun t _ => ((hsm.differentiable (by simp) t).hasDerivAt).const_mul D.ζ)
    (continuous_const.mul (hsm.continuous_deriv (by exact_mod_cast le_top))).continuousOn
    (by simp [penValue]) ?_
  rw [penIntegrand_zero hk hk.le, mul_zero]

/-! ## The extended site term -/

/-- The smooth replacement of `diskSite` at wall index `N`, as in the statement. -/
@[expose] def wallSite {d : ℕ} (t : Tests) (radial : PassProfile (1/4) (1/2))
    (penCut : PassProfile (2*t.σ^2) (4*t.σ^2)) (wallCut : PassProfile 1 2) (b : ℝ)
    (N : ℕ) (v : Amb d) : ℝ :=
  penExtension t penCut (radialChord radial v 0) +
    wallApprox t wallCut N (radialChord radial v 0) / b

theorem diskRadius_pos {σ : ℝ} (hσ : 0 < σ) (h : σ < 1/10) : 0 < diskRadius σ := by
  have h2 : 0 < σ^2 := by positivity
  have h3 : σ^2 < 1/100 := by nlinarith
  exact Real.sqrt_pos.2 (by nlinarith)

private theorem chord_radius {σ : ℝ} (hσ : 0 < σ) (h : σ < 1/10) :
    1 - Real.sqrt (1 - diskRadius σ^2) = 2*σ^2 := by
  have h2 : 0 < σ^2 := by positivity
  have h3 : σ^2 < 1/100 := by nlinarith
  rw [diskRadius, Real.sq_sqrt (by nlinarith), sub_sub_cancel, Real.sqrt_sq (by linarith)]
  ring

variable {d : ℕ} {t : Tests} {radial : PassProfile (1/4) (1/2)}
  {penCut : PassProfile (2*t.σ^2) (4*t.σ^2)} {wallCut : PassProfile 1 2} {b : ℝ}

theorem wallSite_zero_le (ht : t.Valid) (hb : 0 < b) (N : ℕ) (v : Amb d) :
    wallSite t radial penCut wallCut b 0 v ≤ wallSite t radial penCut wallCut b N v := by
  have hr : 0 ≤ radialChord radial v 0 := by
    rw [radialChord_zero]
    exact radialG_nonneg radial (norm_nonneg v)
  unfold wallSite
  rw [wallApprox_zero, zero_div, add_zero]
  exact le_add_of_nonneg_right (div_nonneg (wallApprox_nonneg ht wallCut N hr) hb.le)

/-- Inside the disk the extended term is eventually the disk site term. -/
theorem wallSite_eventually (ht : t.Valid) (hσ : t.σ < 1/10) (hρ : diskRadius t.σ < 1/4)
    {v : Amb d} (hv : ‖v‖ < diskRadius t.σ) :
    ∀ᶠ N : ℕ in atTop, wallSite t radial penCut wallCut b N v = diskSite t b v := by
  obtain ⟨-, hk, -, -, -, -, -, -, -, -, hσ0, -, -, hδ, -⟩ := id ht
  have hr0 := diskRadius_pos hσ0 hσ
  set s := 1 - Real.sqrt (1 - ‖v‖^2) with hs
  have hchord : radialChord radial v 0 = s := by
    rw [radialChord_zero, radialG_eq radial (norm_nonneg v) (hv.trans hρ).le]
  have hs0 : 0 ≤ s := by
    rw [hs, sub_nonneg, Real.sqrt_le_one]
    nlinarith [sq_nonneg ‖v‖]
  have hs2 : s < 2*t.σ^2 := by
    rw [← chord_radius hσ0 hσ, hs]
    refine sub_lt_sub_left (Real.sqrt_lt_sqrt ?_ ?_) 1
    · have : diskRadius t.σ^2 ≤ 1 := by nlinarith
      linarith
    · have : ‖v‖^2 < diskRadius t.σ^2 := pow_lt_pow_left₀ hv (norm_nonneg v) two_ne_zero
      linarith
  filter_upwards [wallApprox_eventually ht hσ0 wallCut hs0 hs2] with N hN
  rw [wallSite, hchord, hN, penExtension_eq (mul_pos hk hδ) penCut hs0 hs2.le, diskSite]

/-- Outside the disk the extended term tends to infinity. -/
theorem wallSite_tendsto (ht : t.Valid) (hb : 0 < b) (hσ : t.σ < 1/10)
    (hρ : diskRadius t.σ < 1/4) {v : Amb d} (hv : diskRadius t.σ ≤ ‖v‖) :
    Tendsto (fun N : ℕ => wallSite t radial penCut wallCut b N v) atTop atTop := by
  obtain ⟨-, hk, hζ, -, -, -, -, -, -, -, hσ0, -, -, hδ, -⟩ := id ht
  have hr0 := diskRadius_pos hσ0 hσ
  have hchord : 2*t.σ^2 ≤ radialChord radial v 0 := by
    rw [radialChord_zero, ← chord_radius hσ0 hσ, ← radialG_eq radial hr0.le hρ.le]
    exact radialG_mono radial hr0.le hv
  have h0 : 0 ≤ radialChord radial v 0 := le_trans (by positivity) hchord
  refine tendsto_atTop_add_left_of_le atTop 0
    (fun _ => penExtension_nonneg (mul_pos hk hδ) hζ.le penCut h0) ?_
  exact (wallApprox_tendsto ht hσ0 wallCut hchord).atTop_div_const hb

end

end SigmaModel.DiskCovariance
