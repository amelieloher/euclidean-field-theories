module

public import SigmaModel.Proofs.Stiff.DiskCovariance.Profiles
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# GradNormalizedWallLimit: the site factor of the wall approximations (P2:L2465–2497, L3188)

`siteFactor m s = exp (-b penExtension s - wallApprox m s)` and its limit `siteLimit`. The factors
and their first derivatives are bounded by `C exp (-λ s)` for any `λ`, uniformly from some wall
index on, and converge pointwise to the limit factor and its derivative.
-/

public section

open MeasureTheory Set Filter SigmaModel.Compact SigmaModel.Stiff
open scoped Topology

namespace SigmaModel.GradNormalizedWallLimit

noncomputable section

/-! ## The wall -/

/-- The second derivative used by `wallApprox`. -/
private def wallSecond (D : Tests) (ψ : PassProfile 1 2) (m : ℕ) (r : ℝ) : ℝ :=
  if r < 2*D.σ^2 then deriv (deriv D.wall) r * (1 - ψ.f (m*(2*D.σ^2 - r))) else 0

private def wallSlope (D : Tests) (ψ : PassProfile 1 2) (m : ℕ) (s : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..s, wallSecond D ψ m r

section Wall

variable {D : Tests} (hD : D.Valid)
include hD

private theorem sigma_pos : 0 < D.σ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := hD
  exact h

private theorem cap_pos : 0 < 2*D.σ^2 := by
  have := sigma_pos hD
  positivity

private theorem wall_contDiffOn : ContDiffOn ℝ (↑(⊤ : ℕ∞)) D.wall (Iio (2*D.σ^2)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hD
  exact h

private theorem wall_near_top : ∃ a < 2*D.σ^2, ∃ c₁ c₂ : ℝ, ∀ u ∈ Ioo a (2*D.σ^2),
    D.wall u = (2*D.σ^2 - u)⁻¹ + c₁*u + c₂ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hD
  exact h

private theorem wall_zero_eventually {t : ℝ} (ht : t < D.σ^2/2) :
    D.wall =ᶠ[𝓝 t] fun _ => 0 := by
  have h0 : ∀ u ≤ D.σ^2/2, D.wall u = 0 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hD
    exact h
  filter_upwards [Iio_mem_nhds ht] with u hu using h0 u (le_of_lt hu)

private theorem wall_hasDerivAt {s : ℝ} (hs : s < 2*D.σ^2) :
    HasDerivAt D.wall (deriv D.wall s) s :=
  (((wall_contDiffOn hD).differentiableOn (by simp) s hs).differentiableAt
    (isOpen_Iio.mem_nhds hs)).hasDerivAt

private theorem wall1_contDiffOn :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (deriv D.wall) (Iio (2*D.σ^2)) :=
  (wall_contDiffOn hD).deriv_of_isOpen isOpen_Iio (by exact_mod_cast le_top)

private theorem wall1_hasDerivAt {s : ℝ} (hs : s < 2*D.σ^2) :
    HasDerivAt (deriv D.wall) (deriv (deriv D.wall) s) s :=
  (((wall1_contDiffOn hD).differentiableOn (by simp) s hs).differentiableAt
    (isOpen_Iio.mem_nhds hs)).hasDerivAt

private theorem wall2_continuousOn :
    ContinuousOn (deriv (deriv D.wall)) (Iio (2*D.σ^2)) :=
  ((wall1_contDiffOn hD).deriv_of_isOpen (m := 0) isOpen_Iio
    (by exact_mod_cast le_top)).continuousOn

private theorem wall2_nonneg {r : ℝ} (hr : r < 2*D.σ^2) : 0 ≤ deriv (deriv D.wall) r := by
  have hc : ConvexOn ℝ (Iio (2*D.σ^2)) D.wall := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hD
    exact h
  have hm : MonotoneOn (deriv D.wall) (Iio (2*D.σ^2)) :=
    hc.monotoneOn_deriv fun x hx =>
      (wall_hasDerivAt hD hx).differentiableAt
  have h := hm.derivWithin_nonneg (x := r)
  rwa [derivWithin_of_isOpen isOpen_Iio hr] at h

private theorem wallSecond_nonneg (ψ : PassProfile 1 2) (m : ℕ) (r : ℝ) :
    0 ≤ wallSecond D ψ m r := by
  unfold wallSecond
  split_ifs with h
  · exact mul_nonneg (wall2_nonneg hD h) (sub_nonneg.2 (ψ.bounds _).2)
  · exact le_rfl

omit hD in
private theorem wallSecond_zero (ψ : PassProfile 1 2) {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (hr : 2*D.σ^2 - 1/m ≤ r) : wallSecond D ψ m r = 0 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  unfold wallSecond
  split_ifs with h
  · have h1 : (m : ℝ)*(2*D.σ^2 - r) ≤ 1 := by
      have h2 : 2*D.σ^2 - r ≤ 1/m := by linarith
      rw [le_div_iff₀ hm'] at h2
      linarith
    rw [ψ.one _ h1, sub_self, mul_zero]
  · rfl

private theorem wall2_zero {r : ℝ} (hr : r < D.σ^2/2) : deriv (deriv D.wall) r = 0 := by
  have h : deriv D.wall =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [(wall_zero_eventually hD hr).eventually_nhds] with u hu
    rw [Filter.EventuallyEq.deriv_eq hu, deriv_const]
  rw [h.deriv_eq, deriv_const]

private theorem wallSecond_small (ψ : PassProfile 1 2) (m : ℕ) {r : ℝ} (hr : r < D.σ^2/2) :
    wallSecond D ψ m r = 0 := by
  unfold wallSecond
  split_ifs
  · rw [wall2_zero hD hr, zero_mul]
  · rfl

private theorem wallSecond_continuous (ψ : PassProfile 1 2) {m : ℕ} (hm : 1 ≤ m) :
    Continuous (wallSecond D ψ m) := by
  refine continuous_iff_continuousAt.2 fun r => ?_
  by_cases hr : r < 2*D.σ^2
  · have h2 : ContinuousAt (deriv (deriv D.wall)) r :=
      (wall2_continuousOn hD).continuousAt (isOpen_Iio.mem_nhds hr)
    have hψ : ContinuousAt (fun u => 1 - ψ.f (m*(2*D.σ^2 - u))) r :=
      (continuous_const.sub (ψ.smooth.continuous.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).continuousAt
    refine (h2.mul hψ).congr ?_
    filter_upwards [Iio_mem_nhds hr] with u hu
    have hu' : u < 2*D.σ^2 := hu
    simp [wallSecond, hu']
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    have hm' : (0 : ℝ) < 1/(m : ℝ) := by
      have : (0 : ℝ) < m := by exact_mod_cast hm
      positivity
    have hlt : 2*D.σ^2 - 1/m < r := by linarith [not_lt.1 hr]
    filter_upwards [Ioi_mem_nhds hlt] with u (hu : 2*D.σ^2 - 1/m < u)
    exact (wallSecond_zero ψ hm hu.le).symm

private theorem wallSlope_hasDerivAt (ψ : PassProfile 1 2) {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    HasDerivAt (wallSlope D ψ m) (wallSecond D ψ m s) s :=
  ((wallSecond_continuous hD ψ hm).integral_hasStrictDerivAt 0 s).hasDerivAt

private theorem wallSlope_monotone (ψ : PassProfile 1 2) {m : ℕ} (hm : 1 ≤ m) :
    Monotone (wallSlope D ψ m) :=
  monotone_of_hasDerivAt_nonneg (wallSlope_hasDerivAt hD ψ hm) (wallSecond_nonneg hD ψ m)

private theorem wallSlope_nonpos (ψ : PassProfile 1 2) (m : ℕ) {s : ℝ} (hs : s ≤ 0) :
    wallSlope D ψ m s = 0 := by
  have hσ := pow_pos (sigma_pos hD) 2
  unfold wallSlope
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
  intro r hr
  rw [uIcc_of_ge hs] at hr
  exact wallSecond_small hD ψ m (by linarith [hr.2])

private theorem wallSlope_nonneg (ψ : PassProfile 1 2) {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    0 ≤ wallSlope D ψ m s := by
  rcases le_total s 0 with h | h
  · rw [wallSlope_nonpos hD ψ m h]
  · exact (wallSlope_nonpos hD ψ m le_rfl).symm.trans_le (wallSlope_monotone hD ψ hm h)

private theorem wall_hasDerivAt_approx (ψ : PassProfile 1 2) {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    HasDerivAt (wallApprox D ψ m) (wallSlope D ψ m s) s := by
  have hc := wallSecond_continuous hD ψ hm
  have h2 : Continuous fun r => r * wallSecond D ψ m r := continuous_id.mul hc
  have he : wallApprox D ψ m = fun t => t * wallSlope D ψ m t -
      ∫ r in (0 : ℝ)..t, r * wallSecond D ψ m r := by
    funext t
    change (∫ r in (0 : ℝ)..t, (t - r) * wallSecond D ψ m r) = _
    unfold wallSlope
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((hc.intervalIntegrable _ _).const_mul t) (h2.intervalIntegrable _ _)]
    simp only [sub_mul]
  rw [he]
  refine (((hasDerivAt_id s).mul (wallSlope_hasDerivAt hD ψ hm s)).sub
    (h2.integral_hasStrictDerivAt 0 s).hasDerivAt).congr_deriv ?_
  simp

private theorem wall_tangent (ψ : PassProfile 1 2) {m : ℕ} (hm : 1 ≤ m) (r s : ℝ) :
    wallApprox D ψ m r + wallSlope D ψ m r * (s - r) ≤ wallApprox D ψ m s := by
  have hmono := wallSlope_monotone hD ψ hm
  have hint : ∀ u v : ℝ, IntervalIntegrable (wallSlope D ψ m) volume u v :=
    fun u v => hmono.intervalIntegrable
  have hftc : ∀ u v : ℝ, ∫ t in u..v, wallSlope D ψ m t =
      wallApprox D ψ m v - wallApprox D ψ m u := fun u v =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => wall_hasDerivAt_approx hD ψ hm t) (hint u v)
  rcases le_total r s with h | h
  · have := intervalIntegral.integral_mono_on h intervalIntegrable_const (hint r s)
      fun t ht => hmono ht.1
    rw [intervalIntegral.integral_const, hftc, smul_eq_mul] at this
    linarith
  · have := intervalIntegral.integral_mono_on h (hint s r) intervalIntegrable_const
      fun t ht => hmono ht.2
    rw [intervalIntegral.integral_const, hftc, smul_eq_mul] at this
    linarith

omit hD in
private theorem wallApprox_zero_point (ψ : PassProfile 1 2) (m : ℕ) : wallApprox D ψ m 0 = 0 := by
  simp [wallApprox]

private theorem wall_nonneg_approx (ψ : PassProfile 1 2) {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    0 ≤ wallApprox D ψ m s := by
  have h := wall_tangent hD ψ hm 0 s
  rwa [wallApprox_zero_point, wallSlope_nonpos hD ψ m le_rfl, zero_mul, add_zero] at h

private theorem wall1_zero : deriv D.wall 0 = 0 := by
  have hσ := pow_pos (sigma_pos hD) 2
  rw [(wall_zero_eventually hD (t := 0) (by positivity)).deriv_eq, deriv_const]

private theorem wall_at_zero : D.wall 0 = 0 := by
  have hσ := pow_pos (sigma_pos hD) 2
  exact (wall_zero_eventually hD (t := 0) (by positivity)).self_of_nhds

private theorem uIcc_below {s : ℝ} (hs : s < 2*D.σ^2) {r : ℝ} (hr : r ∈ uIcc 0 s) :
    r < 2*D.σ^2 := by
  have h0 := cap_pos hD
  exact lt_of_le_of_lt hr.2 (max_lt h0 hs)

private theorem wall1_integral {s : ℝ} (hs : s < 2*D.σ^2) :
    ∫ r in (0 : ℝ)..s, deriv (deriv D.wall) r = deriv D.wall s := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => wall1_hasDerivAt hD (uIcc_below hD hs hr))
    ((wall2_continuousOn hD).mono fun r hr => uIcc_below hD hs hr).intervalIntegrable,
    wall1_zero hD, sub_zero]

/-- Below the cut-off region the slope and the approximation are those of the wall. -/
private theorem wall_eq_below (ψ : PassProfile 1 2) {m : ℕ} (hm : 1 ≤ m)
    (hsmall : 2/(m : ℝ) ≤ 2*D.σ^2) {s : ℝ} (hs : s ≤ 2*D.σ^2 - 2/m) :
    wallSlope D ψ m s = deriv D.wall s ∧ wallApprox D ψ m s = D.wall s := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h2m : (0 : ℝ) < 2/m := by positivity
  have hslope : ∀ t ≤ 2*D.σ^2 - 2/m, wallSlope D ψ m t = deriv D.wall t := by
    intro t ht
    have htA : t < 2*D.σ^2 := by linarith
    rcases le_total t 0 with h0 | h0
    · have hσ := pow_pos (sigma_pos hD) 2
      rw [wallSlope_nonpos hD ψ m h0, (wall_zero_eventually hD
        (show t < D.σ^2/2 by linarith)).deriv_eq, deriv_const]
    · rw [← wall1_integral hD htA]
      refine intervalIntegral.integral_congr fun r hr => ?_
      have hrA := uIcc_below hD htA hr
      have h2 : 2 ≤ (m : ℝ)*(2*D.σ^2 - r) := by
        rw [uIcc_of_le h0] at hr
        have h3 : 2/(m : ℝ) ≤ 2*D.σ^2 - r := by linarith [hr.2]
        rw [div_le_iff₀ hm'] at h3
        linarith
      simp only [wallSecond, ite_eq_left hrA, ψ.zero _ h2, sub_zero, mul_one]
  refine ⟨hslope s hs, ?_⟩
  have hlt : ∀ t ∈ uIcc 0 s, t ≤ 2*D.σ^2 - 2/m := fun t ht =>
    ht.2.trans (max_le (by linarith) hs)
  have h1 : ∫ t in (0 : ℝ)..s, wallSlope D ψ m t =
      wallApprox D ψ m s - wallApprox D ψ m 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => wall_hasDerivAt_approx hD ψ hm t)
      (wallSlope_monotone hD ψ hm).intervalIntegrable
  have h2 : ∫ t in (0 : ℝ)..s, deriv D.wall t = D.wall s - D.wall 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => wall_hasDerivAt hD (by linarith [hlt t ht]))
      ((wall1_contDiffOn hD).continuousOn.mono fun t ht =>
        show t < 2*D.σ^2 by linarith [hlt t ht]).intervalIntegrable
  rw [intervalIntegral.integral_congr fun t ht => hslope t (hlt t ht), h2,
    wall_at_zero hD, wallApprox_zero_point, sub_zero, sub_zero] at h1
  exact h1.symm

/-- The slope never exceeds that of the wall at the start of the cut-off region. -/
private theorem wallSlope_le (ψ : PassProfile 1 2) {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    wallSlope D ψ m s ≤ deriv D.wall (2*D.σ^2 - 1/m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set p := 2*D.σ^2 - 1/(m : ℝ) with hp
  have hpA : p < 2*D.σ^2 := by
    have : (0 : ℝ) < 1/m := by positivity
    linarith
  have h1 : wallSlope D ψ m s ≤ wallSlope D ψ m p := by
    rcases le_total s p with h | h
    · exact wallSlope_monotone hD ψ hm h
    · have h0 : ∫ r in p..s, wallSecond D ψ m r = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)),
          intervalIntegral.integral_zero]
        intro r hr
        rw [uIcc_of_le h] at hr
        exact wallSecond_zero ψ hm hr.1
      have hc := wallSecond_continuous hD ψ hm
      unfold wallSlope
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 p) (hc.intervalIntegrable p s), h0, add_zero]
  refine h1.trans ?_
  rcases le_total p 0 with h0 | h0
  · have hσ := pow_pos (sigma_pos hD) 2
    rw [wallSlope_nonpos hD ψ m h0, (wall_zero_eventually hD
      (show p < D.σ^2/2 by linarith)).deriv_eq, deriv_const]
  · rw [← wall1_integral hD hpA]
    refine intervalIntegral.integral_mono_on h0
      ((wallSecond_continuous hD ψ hm).intervalIntegrable _ _)
      ((wall2_continuousOn hD).mono fun r hr => uIcc_below hD hpA hr).intervalIntegrable
      fun r hr => ?_
    have hrA : r < 2*D.σ^2 := lt_of_le_of_lt hr.2 hpA
    rw [wallSecond, ite_eq_left hrA]
    exact mul_le_of_le_one_right (wall2_nonneg hD hrA) (sub_le_self _ (ψ.bounds _).1)

/-- The slope is controlled by the wall factor, uniformly in the wall index. -/
private theorem slope_exp_bound (ψ : PassProfile 1 2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, 1 ≤ m → ∀ s,
      wallSlope D ψ m s * Real.exp (-(wallApprox D ψ m s / 2)) ≤ M := by
  have hA := cap_pos hD
  have hσ := pow_pos (sigma_pos hD) 2
  obtain ⟨a, ha, c₁, c₂, hw⟩ := wall_near_top hD
  set A := 2*D.σ^2 with hAdef
  have hmax : max (max a 0) (D.σ^2/2) < A :=
    max_lt (max_lt ha hA) (by rw [hAdef]; linarith)
  obtain ⟨a', ha'1, ha'2⟩ := exists_between hmax
  have haa : a < a' := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt ha'1
  have ha0 : 0 < a' := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt ha'1
  have hslope_top : ∀ u ∈ Ioo a A, deriv D.wall u = ((A - u)⁻¹)^2 + c₁ := by
    intro u hu
    have he : D.wall =ᶠ[𝓝 u] fun t => (A - t)⁻¹ + c₁*t + c₂ := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht using hw t ht
    have hne : A - u ≠ 0 := (sub_pos.2 hu.2).ne'
    have hd : HasDerivAt (fun t => (A - t)⁻¹ + c₁*t + c₂) (((A - u)⁻¹)^2 + c₁) u := by
      refine (((((hasDerivAt_id u).const_sub A).inv hne).add
        ((hasDerivAt_id u).const_mul c₁)).add_const c₂).congr_deriv ?_
      simp only [id_eq, neg_neg, mul_one, one_div, inv_pow]
    rw [he.deriv_eq, hd.deriv]
  have hmono : ∀ u v : ℝ, u ≤ v → v < A → deriv D.wall u ≤ deriv D.wall v := by
    intro u v huv hv
    rcases lt_or_ge v 0 with h0 | h0
    · rw [(wall_zero_eventually hD (show u < D.σ^2/2 by linarith)).deriv_eq,
        (wall_zero_eventually hD (show v < D.σ^2/2 by linarith)).deriv_eq]
      simp only [deriv_const, le_refl]
    have hcont : ContinuousOn (deriv D.wall) (Iio A) := (wall1_contDiffOn hD).continuousOn
    have hm : MonotoneOn (deriv D.wall) (Iio A) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iio A) hcont
        (fun x hx => (wall1_hasDerivAt hD (s := x)
          (interior_subset (s := Iio A) hx)).hasDerivWithinAt)
        fun x hx => wall2_nonneg hD (r := x) (interior_subset (s := Iio A) hx)
    exact hm (huv.trans_lt hv) hv huv
  have hK0 : 0 ≤ deriv D.wall a' := by
    have := hmono 0 a' ha0.le ha'2
    rwa [wall1_zero hD] at this
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (2/(A - a') + 2/A + 1)
  have hM₁0 : (0 : ℝ) < M₁ := by
    have h1 : 0 < A - a' := sub_pos.2 ha'2
    have : 0 ≤ 2/(A - a') + 2/A + 1 := by positivity
    linarith
  have hK1 : 0 ≤ deriv D.wall (A - 1/M₁) := by
    have h1 : (0 : ℝ) < 1/M₁ := by positivity
    have := wallSlope_le hD ψ (m := M₁) (by exact_mod_cast hM₁0) 0
    rwa [wallSlope_nonpos hD ψ M₁ le_rfl] at this
  set E : ℝ := Real.exp ((|c₁| * A + |c₂|)/2) with hE
  have hE0 : 0 < E := Real.exp_pos _
  refine ⟨deriv D.wall a' + deriv D.wall (A - 1/M₁) + (64 + |c₁|) * E,
    by positivity, fun m hm s => ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hb : 0 ≤ (64 + |c₁|) * E := by positivity
  have hexp1 : Real.exp (-(wallApprox D ψ m s / 2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have := wall_nonneg_approx hD ψ hm s; linarith)
  have hh0 := wallSlope_nonneg hD ψ hm s
  have hle : wallSlope D ψ m s * Real.exp (-(wallApprox D ψ m s / 2)) ≤
      wallSlope D ψ m s := mul_le_of_le_one_right hh0 hexp1
  -- the bound on the wall itself near the cap
  have hval : ∀ u ∈ Ioo a A, (A - u)⁻¹ - (|c₁| * A + |c₂|) ≤ D.wall u ∨ u < 0 := by
    intro u hu
    rcases lt_or_ge u 0 with h0 | h0
    · exact Or.inr h0
    left
    rw [hw u hu]
    have h1 : |c₁ * u| ≤ |c₁| * A := by
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left hu.2.le (abs_nonneg _)
    linarith [neg_abs_le (c₁*u), neg_abs_le c₂]
  have hpow : ∀ t : ℝ, 0 ≤ t → ∀ k : ℝ, 0 < k → t^2 * Real.exp (-(t/k)) ≤ 4*k^2 := by
    intro t ht k hk
    have h1 : t/(2*k) ≤ Real.exp (t/(2*k)) := by
      linarith [Real.add_one_le_exp (t/(2*k))]
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [← Real.exp_nat_mul, div_pow, div_le_iff₀ (by positivity)] at h2
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
    refine h2.trans_eq ?_
    rw [show ((2 : ℕ) : ℝ) * (t/(2*k)) = t/k by push_cast; ring]
    ring
  by_cases hbig : 2/(m : ℝ) < A - a'
  swap
  · -- finitely many small indices
    have hmM : (m : ℝ) ≤ M₁ := by
      have h1 : (m : ℝ) ≤ 2/(A - a') := by
        rw [le_div_iff₀ (sub_pos.2 ha'2)]
        have := not_lt.1 hbig
        rw [le_div_iff₀ hm'] at this
        linarith
      have : (0 : ℝ) ≤ 2/A := by positivity
      linarith
    have h2 : A - 1/(m : ℝ) ≤ A - 1/M₁ :=
      sub_le_sub_left (one_div_le_one_div_of_le hm' hmM) _
    have h3 : A - 1/(M₁ : ℝ) < A := by
      have : (0 : ℝ) < 1/M₁ := by positivity
      linarith
    have := (wallSlope_le hD ψ hm s).trans (hmono _ _ h2 h3)
    linarith
  have h2A : 2/(m : ℝ) ≤ A := by linarith
  set p := A - 2/(m : ℝ) with hp
  have h2m : (0 : ℝ) < 2/m := by positivity
  have hpa : a' < p := by linarith
  have hpA : p < A := by linarith
  rcases le_total s p with hs | hs
  · obtain ⟨h1, h2⟩ := wall_eq_below hD ψ hm h2A hs
    rcases le_total s a' with hsa | hsa
    · have := h1.trans_le (hmono s a' hsa ha'2)
      linarith
    have hsA : s < A := hs.trans_lt hpA
    have hsI : s ∈ Ioo a A := ⟨haa.trans_le hsa, hsA⟩
    have hs0 : ¬ s < 0 := by linarith
    have hv := (hval s hsI).resolve_right hs0
    set t := (A - s)⁻¹ with ht
    have ht0 : 0 ≤ t := inv_nonneg.2 (sub_pos.2 hsA).le
    have he : Real.exp (-(wallApprox D ψ m s / 2)) ≤ Real.exp (-(t/2)) * E := by
      rw [h2, hE, ← Real.exp_add, Real.exp_le_exp]
      linarith
    have hprod : wallSlope D ψ m s * Real.exp (-(wallApprox D ψ m s / 2)) ≤
        (t^2 + |c₁|) * (Real.exp (-(t/2)) * E) := by
      refine mul_le_mul ?_ he (Real.exp_pos _).le (by positivity)
      rw [h1, hslope_top s hsI]
      exact add_le_add le_rfl (le_abs_self _)
    have hq : (t^2 + |c₁|) * Real.exp (-(t/2)) ≤ 64 + |c₁| := by
      rw [add_mul]
      refine add_le_add ((hpow t ht0 2 two_pos).trans (by norm_num)) ?_
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (by linarith))
    rw [← mul_assoc] at hprod
    have := hprod.trans (mul_le_mul_of_nonneg_right hq hE0.le)
    linarith
  · have hpI : p ∈ Ioo a A := ⟨haa.trans hpa, hpA⟩
    have hp1 : A - 1/(m : ℝ) ∈ Ioo a A := by
      have h1 : (0 : ℝ) < 1/m := by positivity
      have h2 : 1/(m : ℝ) ≤ 2/m := div_le_div_of_nonneg_right one_le_two hm'.le
      exact ⟨by linarith, by linarith⟩
    have h1 : wallSlope D ψ m s ≤ (m : ℝ)^2 + |c₁| := by
      refine (wallSlope_le hD ψ hm s).trans ?_
      rw [← hAdef, hslope_top _ hp1, sub_sub_cancel, one_div, inv_inv]
      exact add_le_add le_rfl (le_abs_self _)
    have h2 : (m : ℝ)/2 - (|c₁| * A + |c₂|) ≤ wallApprox D ψ m s := by
      have hmonoW : wallApprox D ψ m p ≤ wallApprox D ψ m s := by
        have := wall_tangent hD ψ hm p s
        have := mul_nonneg (wallSlope_nonneg hD ψ hm p) (sub_nonneg.2 hs)
        linarith
      rw [(wall_eq_below hD ψ hm h2A le_rfl).2] at hmonoW
      have hp0 : ¬ p < 0 := by linarith
      have hv := (hval p hpI).resolve_right hp0
      rw [hp, sub_sub_cancel, inv_div] at hv
      exact hv.trans hmonoW
    have he : Real.exp (-(wallApprox D ψ m s / 2)) ≤ Real.exp (-((m : ℝ)/4)) * E := by
      rw [hE, ← Real.exp_add, Real.exp_le_exp]
      linarith
    have hprod : wallSlope D ψ m s * Real.exp (-(wallApprox D ψ m s / 2)) ≤
        ((m : ℝ)^2 + |c₁|) * (Real.exp (-((m : ℝ)/4)) * E) :=
      mul_le_mul h1 he (Real.exp_pos _).le (by positivity)
    have hq : ((m : ℝ)^2 + |c₁|) * Real.exp (-((m : ℝ)/4)) ≤ 64 + |c₁| := by
      rw [add_mul]
      refine add_le_add ((hpow m hm'.le 4 (by norm_num)).trans (by norm_num)) ?_
      exact mul_le_of_le_one_right (abs_nonneg _)
        (Real.exp_le_one_iff.2 (by linarith))
    rw [← mul_assoc] at hprod
    have := hprod.trans (mul_le_mul_of_nonneg_right hq hE0.le)
    linarith

end Wall

/-! ## The limit wall factor -/

/-- The wall factor of the regular integrand as a function of half the squared chord. -/
@[expose] def wallLimit (D : Tests) (s : ℝ) : ℝ :=
  if s < 2*D.σ^2 then Real.exp (-D.wall s) else 0

private theorem wallLimit_contDiff {D : Tests} (hD : D.Valid) : ContDiff ℝ 1 (wallLimit D) := by
  obtain ⟨a, ha, c₁, c₂, hw⟩ := wall_near_top hD
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  by_cases hs : s < 2*D.σ^2
  · refine (((wall_contDiffOn hD).contDiffAt (isOpen_Iio.mem_nhds hs)).of_le
      (by exact_mod_cast le_top)).neg.exp.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs] with u hu
    have hu' : u < 2*D.σ^2 := hu
    simp [wallLimit, hu']
  · have has : a < s := ha.trans_le (not_lt.1 hs)
    have hg : ContDiff ℝ 1 fun u =>
        expNegInvGlue (2*D.σ^2 - u) * Real.exp (-(c₁*u + c₂)) :=
      (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).mul
        ((contDiff_const.mul contDiff_id).add contDiff_const).neg.exp
    refine hg.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds has] with u hu
    unfold wallLimit
    split_ifs with h
    · have hp : ¬ 2*D.σ^2 - u ≤ 0 := by linarith
      rw [hw u ⟨hu, h⟩, expNegInvGlue, ite_eq_right hp, ← Real.exp_add]
      congr 1
      ring
    · rw [expNegInvGlue.zero_of_nonpos (by linarith [not_lt.1 h]), zero_mul]

private theorem wallLimit_deriv_below {D : Tests} (hD : D.Valid) {s : ℝ} (hs : s < 2*D.σ^2) :
    deriv (wallLimit D) s = Real.exp (-D.wall s) * -deriv D.wall s := by
  have he : wallLimit D =ᶠ[𝓝 s] fun u => Real.exp (-D.wall u) := by
    filter_upwards [Iio_mem_nhds hs] with u hu
    have hu' : u < 2*D.σ^2 := hu
    simp [wallLimit, hu']
  have hd : HasDerivAt (fun u => Real.exp (-D.wall u))
      (Real.exp (-D.wall s) * -deriv D.wall s) s := (wall_hasDerivAt hD hs).neg.exp
  rw [he.deriv_eq, hd.deriv]

private theorem wallLimit_deriv_above {D : Tests} {s : ℝ} (hs : 2*D.σ^2 ≤ s) :
    deriv (wallLimit D) s = 0 := by
  refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun u => ?_)
  have h0 : wallLimit D s = 0 := ite_eq_right (not_lt.2 hs)
  rw [h0]
  unfold wallLimit
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-! ## The penalty -/

private theorem hasDerivAt_twice {g : ℝ → ℝ} (hc : Continuous g) (s : ℝ) :
    HasDerivAt (fun t => ∫ r in (0 : ℝ)..t, (t - r) * g r) (∫ r in (0 : ℝ)..s, g r) s := by
  have h2 : Continuous fun r => r * g r := continuous_id.mul hc
  have he : (fun t => ∫ r in (0 : ℝ)..t, (t - r) * g r) =
      fun t => t * (∫ r in (0 : ℝ)..t, g r) - ∫ r in (0 : ℝ)..t, r * g r := by
    funext t
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((hc.intervalIntegrable _ _).const_mul t) (h2.intervalIntegrable _ _)]
    simp only [sub_mul]
  rw [he]
  refine (((hasDerivAt_id s).mul (hc.integral_hasStrictDerivAt 0 s).hasDerivAt).sub
    (h2.integral_hasStrictDerivAt 0 s).hasDerivAt).congr_deriv ?_
  simp

private def penSecond (D : Tests) (χ : PassProfile (2*D.σ^2) (4*D.σ^2)) (r : ℝ) : ℝ :=
  χ.f r * deriv (deriv fun u => D.ζ * D.B (D.kpen*D.δ) (Real.sqrt (2*u))) r

private theorem penExtension_eq_second (D : Tests) (χ : PassProfile (2*D.σ^2) (4*D.σ^2)) :
    penExtension D χ = fun s => ∫ r in (0 : ℝ)..s, (s - r) * penSecond D χ r := by
  funext s
  simp only [penExtension, penSecond, mul_assoc]

private theorem penalty_facts {D : Tests} (hD : D.Valid)
    (χ : PassProfile (2*D.σ^2) (4*D.σ^2)) :
    Continuous (penSecond D χ) ∧ (∀ r, r ≤ 0 → penSecond D χ r = 0) ∧
      ∀ r, 4*D.σ^2 ≤ r → penSecond D χ r = 0 := by
  have hk : 0 < D.kpen*D.δ := by
    obtain ⟨-, h1, -, -, -, -, -, -, -, -, -, -, -, h2, -⟩ := hD
    exact mul_pos h1 h2
  set G := fun v => growth (fun u => 1 - D.penProfile.f u) (v / (D.kpen*D.δ)) - 1 with hG
  have hGs : ContDiff ℝ (↑(⊤ : ℕ∞)) G :=
    ((CompactProfiles.growth_smooth D.penProfile).comp
      (contDiff_id.div_const _)).sub contDiff_const
  have hG0 : ∀ v ≤ D.kpen*D.δ, G v = 0 := fun v hv => by
    rw [hG]
    simp only [CompactProfiles.growth_one D.penProfile ((div_le_one hk).2 hv), sub_self]
  have hf : (fun u => D.ζ * D.B (D.kpen*D.δ) (Real.sqrt (2*u))) =
      fun u => D.ζ * ∫ v in (0 : ℝ)..u, G v := by
    funext r
    unfold Tests.B penalty
    congr 1
    rcases le_total 0 r with hr | hr
    · rw [Real.sq_sqrt (by linarith), mul_div_cancel_left₀ r two_ne_zero]
    · rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]
      have h0 : ∫ v in (0 : ℝ)..r, G v = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
        · simp
        · intro v hv
          rw [uIcc_of_ge hr] at hv
          exact hG0 v (hv.2.trans hk.le)
      simp [h0]
  have h1 : deriv (fun u => D.ζ * ∫ v in (0 : ℝ)..u, G v) = fun u => D.ζ * G u := by
    funext u
    exact ((hGs.continuous.integral_hasStrictDerivAt 0 u).hasDerivAt.const_mul D.ζ).deriv
  have h2 : deriv (fun u => D.ζ * G u) = fun u => D.ζ * deriv G u := by
    funext u
    exact deriv_const_mul_field D.ζ
  have he : penSecond D χ = fun r => χ.f r * (D.ζ * deriv G r) := by
    funext r
    rw [penSecond, hf, h1, h2]
  rw [he]
  refine ⟨χ.smooth.continuous.mul (continuous_const.mul
    (hGs.continuous_deriv (by exact_mod_cast le_top))), fun r hr => ?_, fun r hr => ?_⟩
  · have hev : G =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (show r < D.kpen*D.δ by linarith)] with v hv
        using hG0 v (le_of_lt hv)
    simp only [hev.deriv_eq, deriv_const, mul_zero]
  · simp only [χ.zero r hr, zero_mul]

private theorem penalty_data {D : Tests} (hD : D.Valid)
    (χ : PassProfile (2*D.σ^2) (4*D.σ^2)) :
    ∃ (q : ℝ → ℝ) (P : ℝ), Continuous q ∧ 0 ≤ P ∧ (∀ s, |q s| ≤ P) ∧
      (∀ s, HasDerivAt (penExtension D χ) (q s) s) ∧ ∀ s, 0 ≤ penExtension D χ s := by
  obtain ⟨hc, hlow, hhigh⟩ := penalty_facts hD χ
  have hint : Integrable (penSecond D χ) := by
    refine hc.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := 0) (b := 4*D.σ^2)) fun r hr => ?_)
    rcases le_or_gt r 0 with h | h
    · exact hlow r h
    · exact hhigh r (le_of_lt (not_le.1 fun h' => hr ⟨h.le, h'⟩))
  refine ⟨fun s => ∫ r in (0 : ℝ)..s, penSecond D χ r, ∫ r, ‖penSecond D χ r‖,
    intervalIntegral.continuous_primitive (fun _ _ => hc.intervalIntegrable _ _) 0,
    integral_nonneg fun _ => norm_nonneg _, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      (setIntegral_le_integral hint.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _))
  · rw [penExtension_eq_second]
    exact hasDerivAt_twice hc s
  · have hk : 0 < D.kpen*D.δ := by
      obtain ⟨-, h1, -, -, -, -, -, -, -, -, -, -, -, h2, -⟩ := hD
      exact mul_pos h1 h2
    have hζ : 0 ≤ D.ζ := by
      obtain ⟨-, -, h, -⟩ := hD
      exact h.le
    rcases le_total 0 s with h | h
    · exact DiskCovariance.penExtension_nonneg hk hζ χ h
    · rw [penExtension_eq_second]
      refine le_of_eq (Eq.symm ?_)
      change (∫ r in (0 : ℝ)..s, (s - r) * penSecond D χ r) = 0
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)),
        intervalIntegral.integral_zero]
      intro r hr
      rw [uIcc_of_ge h] at hr
      simp only [hlow r hr.2, mul_zero]

/-! ## The site factor -/

/-- The factor of one site at the wall index `m`, as a function of the radial chord. -/
@[expose] def siteFactor (D : Tests) (χ : PassProfile (2*D.σ^2) (4*D.σ^2))
    (ψ : PassProfile 1 2) (b : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  Real.exp (-(b * penExtension D χ s) - wallApprox D ψ m s)

/-- The factor of one site in the limit. -/
@[expose] def siteLimit (D : Tests) (χ : PassProfile (2*D.σ^2) (4*D.σ^2)) (b s : ℝ) : ℝ :=
  Real.exp (-(b * penExtension D χ s)) * wallLimit D s

section Site

variable {D : Tests} (hD : D.Valid) (χ : PassProfile (2*D.σ^2) (4*D.σ^2))
  (ψ : PassProfile 1 2) (b : ℝ)
include hD

theorem siteFactor_contDiff {m : ℕ} (hm : 1 ≤ m) : ContDiff ℝ 1 (siteFactor D χ ψ b m) := by
  obtain ⟨q, _, hq, _, _, hd, _⟩ := penalty_data hD χ
  have hpen : ContDiff ℝ 1 (penExtension D χ) := by
    refine contDiff_one_iff_deriv.2 ⟨fun s => (hd s).differentiableAt, ?_⟩
    rw [funext fun s => (hd s).deriv]
    exact hq
  have hwall : ContDiff ℝ 1 (wallApprox D ψ m) := by
    refine contDiff_one_iff_deriv.2
      ⟨fun s => (wall_hasDerivAt_approx hD ψ hm s).differentiableAt, ?_⟩
    rw [funext fun s => (wall_hasDerivAt_approx hD ψ hm s).deriv]
    exact continuous_iff_continuousAt.2 fun s => (wallSlope_hasDerivAt hD ψ hm s).continuousAt
  exact ((contDiff_const.mul hpen).neg.sub hwall).exp

theorem siteLimit_contDiff : ContDiff ℝ 1 (siteLimit D χ b) := by
  obtain ⟨q, _, hq, _, _, hd, _⟩ := penalty_data hD χ
  have hpen : ContDiff ℝ 1 (penExtension D χ) := by
    refine contDiff_one_iff_deriv.2 ⟨fun s => (hd s).differentiableAt, ?_⟩
    rw [funext fun s => (hd s).deriv]
    exact hq
  exact (contDiff_const.mul hpen).neg.exp.mul (wallLimit_contDiff hD)

omit hD in
theorem siteLimit_zero {s : ℝ} (hs : 2*D.σ^2 ≤ s) : siteLimit D χ b s = 0 := by
  rw [siteLimit, wallLimit, ite_eq_right (not_lt.2 hs), mul_zero]

theorem siteLimit_below {s : ℝ} (h0 : 0 ≤ s) (hs : s < 2*D.σ^2) :
    siteLimit D χ b s =
      Real.exp (-(b * (D.ζ * D.B (D.kpen*D.δ) (Real.sqrt (2*s))))) *
        Real.exp (-D.wall s) := by
  have hk : 0 < D.kpen*D.δ := by
    obtain ⟨-, h1, -, -, -, -, -, -, -, -, -, -, -, h2, -⟩ := hD
    exact mul_pos h1 h2
  rw [siteLimit, wallLimit, ite_eq_left hs, DiskCovariance.penExtension_eq hk χ h0 hs.le]

/-- The factors and their derivatives decay at any rate, uniformly from some wall index on. -/
theorem siteFactor_bound (hb : 0 ≤ b) (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ (C : ℝ) (m₀ : ℕ), 0 ≤ C ∧ 1 ≤ m₀ ∧ ∀ m ≥ m₀, ∀ s,
      |siteFactor D χ ψ b m s| ≤ C * Real.exp (-(lam * s)) ∧
      |deriv (siteFactor D χ ψ b m) s| ≤ C * Real.exp (-(lam * s)) := by
  obtain ⟨q, P, _, hP, hqP, hd, hpos⟩ := penalty_data hD χ
  obtain ⟨M, hM, hMb⟩ := slope_exp_bound hD ψ
  have hA := cap_pos hD
  have hσ : 0 < D.σ := sigma_pos hD
  have htend := (DiskCovariance.wallApprox_tendsto hD hσ ψ (le_refl (2*D.σ^2)))
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1
    (htend.eventually_ge_atTop (2*lam*(2*D.σ^2)))
  refine ⟨(b*P + M + 1) * Real.exp (lam * (2*D.σ^2)), max m₁ 1, by positivity,
    le_max_right _ _, fun m hm s => ?_⟩
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
  have hslope : 2*lam ≤ wallSlope D ψ m (2*D.σ^2) := by
    have h1 := hm₁ m ((le_max_left _ _).trans hm)
    have h2 := wall_tangent hD ψ hm1 (2*D.σ^2) 0
    rw [wallApprox_zero_point] at h2
    exact le_of_mul_le_mul_right (by linarith) hA
  have hW0 := wall_nonneg_approx hD ψ hm1 s
  have hhalf : Real.exp (-(wallApprox D ψ m s / 2)) ≤
      Real.exp (lam * (2*D.σ^2)) * Real.exp (-(lam * s)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    rcases le_total (2*D.σ^2) s with h | h
    · have h1 := wall_tangent hD ψ hm1 (2*D.σ^2) s
      have h2 := wall_nonneg_approx hD ψ hm1 (2*D.σ^2)
      have h3 := mul_le_mul_of_nonneg_right hslope (sub_nonneg.2 h)
      linarith
    · have := mul_nonneg hlam (sub_nonneg.2 h)
      linarith
  have hfull : Real.exp (-wallApprox D ψ m s) ≤ Real.exp (-(wallApprox D ψ m s / 2)) :=
    Real.exp_le_exp.2 (by linarith)
  have hfac : siteFactor D χ ψ b m s ≤ Real.exp (-wallApprox D ψ m s) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_nonneg hb (hpos s)
    linarith
  have hfac0 : 0 ≤ siteFactor D χ ψ b m s := (Real.exp_pos _).le
  have hder : HasDerivAt (siteFactor D χ ψ b m)
      (siteFactor D χ ψ b m s * (-(b * q s) - wallSlope D ψ m s)) s :=
    (((hd s).const_mul b).neg.sub (wall_hasDerivAt_approx hD ψ hm1 s)).exp
  have hh0 := wallSlope_nonneg hD ψ hm1 s
  constructor
  · rw [abs_of_nonneg hfac0]
    refine (hfac.trans (hfull.trans hhalf)).trans ?_
    rw [mul_assoc]
    refine le_mul_of_one_le_left (by positivity) ?_
    have := mul_nonneg hb hP
    linarith
  · rw [hder.deriv, abs_mul, abs_of_nonneg hfac0]
    have h1 : |-(b * q s) - wallSlope D ψ m s| ≤ b * P + wallSlope D ψ m s := by
      refine (abs_sub _ _).trans (add_le_add ?_ (abs_of_nonneg hh0).le)
      rw [abs_neg, abs_mul, abs_of_nonneg hb]
      exact mul_le_mul_of_nonneg_left (hqP s) hb
    have h2 : siteFactor D χ ψ b m s * |-(b * q s) - wallSlope D ψ m s| ≤
        Real.exp (-wallApprox D ψ m s) * (b * P + wallSlope D ψ m s) :=
      mul_le_mul hfac h1 (abs_nonneg _) (Real.exp_pos _).le
    have h3 : Real.exp (-wallApprox D ψ m s) =
        Real.exp (-(wallApprox D ψ m s / 2)) * Real.exp (-(wallApprox D ψ m s / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h4 : Real.exp (-wallApprox D ψ m s) * (b * P + wallSlope D ψ m s) ≤
        (b * P + M) * Real.exp (-(wallApprox D ψ m s / 2)) := by
      rw [mul_add, add_mul]
      refine add_le_add ?_ ?_
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hfull (mul_nonneg hb hP)
      · rw [h3, mul_comm _ (wallSlope D ψ m s), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hMb m hm1 s) (Real.exp_pos _).le
    refine h2.trans (h4.trans ?_)
    rw [mul_assoc]
    exact mul_le_mul (by linarith) hhalf (Real.exp_pos _).le (by
      have := mul_nonneg hb hP
      positivity)

/-- The factors and their derivatives converge to those of the limit factor. -/
theorem siteFactor_tendsto (s : ℝ) :
    Tendsto (fun m => siteFactor D χ ψ b m s) atTop (𝓝 (siteLimit D χ b s)) ∧
      Tendsto (fun m => deriv (siteFactor D χ ψ b m) s) atTop
        (𝓝 (deriv (siteLimit D χ b) s)) := by
  obtain ⟨q, _, _, _, _, hd, _⟩ := penalty_data hD χ
  obtain ⟨M, hM, hMb⟩ := slope_exp_bound hD ψ
  have hA := cap_pos hD
  have hσ : 0 < D.σ := sigma_pos hD
  have hder : ∀ m, 1 ≤ m → deriv (siteFactor D χ ψ b m) s =
      siteFactor D χ ψ b m s * (-(b * q s) - wallSlope D ψ m s) := fun m hm =>
    (((hd s).const_mul b).neg.sub (wall_hasDerivAt_approx hD ψ hm s)).exp.deriv
  have hsplit : ∀ m, siteFactor D χ ψ b m s =
      Real.exp (-(b * penExtension D χ s)) * Real.exp (-wallApprox D ψ m s) := fun m => by
    rw [siteFactor, sub_eq_add_neg, Real.exp_add]
  have hlim : HasDerivAt (siteLimit D χ b)
      (Real.exp (-(b * penExtension D χ s)) * -(b * q s) * wallLimit D s +
        Real.exp (-(b * penExtension D χ s)) * deriv (wallLimit D) s) s :=
    ((hd s).const_mul b).neg.exp.mul
      ((wallLimit_contDiff hD).differentiable one_ne_zero s).hasDerivAt
  rw [hlim.deriv]
  simp only [hsplit, siteLimit]
  rcases lt_or_ge s (2*D.σ^2) with hs | hs
  · have hev : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ wallSlope D ψ m s = deriv D.wall s ∧
        wallApprox D ψ m s = D.wall s := by
      have h2 : Tendsto (fun m : ℕ => 2/(m : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      filter_upwards [eventually_ge_atTop 1,
        h2.eventually_le_const (sub_pos.2 hs), h2.eventually_le_const hA] with m hm h3 h4
      exact ⟨hm, wall_eq_below hD ψ hm h4 (by linarith)⟩
    have hw : wallLimit D s = Real.exp (-D.wall s) := ite_eq_left hs
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with m h
      rw [h.2.2, hw]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with m h
      rw [hder m h.1, hsplit, h.2.1, h.2.2, hw, wallLimit_deriv_below hD hs]
      ring
  · have hw : wallLimit D s = 0 := ite_eq_right (not_lt.2 hs)
    rw [hw, wallLimit_deriv_above hs]
    simp only [mul_zero, add_zero]
    have htend := DiskCovariance.wallApprox_tendsto hD hσ ψ hs
    have h0 : Tendsto (fun m => Real.exp (-wallApprox D ψ m s)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp htend
    have h0' : Tendsto (fun m => Real.exp (-(wallApprox D ψ m s / 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (htend.atTop_div_const two_pos)
    have h1 : Tendsto (fun m => wallSlope D ψ m s * Real.exp (-wallApprox D ψ m s))
        atTop (𝓝 0) := by
      have hM0 := h0'.const_mul M
      rw [mul_zero] at hM0
      refine squeeze_zero' ?_ ?_ hM0
      · filter_upwards [eventually_ge_atTop 1] with m hm
        exact mul_nonneg (wallSlope_nonneg hD ψ hm s) (Real.exp_pos _).le
      · filter_upwards [eventually_ge_atTop 1] with m hm
        have h3 : Real.exp (-wallApprox D ψ m s) =
            Real.exp (-(wallApprox D ψ m s / 2)) * Real.exp (-(wallApprox D ψ m s / 2)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [h3, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hMb m hm s) (Real.exp_pos _).le
    constructor
    · have := h0.const_mul (Real.exp (-(b * penExtension D χ s)))
      rwa [mul_zero] at this
    · have := (h0.const_mul (Real.exp (-(b * penExtension D χ s)) * -(b * q s))).sub
        (h1.const_mul (Real.exp (-(b * penExtension D χ s))))
      rw [mul_zero, mul_zero, sub_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      rw [hder m hm, hsplit]
      ring

end Site

end

end SigmaModel.GradNormalizedWallLimit
