module

public import SigmaModel.Defs.Stiff.Potential
public import SigmaModel.Proofs.Stiff.DiskCovariance.Profiles
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# GradNormalizedWallLimit: the radial chord about a centre near the base point (P2:L2465–2497)

The radial chord is half the squared distance to the centre for small coordinates, grows at
least quadratically, and lies beyond the wall for coordinates of norm at least `t`.
-/

public section

open MeasureTheory Set SigmaModel.Compact SigmaModel.Stiff

namespace SigmaModel.GradNormalizedWallLimit

noncomputable section

/-! ## The radial extension -/

private def radialDensity (χ : PassProfile (1/4) (1/2)) (t : ℝ) : ℝ :=
  χ.f t * (1 - t^2) ^ (-(3/2 : ℝ)) + (1 - χ.f t)

private theorem radialDensity_continuousOn (χ : PassProfile (1/4) (1/2)) :
    ContinuousOn (radialDensity χ) (Ici 0) := by
  intro t (ht : 0 ≤ t)
  refine ContinuousAt.continuousWithinAt ?_
  by_cases h : t < 3/4
  · have hp : 1 - t^2 ≠ 0 := by nlinarith
    exact (χ.smooth.continuous.continuousAt.mul
      ((continuousAt_const.sub (continuousAt_id.pow 2)).rpow_const (Or.inl hp))).add
      (continuousAt_const.sub χ.smooth.continuous.continuousAt)
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [Ioi_mem_nhds (show (1/2 : ℝ) < t by linarith)] with u hu
    simp [radialDensity, χ.zero u (le_of_lt hu)]

private theorem radialDensity_bounds (χ : PassProfile (1/4) (1/2)) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ radialDensity χ t ∧ radialDensity χ t ≤ 2 := by
  have h1 := (χ.bounds t).1
  have h2 := (χ.bounds t).2
  unfold radialDensity
  by_cases h : t < 1/2
  · have hp : 0 < 1 - t^2 := by nlinarith
    have hlo : 1 ≤ (1 - t^2) ^ (-(3/2 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp (by nlinarith) (by norm_num)
    have hhi : (1 - t^2) ^ (-(3/2 : ℝ)) ≤ 2 := by
      have h34 : (3/4 : ℝ) ≤ 1 - t^2 := by nlinarith
      refine (Real.rpow_le_rpow_of_nonpos (by norm_num) h34 (by norm_num)).trans ?_
      rw [Real.rpow_neg (by norm_num), inv_le_comm₀ (by positivity) two_pos]
      have h3 : (3/4 : ℝ) ^ (2 : ℝ) ≤ (3/4 : ℝ) ^ (3/2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      rw [Real.rpow_two] at h3
      exact le_trans (by norm_num) h3
    constructor
    · nlinarith
    · nlinarith
  · rw [χ.zero t (not_lt.1 h)]
    norm_num

private theorem radialG_eq_density (χ : PassProfile (1/4) (1/2)) (r : ℝ) :
    radialG χ r = ∫ t in (0 : ℝ)..r, (r - t) * radialDensity χ t := rfl

theorem radialG_square_bounds (χ : PassProfile (1/4) (1/2)) {r : ℝ} (hr : 0 ≤ r) :
    r^2/2 ≤ radialG χ r ∧ radialG χ r ≤ r^2 := by
  have hc : ∀ c : ℝ, ∫ t in (0 : ℝ)..r, (r - t) * c = c * r^2/2 := fun c => by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
      intervalIntegrable_const intervalIntegral.intervalIntegrable_id, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hw := radialDensity_continuousOn χ
  constructor
  · have h := DiskCovariance.remainder_le (w := fun _ => (1 : ℝ)) (w' := radialDensity χ)
      continuousOn_const hw hr fun t ht => (radialDensity_bounds χ ht.1).1
    rw [hc 1, ← radialG_eq_density] at h
    linarith
  · have h := DiskCovariance.remainder_le (w := radialDensity χ) (w' := fun _ => (2 : ℝ))
      hw continuousOn_const hr fun t ht => (radialDensity_bounds χ ht.1).2
    rw [hc 2, ← radialG_eq_density] at h
    linarith

theorem continuous_radialG_norm (χ : PassProfile (1/4) (1/2)) {m : ℕ} :
    Continuous fun z : Amb m => radialG χ ‖z‖ := by
  have hw : Continuous fun t : ℝ => radialDensity χ (max t 0) :=
    (radialDensity_continuousOn χ).comp_continuous (continuous_id.max continuous_const)
      fun t => le_max_right _ _
  have h : ∀ r : ℝ, 0 ≤ r →
      radialG χ r = ∫ t in (0 : ℝ)..r, (r - t) * radialDensity χ (max t 0) := by
    intro r hr
    rw [radialG_eq_density]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hr] at ht
    simp only [max_eq_left ht.1]
  have hc : Continuous fun r : ℝ => ∫ t in (0 : ℝ)..r, (r - t) * radialDensity χ (max t 0) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun r t => (r - t) * radialDensity χ (max t 0))
      ((continuous_fst.sub continuous_snd).mul (hw.comp continuous_snd)) continuous_id
  exact (hc.comp continuous_norm).congr fun z => (h _ (norm_nonneg z)).symm

private theorem radialDensity_integral (χ : PassProfile (1/4) (1/2)) {t : ℝ} (ht : 0 ≤ t)
    (h : t ≤ 1/4) : ∫ s in (0 : ℝ)..t, radialDensity χ s = t / Real.sqrt (1 - t^2) := by
  have hb : ∀ s ∈ uIcc 0 t, 0 ≤ s ∧ s ≤ 1/4 := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    exact ⟨hs.1, hs.2.trans h⟩
  have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun u : ℝ => u / Real.sqrt (1 - u^2))
      (radialDensity χ s) s := by
    intro s hs
    have hp : 0 < 1 - s^2 := by nlinarith [hb s hs]
    have hsq : HasDerivAt (fun u : ℝ => 1 - u^2) (-(2 * s)) s := by
      simpa using (hasDerivAt_pow 2 s).const_sub 1
    have h0 := Real.sqrt_pos.2 hp
    refine ((hasDerivAt_id s).div (hsq.sqrt hp.ne') h0.ne').congr_deriv ?_
    have h3 : (1 - s^2) ^ (-(3/2 : ℝ)) = (Real.sqrt (1 - s^2) ^ 3)⁻¹ := by
      rw [Real.rpow_neg hp.le, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hp.le]
      norm_num
    rw [radialDensity, χ.one s (hb s hs).2, sub_self, add_zero, one_mul, h3]
    simp only [id_eq]
    field_simp
    rw [Real.sq_sqrt hp.le]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((radialDensity_continuousOn χ).mono fun s hs => (hb s hs).1).intervalIntegrable]
  simp

/-- The tangent line bound of the radial extension at a small radius. -/
private theorem radialG_tangent_line (χ : PassProfile (1/4) (1/2)) {t r : ℝ} (ht : 0 ≤ t)
    (h : t ≤ 1/4) (hr : t ≤ r) :
    radialG χ t + t / Real.sqrt (1 - t^2) * (r - t) ≤ radialG χ r := by
  have hr0 : 0 ≤ r := ht.trans hr
  have hw := radialDensity_continuousOn χ
  have hint : ∀ c u v : ℝ, 0 ≤ u → 0 ≤ v →
      IntervalIntegrable (fun s => (c - s) * radialDensity χ s) volume u v := by
    intro c u v hu hv
    refine ((continuousOn_const.sub continuousOn_id).mul (hw.mono ?_)).intervalIntegrable
    exact fun s hs => (le_min hu hv).trans hs.1
  have hdi : IntervalIntegrable (radialDensity χ) volume 0 t := by
    refine (hw.mono ?_).intervalIntegrable
    exact fun s hs => (le_min le_rfl ht).trans hs.1
  have h1 : ∫ s in (0 : ℝ)..t, (r - s) * radialDensity χ s =
      radialG χ t + t / Real.sqrt (1 - t^2) * (r - t) := by
    rw [radialG_eq_density, ← radialDensity_integral χ ht h,
      ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add
      (hint t 0 t le_rfl ht) (hdi.mul_const _)]
    exact intervalIntegral.integral_congr fun s _ => by ring
  have h2 : 0 ≤ ∫ s in t..r, (r - s) * radialDensity χ s :=
    intervalIntegral.integral_nonneg hr fun s hs => mul_nonneg (sub_nonneg.2 hs.2)
      (zero_le_one.trans (radialDensity_bounds χ (ht.trans hs.1)).1)
  rw [radialG_eq_density χ r, ← intervalIntegral.integral_add_adjacent_intervals
    (hint r 0 t le_rfl ht) (hint r t r ht hr0), h1]
  linarith

/-! ## Spins in the cap -/

variable {d : ℕ} {T S : Amb (d+1)} {F : Amb d →L[ℝ] Amb (d+1)}

private theorem frame_norm (hiso : ∀ a b, inner ℝ (F a) (F b) = inner ℝ a b) (a : Amb d) :
    ‖F a‖ = ‖a‖ := by
  rw [norm_eq_sqrt_real_inner, hiso, ← norm_eq_sqrt_real_inner]

theorem norm_spinAt_unit (hT : ‖T‖ = 1) (hiso : ∀ a b, inner ℝ (F a) (F b) = inner ℝ a b)
    (htan : ∀ a, inner ℝ T (F a) = 0) {z : Amb d} (hz : ‖z‖ ≤ 1) : ‖spinAt T F z‖ = 1 := by
  have h1 : 0 ≤ 1 - ‖z‖^2 := by
    have := pow_le_one₀ (n := 2) (norm_nonneg z) hz
    linarith
  have h : ‖spinAt T F z‖^2 = 1 := by
    rw [spinAt, norm_add_sq_real, real_inner_smul_left, htan, mul_zero, mul_zero, add_zero,
      norm_smul, hT, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h1, frame_norm hiso]
    ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem norm_le_spinAt_sub_base (hiso : ∀ a b, inner ℝ (F a) (F b) = inner ℝ a b)
    (htan : ∀ a, inner ℝ T (F a) = 0) (z : Amb d) : ‖z‖ ≤ ‖spinAt T F z - T‖ := by
  have h : inner ℝ (spinAt T F z - T) (F z) = ‖z‖^2 := by
    rw [spinAt, inner_sub_left, inner_add_left, real_inner_smul_left, htan, mul_zero, zero_add,
      sub_zero, real_inner_self_eq_norm_sq, frame_norm hiso]
  have h2 := real_inner_le_norm (spinAt T F z - T) (F z)
  rw [h, frame_norm hiso, sq] at h2
  rcases (norm_nonneg z).eq_or_lt with h0 | h0
  · rw [← h0]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right h2 h0

/-- The centre splits into its parts along the base point and along the frame. -/
private theorem centre_square (hT : ‖T‖ = 1) (hS : ‖S‖ = 1)
    (hiso : ∀ a b, inner ℝ (F a) (F b) = inner ℝ a b) (htan : ∀ a, inner ℝ T (F a) = 0) :
    inner ℝ T S ^ 2 + ‖F.adjoint S‖^2 = 1 := by
  let f : Option (Fin d) → Amb (d+1) := fun o =>
    o.elim T fun k => F (EuclideanSpace.single k 1)
  have hf : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    rintro (_ | i) (_ | j)
    · simp [f, hT]
    · simp [f, htan]
    · simp [f, real_inner_comm T, htan]
    · simp only [f, Option.elim_some, hiso, Option.some.injEq]
      exact (orthonormal_iff_ite.1 (EuclideanSpace.orthonormal_single (𝕜 := ℝ))) i j
  have hcard : Fintype.card (Option (Fin d)) = Module.finrank ℝ (Amb (d+1)) := by
    rw [Fintype.card_option, Fintype.card_fin, finrank_euclideanSpace_fin]
  let b := OrthonormalBasis.mk hf
    (hf.linearIndependent.span_eq_top_of_card_eq_finrank hcard).ge
  have h := b.sum_sq_inner_right S
  rw [OrthonormalBasis.coe_mk, Fintype.sum_option, hS, one_pow] at h
  have hv : ‖F.adjoint S‖^2 = ∑ k, inner ℝ (f (some k)) S ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    change _ = inner ℝ (F (EuclideanSpace.single k 1)) S ^ 2
    rw [← ContinuousLinearMap.adjoint_inner_right F, EuclideanSpace.inner_single_left, map_one,
      one_mul]
  rw [hv]
  exact h

/-- The geometry of the radial chord about a centre `S` near the base point `T`. -/
theorem cap_facts (χ : PassProfile (1/4) (1/2)) (hT : ‖T‖ = 1) (hS : ‖S‖ = 1)
    (hiso : ∀ a b, inner ℝ (F a) (F b) = inner ℝ a b) (htan : ∀ a, inner ℝ T (F a) = 0)
    {t σ : ℝ} (hσ : 0 < σ) (ht : t ≤ 1/32) (hclose : ‖S - T‖ + 2*σ < t) :
    ‖F.adjoint S‖ ≤ ‖S - T‖ ∧
    (∀ z : Amb d, ‖z‖ ≤ 1/4 →
      radialChord χ z (F.adjoint S) = ‖spinAt T F z - S‖^2 / 2) ∧
    (∀ z : Amb d, ‖z‖^2/4 - 1 ≤ radialChord χ z (F.adjoint S)) ∧
    ∀ z : Amb d, t ≤ ‖z‖ → 2*σ^2 ≤ radialChord χ z (F.adjoint S) := by
  set v := F.adjoint S with hv
  have hST : ‖S - T‖ < t := by linarith
  have ht0 : 0 ≤ t := (norm_nonneg _).trans hST.le
  have hsq := centre_square hT hS hiso htan
  rw [← hv] at hsq
  have hdist : ‖S - T‖^2 = 2 - 2 * inner ℝ T S := by
    rw [norm_sub_sq_real, hS, hT, real_inner_comm]
    ring
  have hST1 : ‖S - T‖ ≤ 1/32 := hST.le.trans ht
  have hc0 : 0 ≤ inner ℝ T S := by
    have := pow_le_pow_left₀ (norm_nonneg _) hST1 2
    linarith
  have hvle : ‖v‖ ≤ ‖S - T‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    nlinarith [sq_nonneg (inner ℝ T S - 1)]
  have hv32 : ‖v‖ ≤ 1/32 := hvle.trans hST1
  have ha : Real.sqrt (1 - ‖v‖^2) = inner ℝ T S := by
    rw [show 1 - ‖v‖^2 = inner ℝ T S ^ 2 by linarith, Real.sqrt_sq hc0]
  have hvz : ∀ z : Amb d, inner ℝ v z ≤ ‖v‖ * ‖z‖ := fun z => real_inner_le_norm v z
  refine ⟨hvle, fun z hz => ?_, fun z => ?_, fun z hz => ?_⟩
  · have h1 : ‖z‖ ≤ 1 := hz.trans (by norm_num)
    have hinner : inner ℝ (spinAt T F z) S =
        Real.sqrt (1 - ‖z‖^2) * inner ℝ T S + inner ℝ v z := by
      rw [spinAt, inner_add_left, real_inner_smul_left, hv, real_inner_comm z,
        ContinuousLinearMap.adjoint_inner_right]
    have hn : ‖spinAt T F z - S‖^2 = 2 - 2 * inner ℝ (spinAt T F z) S := by
      rw [norm_sub_sq_real, norm_spinAt_unit hT hiso htan h1, hS]
      ring
    rw [hn, hinner, radialChord, DiskCovariance.radialG_eq χ (norm_nonneg z) hz]
    simp only [ha]
    ring
  all_goals
    have hr := norm_nonneg z
    have hG := radialG_square_bounds χ hr
    have ha0 : 3/4 ≤ inner ℝ T S := by
      have := pow_le_pow_left₀ (norm_nonneg _) hST1 2
      linarith
    have ha1 : inner ℝ T S ≤ 1 := by
      have := sq_nonneg ‖S - T‖
      linarith
  · unfold radialChord
    simp only [ha]
    have h1 : inner ℝ v z ≤ 1/32 * ‖z‖ :=
      (hvz z).trans (mul_le_mul_of_nonneg_right hv32 hr)
    have h2 : 3/4 * (‖z‖^2/2) ≤ inner ℝ T S * radialG χ ‖z‖ :=
      mul_le_mul ha0 hG.1 (by positivity) hc0
    nlinarith [sq_nonneg (‖z‖ - 1/8)]
  · unfold radialChord
    simp only [ha]
    have ht4 : t ≤ 1/4 := ht.trans (by norm_num)
    have htan' := radialG_tangent_line χ ht0 ht4 hz
    rw [DiskCovariance.radialG_eq χ ht0 ht4] at htan'
    have hp : 0 < 1 - t^2 := by nlinarith
    set w := Real.sqrt (1 - t^2) with hw
    have hw0 : 0 < w := Real.sqrt_pos.2 hp
    have hw2 : w^2 = 1 - t^2 := Real.sq_sqrt hp.le
    have hvt : ‖v‖ ≤ t := hvle.trans hST.le
    -- the slope of the radial extension dominates the centre coordinate
    have hslope : ‖v‖ ≤ inner ℝ T S * (t / w) := by
      rw [mul_div_assoc', le_div_iff₀ hw0]
      refine (sq_le_sq₀ (by positivity) (mul_nonneg hc0 ht0)).1 ?_
      have h10 := pow_le_pow_left₀ (norm_nonneg v) hvt 2
      rw [mul_pow, mul_pow, hw2]
      nlinarith
    have h1 := mul_le_mul_of_nonneg_left htan' hc0
    have h2 := mul_le_mul_of_nonneg_right hslope (sub_nonneg.2 hz)
    have h3 := hvz z
    -- the value at radius `t` is a half squared distance on the circle
    have h4 : (t - ‖v‖)^2 ≤ 2 - 2 * (inner ℝ T S * w + ‖v‖ * t) := by
      have h5 := sq_nonneg (w - inner ℝ T S)
      nlinarith
    have h6 : (2*σ)^2 ≤ (t - ‖v‖)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith

end

end SigmaModel.GradNormalizedWallLimit
