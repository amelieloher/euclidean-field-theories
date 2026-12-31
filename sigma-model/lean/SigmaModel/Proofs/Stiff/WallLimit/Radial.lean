module

public import SigmaModel.Proofs.Stiff.WallLimit.Profiles

/-!
# ConditionalWallLimit: the penalty and radial profiles (P2:L2465–2497)

The extended penalty is the literal penalty up to `2σ²`, is nonnegative, and has jets of
linear growth. The radial extension is the hemisphere height up to radius `1/4`, grows at most
quadratically and is convex.
-/

public section

open MeasureTheory Set Filter SigmaModel.Compact SigmaModel.Stiff SigmaModel.LiftFlatScore
open scoped Topology

namespace SigmaModel.ConditionalWallLimit

noncomputable section

/-! ## The penalty -/

/-- The penalty as a function of half the squared chord. -/
@[expose] def penFun (D : Tests) (r : ℝ) : ℝ :=
  D.ζ * D.B (D.kpen*D.δ) (Real.sqrt (2*r))

/-- The second derivative used by `penExtension`. -/
@[expose] def penWeight (D : Tests) (χ : PassProfile (2*D.σ^2) (4*D.σ^2)) (r : ℝ) : ℝ :=
  χ.f r * deriv (deriv (penFun D)) r

theorem penExtension_eq_prim (D : Tests) (χ : PassProfile (2*D.σ^2) (4*D.σ^2)) (s : ℝ) :
    penExtension D χ s = prim (penWeight D χ) s := by
  unfold penExtension prim penWeight penFun
  exact intervalIntegral.integral_congr fun r _ => mul_assoc _ _ _

private def penSlope (D : Tests) (v : ℝ) : ℝ :=
  growth (fun u => 1 - D.penProfile.f u) (v / (D.kpen*D.δ)) - 1

private theorem penSlope_smooth (D : Tests) : ContDiff ℝ (⊤ : ℕ∞) (penSlope D) :=
  ((CompactProfiles.growth_smooth D.penProfile).comp
    (contDiff_id.div_const _)).sub contDiff_const

private theorem penSlope_zero {D : Tests} (hk : 0 < D.kpen*D.δ) {v : ℝ}
    (hv : v ≤ D.kpen*D.δ) : penSlope D v = 0 := by
  rw [penSlope, CompactProfiles.growth_one D.penProfile ((div_le_one hk).2 hv), sub_self]

private theorem penFun_eq {D : Tests} (hk : 0 < D.kpen*D.δ) :
    penFun D = fun r => D.ζ * ∫ v in (0 : ℝ)..r, penSlope D v := by
  funext r
  unfold penFun Tests.B penalty
  congr 1
  rcases le_total 0 r with hr | hr
  · rw [Real.sq_sqrt (by linarith), mul_div_cancel_left₀ r two_ne_zero]
    rfl
  · rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]
    have h0 : ∫ v in (0 : ℝ)..r, penSlope D v = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)),
        intervalIntegral.integral_zero]
      intro v hv
      rw [uIcc_of_ge hr] at hv
      exact penSlope_zero hk (hv.2.trans hk.le)
    simp [h0]

private theorem penFun_hasDerivAt {D : Tests} (hk : 0 < D.kpen*D.δ) (r : ℝ) :
    HasDerivAt (penFun D) (D.ζ * penSlope D r) r := by
  have hc := (penSlope_smooth D).continuous
  rw [penFun_eq hk]
  exact (hc.integral_hasStrictDerivAt 0 r).hasDerivAt.const_mul D.ζ

private theorem deriv_penFun {D : Tests} (hk : 0 < D.kpen*D.δ) :
    deriv (penFun D) = fun r => D.ζ * penSlope D r :=
  funext fun r => (penFun_hasDerivAt hk r).deriv

private theorem deriv2_penFun {D : Tests} (hk : 0 < D.kpen*D.δ) :
    deriv (deriv (penFun D)) = fun r => D.ζ * deriv (penSlope D) r := by
  rw [deriv_penFun hk]
  exact funext fun r => deriv_const_mul_field D.ζ

private theorem penSlope_deriv_nonneg {D : Tests} (hk : 0 < D.kpen*D.δ) (r : ℝ) :
    0 ≤ deriv (penSlope D) r := by
  have hg := (CompactProfiles.growth_smooth D.penProfile).differentiable (by simp)
  have hd : HasDerivAt (penSlope D)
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

theorem penWeight_contDiff {D : Tests} (hk : 0 < D.kpen*D.δ)
    (χ : PassProfile (2*D.σ^2) (4*D.σ^2)) : ContDiff ℝ (⊤ : ℕ∞) (penWeight D χ) := by
  unfold penWeight
  rw [deriv2_penFun hk]
  exact χ.smooth.mul (contDiff_const.mul
    (contDiff_infty_iff_deriv.1 (penSlope_smooth D)).2)

theorem penWeight_nonneg {D : Tests} (hk : 0 < D.kpen*D.δ) (hζ : 0 ≤ D.ζ)
    (χ : PassProfile (2*D.σ^2) (4*D.σ^2)) (r : ℝ) : 0 ≤ penWeight D χ r := by
  unfold penWeight
  rw [deriv2_penFun hk]
  exact mul_nonneg (χ.bounds r).1 (mul_nonneg hζ (penSlope_deriv_nonneg hk r))

private theorem penWeight_bounded {D : Tests} (hk : 0 < D.kpen*D.δ)
    (χ : PassProfile (2*D.σ^2) (4*D.σ^2)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t, JetAt 8 (penWeight D χ) t B := by
  refine jets_bounded_of_const_outside 8 (penWeight_contDiff hk χ) (a := D.kpen*D.δ)
    (b := 4*D.σ^2) (c := 0) (c' := 0) (fun t ht => ?_) (fun t ht => ?_)
  · have h : penSlope D =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds ht] with u (hu : u < D.kpen*D.δ)
      exact penSlope_zero hk hu.le
    unfold penWeight
    rw [deriv2_penFun hk]
    simp only [h.deriv_eq, deriv_const, mul_zero]
  · unfold penWeight
    rw [χ.zero t ht.le, zero_mul]

theorem penExtension_contDiff {D : Tests} (hk : 0 < D.kpen*D.δ)
    (χ : PassProfile (2*D.σ^2) (4*D.σ^2)) : ContDiff ℝ (⊤ : ℕ∞) (penExtension D χ) := by
  have : penExtension D χ = prim (penWeight D χ) := funext (penExtension_eq_prim D χ)
  rw [this]
  exact prim_contDiff (penWeight_contDiff hk χ)

theorem penExtension_nonneg {D : Tests} (hk : 0 < D.kpen*D.δ) (hζ : 0 ≤ D.ζ)
    (χ : PassProfile (2*D.σ^2) (4*D.σ^2)) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ penExtension D χ s := by
  rw [penExtension_eq_prim]
  exact prim_nonneg (penWeight_nonneg hk hζ χ) hs

theorem penExtension_eq_penFun {D : Tests} (hk : 0 < D.kpen*D.δ)
    (χ : PassProfile (2*D.σ^2) (4*D.σ^2)) {s : ℝ} (hs : 0 ≤ s) (h : s ≤ 2*D.σ^2) :
    penExtension D χ s = D.ζ * D.B (D.kpen*D.δ) (Real.sqrt (2*s)) := by
  have hsm := penSlope_smooth D
  have h1 : prim (penWeight D χ) s = prim (deriv (deriv (penFun D))) s := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hs] at hr
    simp only [penWeight, χ.one r (hr.2.trans h), one_mul]
  rw [penExtension_eq_prim, h1, deriv2_penFun hk]
  refine prim_eq (F := penFun D) (G := fun r => D.ζ * penSlope D r)
    (fun t _ => penFun_hasDerivAt hk t)
    (fun t _ => ((hsm.differentiable (by simp) t).hasDerivAt).const_mul D.ζ)
    (continuous_const.mul (contDiff_infty_iff_deriv.1 hsm).2.continuous).continuousOn
    (by simp [penFun_eq hk]) ?_
  rw [penSlope_zero hk hk.le, mul_zero]

/-- The jets of the penalty grow at most linearly. -/
theorem penExtension_jets {D : Tests} (hk : 0 < D.kpen*D.δ) (hζ : 0 ≤ D.ζ)
    (χ : PassProfile (2*D.σ^2) (4*D.σ^2)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s, 0 ≤ s → JetAt 8 (penExtension D χ) s (C * (1 + s)) := by
  obtain ⟨B, hB, hj⟩ := penWeight_bounded hk χ
  have hsm := penWeight_contDiff hk χ
  have hc := hsm.continuous
  have hnn := penWeight_nonneg hk hζ χ
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 4*D.σ^2 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    positivity
  set C : ℝ := B * max 1 M with hC
  have hC1 : 1 ≤ C := one_le_mul_of_one_le_of_one_le hB (le_max_left _ _)
  have hBC : B ≤ C := le_mul_of_one_le_right (zero_le_one.trans hB) (le_max_left _ _)
  have hbd : ∀ r, |penWeight D χ r| ≤ B := fun r => by
    simpa using abs_iteratedDeriv_le (hj r) (j := 0) (by omega)
  refine ⟨C, hC1, fun s hs => ?_⟩
  have hint : |∫ r in (0 : ℝ)..s, penWeight D χ r| ≤ C := by
    have hsplit : ∫ r in (0 : ℝ)..s, penWeight D χ r =
        ∫ r in (0 : ℝ)..(min s M), penWeight D χ r := by
      rcases le_total s M with h | h
      · rw [min_eq_left h]
      rw [min_eq_right h, ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 M) (hc.intervalIntegrable M s)]
      have h0 : ∫ r in M..s, penWeight D χ r = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)),
          intervalIntegral.integral_zero]
        intro r hr
        rw [uIcc_of_le h] at hr
        simp only [penWeight, χ.zero r (hM ▸ hr.1), zero_mul]
      rw [h0, add_zero]
    have hmin0 : 0 ≤ min s M := le_min hs hM0
    rw [hsplit]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := min s M)
      (C := B) (f := penWeight D χ) fun r _ => hbd r
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hmin0] at this
    exact this.trans (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (le_max_right _ _)) (zero_le_one.trans hB))
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hCs : C ≤ C * (1 + s) := le_mul_of_one_le_right hC0 (by linarith)
  have he : penExtension D χ = prim (penWeight D χ) := funext (penExtension_eq_prim D χ)
  rw [he]
  refine jetAt_of_iteratedDeriv ((prim_contDiff hsm).contDiffAt.of_le (natCast_le_smooth 8))
    fun j hj' => ?_
  match j, hj' with
  | 0, _ =>
    rw [iteratedDeriv_zero, abs_of_nonneg (prim_nonneg hnn hs)]
    have h1 : prim (penWeight D χ) s ≤ s * ∫ r in (0 : ℝ)..s, penWeight D χ r := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hs
        (((continuous_const.sub continuous_id).mul hc).intervalIntegrable _ _)
        ((continuous_const.mul hc).intervalIntegrable _ _) fun r hr => ?_
      exact mul_le_mul_of_nonneg_right (sub_le_self _ hr.1) (hnn r)
    refine h1.trans ?_
    calc s * ∫ r in (0 : ℝ)..s, penWeight D χ r ≤ s * C :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans hint) hs
      _ ≤ C * (1 + s) := by linarith
  | 1, _ =>
    rw [iteratedDeriv_one, prim_deriv hc]
    exact hint.trans hCs
  | j + 2, hj' =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ', prim_deriv2 hc]
    exact ((abs_iteratedDeriv_le (hj s) (by omega)).trans hBC).trans hCs

/-! ## The radial extension -/

private def radialW (χ : PassProfile (1/4) (1/2)) (t : ℝ) : ℝ :=
  χ.f (max t 0) * (1 - (max t 0)^2) ^ (-(3/2 : ℝ)) + (1 - χ.f (max t 0))

private theorem radialW_continuous (χ : PassProfile (1/4) (1/2)) : Continuous (radialW χ) := by
  have hm : Continuous fun t : ℝ => max t 0 := continuous_id.max continuous_const
  refine continuous_iff_continuousAt.2 fun t => ?_
  by_cases h : max t 0 < 3/4
  · have h0 : 0 ≤ max t 0 := le_max_right _ _
    have hp : 1 - (max t 0)^2 ≠ 0 := by nlinarith
    exact ((χ.smooth.continuous.comp hm).continuousAt.mul
      (((continuous_const.sub (hm.pow 2)).continuousAt).rpow_const (Or.inl hp))).add
      (continuous_const.sub (χ.smooth.continuous.comp hm)).continuousAt
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    have h12 : (1/2 : ℝ) < max t 0 := by linarith [not_lt.1 h]
    filter_upwards [hm.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h12)] with u hu
    have hu' : (1/2 : ℝ) < max u 0 := hu
    simp [radialW, χ.zero _ hu'.le]

private theorem radialW_nonneg (χ : PassProfile (1/4) (1/2)) (t : ℝ) : 0 ≤ radialW χ t := by
  unfold radialW
  refine add_nonneg ?_ (sub_nonneg.2 (χ.bounds _).2)
  have h0 : 0 ≤ max t 0 := le_max_right _ _
  by_cases h : max t 0 < 1/2
  · exact mul_nonneg (χ.bounds _).1 (Real.rpow_nonneg (by nlinarith) _)
  · rw [χ.zero _ (not_lt.1 h), zero_mul]

private theorem radialG_eq_prim (χ : PassProfile (1/4) (1/2)) {s : ℝ} (hs : 0 ≤ s) :
    radialG χ s = prim (radialW χ) s := by
  unfold radialG prim
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hs] at ht
  simp only [radialW, max_eq_left ht.1]

theorem radialG_continuousOn (χ : PassProfile (1/4) (1/2)) :
    ContinuousOn (radialG χ) (Ici 0) := by
  have hc : Continuous (prim (radialW χ)) := continuous_iff_continuousAt.2 fun s =>
    (prim_hasDerivAt (radialW_continuous χ) s).continuousAt
  exact hc.continuousOn.congr fun s hs => radialG_eq_prim χ hs

theorem radialG_nonneg' (χ : PassProfile (1/4) (1/2)) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ radialG χ s := by
  rw [radialG_eq_prim χ hs]
  exact prim_nonneg (radialW_nonneg χ) hs

theorem radialG_le_sq (χ : PassProfile (1/4) (1/2)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s, 0 ≤ s → radialG χ s ≤ C * s^2 := by
  have hc := radialW_continuous χ
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max 1 M, le_max_left _ _, fun s hs => ?_⟩
  have hbd : ∀ t, 0 ≤ t → radialW χ t ≤ max 1 M := by
    intro t ht
    by_cases h : t ≤ 1
    · exact ((le_abs_self _).trans (hM t ⟨ht, h⟩)).trans (le_max_right _ _)
    · have h' : (1/2 : ℝ) ≤ max t 0 := by
        rw [max_eq_left ht]
        linarith [not_le.1 h]
      have h1 : radialW χ t = 1 := by simp [radialW, χ.zero _ h']
      rw [h1]
      exact le_max_left _ _
  have hK : 0 ≤ max 1 M := le_trans zero_le_one (le_max_left _ _)
  rw [radialG_eq_prim χ hs]
  have h1 : prim (radialW χ) s ≤ ∫ _ in (0 : ℝ)..s, s * max 1 M := by
    refine intervalIntegral.integral_mono_on hs
      (((continuous_const.sub continuous_id).mul hc).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun t ht => ?_
    exact mul_le_mul (sub_le_self _ ht.1) (hbd t ht.1) (radialW_nonneg χ t) hs
  refine h1.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem one_le_radialW (χ : PassProfile (1/4) (1/2)) (t : ℝ) : 1 ≤ radialW χ t := by
  unfold radialW
  have h0 : 0 ≤ max t 0 := le_max_right _ _
  by_cases h : max t 0 < 1/2
  · have hp : 0 < 1 - (max t 0)^2 := by nlinarith
    have h1 : 1 ≤ (1 - (max t 0)^2) ^ (-(3/2 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp (by nlinarith) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left h1 (χ.bounds (max t 0)).1]
  · rw [χ.zero _ (not_lt.1 h), zero_mul, sub_zero, zero_add]

/-- The radial extension grows at least quadratically. -/
theorem sq_le_radialG (χ : PassProfile (1/4) (1/2)) {s : ℝ} (hs : 0 ≤ s) :
    s^2/2 ≤ radialG χ s := by
  have hc := radialW_continuous χ
  rw [radialG_eq_prim χ hs]
  have h1 : ∫ r in (0 : ℝ)..s, (s - r) ≤ prim (radialW χ) s := by
    refine intervalIntegral.integral_mono_on hs
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)
      (((continuous_const.sub continuous_id).mul hc).intervalIntegrable _ _) fun t ht => ?_
    exact le_mul_of_one_le_right (sub_nonneg.2 ht.2) (one_le_radialW χ t)
  refine le_trans (le_of_eq ?_) h1
  rw [intervalIntegral.integral_comp_sub_left (fun r : ℝ => r) s, sub_self, sub_zero,
    integral_id]
  ring

private theorem radialW_small (χ : PassProfile (1/4) (1/2)) {t : ℝ} (ht : 0 ≤ t)
    (h : t ≤ 1/4) : radialW χ t = (Real.sqrt (1 - t^2) ^ 3)⁻¹ := by
  have hp : 0 < 1 - t^2 := by nlinarith
  rw [radialW, max_eq_left ht, χ.one t h, sub_self, add_zero, one_mul, Real.rpow_neg hp.le,
    Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hp.le]
  norm_num

private theorem radial_derivs {t : ℝ} (hp : 0 < 1 - t^2) :
    HasDerivAt (fun t : ℝ => 1 - Real.sqrt (1 - t^2)) (t / Real.sqrt (1 - t^2)) t ∧
      HasDerivAt (fun t : ℝ => t / Real.sqrt (1 - t^2)) ((Real.sqrt (1 - t^2) ^ 3)⁻¹) t := by
  have hsq : HasDerivAt (fun u : ℝ => 1 - u^2) (-(2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_sub 1
  have h0 := Real.sqrt_pos.2 hp
  constructor
  · refine ((hsq.sqrt hp.ne').const_sub 1).congr_deriv ?_
    field_simp
  · refine ((hasDerivAt_id t).div (hsq.sqrt hp.ne') h0.ne').congr_deriv ?_
    simp only [id_eq]
    field_simp
    rw [Real.sq_sqrt hp.le]
    ring

private theorem radial_small_interval {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ 1/4)
    (ht : t ∈ uIcc 0 s) : 0 ≤ t ∧ t ≤ 1/4 ∧ 0 < 1 - t^2 := by
  rw [uIcc_of_le hs] at ht
  have h1 : t ≤ 1/4 := ht.2.trans h
  exact ⟨ht.1, h1, by nlinarith [ht.1]⟩

theorem radialG_small (χ : PassProfile (1/4) (1/2)) {s : ℝ} (hs : 0 ≤ s) (h : s ≤ 1/4) :
    radialG χ s = 1 - Real.sqrt (1 - s^2) := by
  rw [radialG_eq_prim χ hs]
  refine prim_eq (F := fun t => 1 - Real.sqrt (1 - t^2))
    (G := fun t => t / Real.sqrt (1 - t^2)) (H := radialW χ)
    (fun t ht => (radial_derivs (radial_small_interval hs h ht).2.2).1) ?_
    (radialW_continuous χ).continuousOn (by simp) (by simp)
  intro t ht
  obtain ⟨h0, h1, hp⟩ := radial_small_interval hs h ht
  rw [radialW_small χ h0 h1]
  exact (radial_derivs hp).2

/-- The tangent line bound of the radial extension at a small radius. -/
theorem radialG_tangent (χ : PassProfile (1/4) (1/2)) {t r : ℝ} (ht : 0 ≤ t) (h : t ≤ 1/4)
    (hr : t ≤ r) :
    radialG χ t + t / Real.sqrt (1 - t^2) * (r - t) ≤ radialG χ r := by
  have hc := radialW_continuous χ
  set k := t / Real.sqrt (1 - t^2) with hk
  have hslope : ∫ u in (0 : ℝ)..t, radialW χ u = k := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (f := fun u => u / Real.sqrt (1 - u^2)) (f' := radialW χ) (fun u hu => ?_)
      (hc.intervalIntegrable _ _)
    · simpa using h1
    obtain ⟨h0, h1, hp⟩ := radial_small_interval ht h hu
    rw [radialW_small χ h0 h1]
    exact (radial_derivs hp).2
  have hd : ∀ x, HasDerivAt (fun x => prim (radialW χ) x - k * x)
      ((∫ u in (0 : ℝ)..x, radialW χ u) - k) x := fun x =>
    (prim_hasDerivAt hc x).sub (by simpa using (hasDerivAt_id x).const_mul k)
  have hm : MonotoneOn (fun x => prim (radialW χ) x - k * x) (Ici t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    have hx' : t < x := hx
    rw [sub_nonneg, ← hslope, ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t x)]
    exact le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg hx'.le fun u _ => radialW_nonneg χ u)
  have h2 := hm (show t ∈ Ici t from le_rfl) (show r ∈ Ici t from hr) hr
  rw [radialG_eq_prim χ ht, radialG_eq_prim χ (ht.trans hr)]
  simp only at h2
  linarith

end

end SigmaModel.ConditionalWallLimit
