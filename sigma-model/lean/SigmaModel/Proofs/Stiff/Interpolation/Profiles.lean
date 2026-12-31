module

public import SigmaModel.Proofs.Stiff.Interpolation.Ramp
public import SigmaModel.Proofs.Compact.Profiles.Growth
public import SigmaModel.Defs.Stiff.Potential

/-!
# ConditionalInterpolation: penalty and wall profiles
P2:L2483–2486. Both site profiles are second primitives of compactly supported
nonnegative functions. The slope of the smoothed wall is bounded on each level set,
uniformly in the wall index (P2:L2552).
-/

public section

namespace SigmaModel.ConditionalInterpolation

open MeasureTheory intervalIntegral Set Filter
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.CompactProfiles
open scoped Topology

/-- The second derivative of the extended penalty. -/
theorem penalty_hump {D : Tests} (hD : D.Valid) (χ : PassProfile (2*D.σ^2) (4*D.σ^2)) :
    ∃ η : ℝ → ℝ, ∃ c S : ℝ, Hump η c S ∧ ∀ s, penExtension D χ s = ramp η s := by
  obtain ⟨_, hk, hζ, _, _, _, _, _, _, _, _, _, _, hδ, _⟩ := hD
  have hs0 : 0 < D.kpen * D.δ := mul_pos hk hδ
  let ψ : ℝ → ℝ := fun v => 1 - D.penProfile.f v
  let e : ℝ → ℝ := fun r => growth ψ (r / (D.kpen * D.δ)) - 1
  have he : ContDiff ℝ (⊤ : ℕ∞) e :=
    ((growth_smooth D.penProfile).comp (contDiff_id.div_const _)).sub contDiff_const
  have he0 : ∀ r ≤ D.kpen * D.δ, e r = 0 := by
    intro r hr
    have h1 : r / (D.kpen * D.δ) ≤ 1 := (div_le_one hs0).mpr hr
    change growth ψ (r / (D.kpen * D.δ)) - 1 = 0
    rw [growth_one D.penProfile h1, sub_self]
  have hmono : Monotone e := by
    intro r r' h
    rcases le_total r (D.kpen * D.δ) with hr | hr
    · rw [he0 r hr]
      rcases le_total r' (D.kpen * D.δ) with hr' | hr'
      · rw [he0 r' hr']
      · exact sub_nonneg.mpr (growth_ge_one D.penProfile (div_nonneg (hs0.le.trans hr') hs0.le))
    · have h0 : 0 ≤ r / (D.kpen * D.δ) := div_nonneg (hs0.le.trans hr) hs0.le
      have h' : r / (D.kpen * D.δ) ≤ r' / (D.kpen * D.δ) := div_le_div_of_nonneg_right h hs0.le
      exact sub_le_sub_right (growth_monotone D.penProfile h0 (h0.trans h') h') 1
  have hde : ContDiff ℝ (⊤ : ℕ∞) (deriv e) := (contDiff_infty_iff_deriv.mp he).2
  let f : ℝ → ℝ := fun r => D.ζ * D.B (D.kpen * D.δ) (Real.sqrt (2 * r))
  have hf : f = fun r => D.ζ * ∫ v in (0 : ℝ)..r, e v := by
    funext r
    have hB : D.B (D.kpen * D.δ) (Real.sqrt (2 * r)) =
        ∫ v in (0 : ℝ)..(Real.sqrt (2 * r) ^ 2 / 2), e v := rfl
    change D.ζ * D.B (D.kpen * D.δ) (Real.sqrt (2 * r)) = _
    rw [hB]
    congr 1
    rcases le_total 0 r with hr | hr
    · rw [Real.sq_sqrt (by linarith), mul_div_cancel_left₀ _ two_ne_zero]
    · rw [Real.sqrt_eq_zero'.mpr (by linarith)]
      have h0 : ∫ v in (0 : ℝ)..r, e v = 0 := by
        refine integral_zero_ae (Eventually.of_forall fun v hv => he0 v ?_)
        rw [uIoc_of_ge hr] at hv
        exact hv.2.trans hs0.le
      simp [h0]
  have hf1 : deriv f = fun r => D.ζ * e r := by
    rw [hf]
    funext r
    exact ((he.continuous.integral_hasStrictDerivAt 0 r).hasDerivAt.const_mul D.ζ).deriv
  have hf2 : deriv (deriv f) = fun r => D.ζ * deriv e r := by
    rw [hf1]
    funext r
    exact (((contDiff_infty_iff_deriv.mp he).1 r).hasDerivAt.const_mul D.ζ).deriv
  refine ⟨fun r => χ.f r * (D.ζ * deriv e r), D.kpen * D.δ, 4 * D.σ^2,
    ⟨χ.smooth.mul (contDiff_const.mul hde), ?_, hs0, ?_, ?_⟩, fun s => ?_⟩
  · exact fun r => mul_nonneg (χ.bounds r).1 (mul_nonneg hζ.le (hmono.deriv_nonneg))
  · intro r hr
    have h : e =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hr] with v hv
      exact he0 v (le_of_lt hv)
    simp [h.deriv_eq]
  · intro r hr
    simp [χ.zero r hr.le]
  · unfold penExtension ramp
    refine intervalIntegral.integral_congr fun r _ => ?_
    change (s - r) * χ.f r * deriv (deriv f) r = (s - r) * (χ.f r * (D.ζ * deriv e r))
    rw [hf2, mul_assoc]

/-- The second derivative of the smoothed wall. -/
@[expose] noncomputable def wallSecond (D : Tests) (ψ : PassProfile 1 2) (M : ℕ) (r : ℝ) : ℝ :=
  if r < 2*D.σ^2 then deriv (deriv D.wall) r * (1-ψ.f (M*(2*D.σ^2-r))) else 0

theorem wallApprox_eq_ramp (D : Tests) (ψ : PassProfile 1 2) (M : ℕ) (s : ℝ) :
    wallApprox D ψ M s = ramp (wallSecond D ψ M) s := rfl

/-- The facts about the singular wall which are used. -/
private theorem wall_data {D : Tests} (hD : D.Valid) :
    ContDiffOn ℝ (⊤ : ℕ∞) D.wall (Iio (2 * D.σ ^ 2)) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (deriv D.wall) (Iio (2 * D.σ ^ 2)) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (deriv (deriv D.wall)) (Iio (2 * D.σ ^ 2)) ∧
    (∀ r < 2 * D.σ ^ 2, 0 ≤ deriv (deriv D.wall) r) ∧
    (∀ r < D.σ ^ 2 / 2, deriv D.wall r = 0) ∧
    ∀ r < D.σ ^ 2 / 2, deriv (deriv D.wall) r = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hw, _, hconv, h0, _⟩ := hD
  have hd1 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv D.wall) (Iio (2 * D.σ ^ 2)) :=
    hw.deriv_of_isOpen isOpen_Iio (by exact_mod_cast le_rfl)
  have hd2 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (deriv D.wall)) (Iio (2 * D.σ ^ 2)) :=
    hd1.deriv_of_isOpen isOpen_Iio (by exact_mod_cast le_rfl)
  have hz1 : ∀ r < D.σ ^ 2 / 2, deriv D.wall r = 0 := by
    intro r hr
    have h : D.wall =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hr] with v hv
      exact h0 v (le_of_lt hv)
    simp [h.deriv_eq]
  have hz2 : ∀ r < D.σ ^ 2 / 2, deriv (deriv D.wall) r = 0 := by
    intro r hr
    have h : deriv D.wall =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hr] with v hv
      exact hz1 v hv
    simp [h.deriv_eq]
  refine ⟨hw, hd1, hd2, fun r hr => ?_, hz1, hz2⟩
  have hdiff : ∀ v ∈ Iio (2 * D.σ ^ 2), DifferentiableAt ℝ D.wall v := fun v hv =>
    (hw.contDiffAt (isOpen_Iio.mem_nhds hv)).differentiableAt (by simp)
  have hm : MonotoneOn (deriv D.wall) (Iio (2 * D.σ ^ 2)) := hconv.monotoneOn_deriv hdiff
  have h := hm.derivWithin_nonneg (x := r)
  rwa [derivWithin_of_isOpen isOpen_Iio hr] at h

theorem wall_hump {D : Tests} (hD : D.Valid) (ψ : PassProfile 1 2) (M : ℕ) :
    Hump (wallSecond D ψ M) (D.σ ^ 2 / 2) (2 * D.σ ^ 2) := by
  have hσ : 0 < D.σ := hD.2.2.2.2.2.2.2.2.2.2.1
  have hσ2 : 0 < D.σ ^ 2 := pow_pos hσ 2
  obtain ⟨_, _, hd2, hnn, _, hz2⟩ := wall_data hD
  have hlow : ∀ r < D.σ ^ 2 / 2, wallSecond D ψ M r = 0 := by
    intro r hr
    unfold wallSecond
    split_ifs
    · rw [hz2 r hr, zero_mul]
    · rfl
  have hfar : ∀ r, 0 < M → 2 * D.σ ^ 2 - 1 / (M : ℝ) < r → wallSecond D ψ M r = 0 := by
    intro r hM hr
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have h1 : (M : ℝ) * (2 * D.σ ^ 2 - r) ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_left
        (show 2 * D.σ ^ 2 - r ≤ 1 / (M : ℝ) by linarith) hMr.le
      rwa [mul_one_div_cancel hMr.ne'] at h2
    unfold wallSecond
    rw [ψ.one _ h1, sub_self, mul_zero, ite_self]
  refine ⟨?_, fun r => ?_, by linarith, hlow, fun r hr => ?_⟩
  · rcases Nat.eq_zero_or_pos M with rfl | hM
    · have h : wallSecond D ψ 0 = fun _ => 0 := by
        funext r
        unfold wallSecond
        rw [Nat.cast_zero, zero_mul, ψ.one 0 zero_le_one, sub_self, mul_zero, ite_self]
      rw [h]
      exact contDiff_const
    · have hMr : (0 : ℝ) < M := by exact_mod_cast hM
      refine contDiff_iff_contDiffAt.mpr fun r => ?_
      rcases lt_or_ge r (2 * D.σ ^ 2) with hr | hr
      · have h : wallSecond D ψ M =ᶠ[𝓝 r]
            fun v => deriv (deriv D.wall) v * (1 - ψ.f (M * (2 * D.σ ^ 2 - v))) := by
          filter_upwards [Iio_mem_nhds hr] with v hv
          exact ite_eq_left (show v < 2 * D.σ ^ 2 from hv)
        refine ContDiffAt.congr_of_eventuallyEq ?_ h
        exact (hd2.contDiffAt (isOpen_Iio.mem_nhds hr)).mul (contDiffAt_const.sub
          (ψ.smooth.contDiffAt.comp r (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id))))
      · have h : wallSecond D ψ M =ᶠ[𝓝 r] fun _ => 0 := by
          have : (0 : ℝ) < 1 / M := by positivity
          filter_upwards [Ioi_mem_nhds (show 2 * D.σ ^ 2 - 1 / (M : ℝ) < r by linarith)]
            with v hv
          exact hfar v hM hv
        exact contDiffAt_const.congr_of_eventuallyEq h
  · unfold wallSecond
    split_ifs with h
    · exact mul_nonneg (hnn r h) (sub_nonneg.mpr (ψ.bounds _).2)
    · exact le_rfl
  · unfold wallSecond
    rw [ite_eq_right (not_lt.mpr hr.le)]

/-- On a level set of the smoothed wall its slope is bounded independently of the index. -/
theorem wall_slope_bound {D : Tests} (hD : D.Valid) (ψ : PassProfile 1 2) (K : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (M : ℕ) (s : ℝ), wallApprox D ψ M s ≤ K →
      slope (wallSecond D ψ M) s ≤ A := by
  have hσ : 0 < D.σ := hD.2.2.2.2.2.2.2.2.2.2.1
  have hσ2 : 0 < D.σ ^ 2 := pow_pos hσ 2
  obtain ⟨hw, hd1, hd2, hnn, hz1, _⟩ := wall_data hD
  have h0 := hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨a, ha, c₁, c₂, hpole⟩ := hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- a point near the pole where the wall exceeds the level
  obtain ⟨u, hu1, hu2, hu3, huK⟩ : ∃ u, D.σ ^ 2 < u ∧ u < 2 * D.σ ^ 2 ∧ a < u ∧
      K < D.wall u := by
    let N := |K| + |c₁| * (2 * D.σ ^ 2) + |c₂| + 1
    have hN : 0 < N := by positivity
    let l := max (max a (D.σ ^ 2)) (2 * D.σ ^ 2 - N⁻¹)
    have hNi : 0 < N⁻¹ := inv_pos.mpr hN
    have hl : l < 2 * D.σ ^ 2 := max_lt (max_lt ha (by linarith)) (by linarith)
    obtain ⟨u, hul, hu2⟩ := exists_between hl
    have h1 : a < u := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hul
    have h2 : D.σ ^ 2 < u := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hul
    have h3 : 2 * D.σ ^ 2 - N⁻¹ < u := (le_max_right _ _).trans_lt hul
    refine ⟨u, h2, hu2, h1, ?_⟩
    rw [hpole u ⟨h1, hu2⟩]
    have h4 : N < (2 * D.σ ^ 2 - u)⁻¹ := by
      rw [lt_inv_comm₀ hN (by linarith)]
      linarith
    have h5 : -(|c₁| * (2 * D.σ ^ 2)) ≤ c₁ * u := by
      refine (neg_le_neg ?_).trans (neg_abs_le _)
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ u by linarith)]
      exact mul_le_mul_of_nonneg_left hu2.le (abs_nonneg _)
    have h6 : -|c₂| ≤ c₂ := neg_abs_le _
    have h7 : K ≤ |K| := le_abs_self _
    dsimp only [N] at h4
    linarith
  let v := (2 * D.σ ^ 2 + u) / 2
  have huv : u ≤ v := by dsimp [v]; linarith
  have hv : v < 2 * D.σ ^ 2 := by dsimp [v]; linarith
  have hsub : ∀ t : ℝ, 0 ≤ t → t < 2 * D.σ ^ 2 → uIcc 0 t ⊆ Iio (2 * D.σ ^ 2) := by
    intro t ht ht' r hr
    rw [uIcc_of_le ht] at hr
    exact hr.2.trans_lt ht'
  have hu0 : 0 ≤ u := by linarith
  have hv0 : 0 ≤ v := hu0.trans huv
  have hint : ∀ t : ℝ, 0 ≤ t → t < 2 * D.σ ^ 2 →
      IntervalIntegrable (deriv (deriv D.wall)) volume 0 t := fun t ht ht' =>
    (hd2.continuousOn.mono (hsub t ht ht')).intervalIntegrable
  let A := ∫ r in (0 : ℝ)..v, deriv (deriv D.wall) r
  have hA : 0 ≤ A := by
    refine integral_nonneg hv0 fun r hr => hnn r (hr.2.trans_lt hv)
  have hle : ∀ M : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ v → slope (wallSecond D ψ M) t ≤ A := by
    intro M t ht htv
    have h := wall_hump hD ψ M
    have ht' : t < 2 * D.σ ^ 2 := htv.trans_lt hv
    refine (integral_mono_on ht (h.intervalIntegrable _ _) (hint t ht ht') fun r hr => ?_).trans ?_
    · have hr' : r < 2 * D.σ ^ 2 := hr.2.trans_lt ht'
      unfold wallSecond
      rw [ite_eq_left hr']
      exact mul_le_of_le_one_right (hnn r hr') (by linarith [(ψ.bounds (M * (2*D.σ^2 - r))).1])
    · refine integral_mono_interval le_rfl ht htv ?_ (hint v hv0 hv)
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun r hr => ?_)
      exact hnn r (hr.2.trans_lt hv)
  refine ⟨A, hA, fun M s hs => ?_⟩
  have h := wall_hump hD ψ M
  by_cases hM : 2 ≤ (M : ℝ) * (2 * D.σ ^ 2 - u)
  · have heq : ∀ r ∈ uIcc 0 u, wallSecond D ψ M r = deriv (deriv D.wall) r := by
      intro r hr
      rw [uIcc_of_le hu0] at hr
      have hr' : r < 2 * D.σ ^ 2 := hr.2.trans_lt hu2
      have h2 : 2 ≤ (M : ℝ) * (2 * D.σ ^ 2 - r) :=
        hM.trans (mul_le_mul_of_nonneg_left (by linarith [hr.2]) (Nat.cast_nonneg _))
      unfold wallSecond
      rw [ite_eq_left hr', ψ.zero _ h2, sub_zero, mul_one]
    have hwall : wallApprox D ψ M u = D.wall u := by
      rw [wallApprox_eq_ramp]
      refine ramp_eq_of_derivs (f' := deriv D.wall) (fun r hr => ?_) (fun r hr => ?_)
        h.smooth.continuous.continuousOn (h0 0 (by positivity)) (hz1 0 (by positivity))
      · exact ((hw.contDiffAt (isOpen_Iio.mem_nhds (hsub u hu0 hu2 hr))).differentiableAt
          (by simp)).hasDerivAt
      · rw [heq r hr]
        exact ((hd1.contDiffAt (isOpen_Iio.mem_nhds (hsub u hu0 hu2 hr))).differentiableAt
          (by simp)).hasDerivAt
    have hsu : s < u := by
      by_contra hc
      have hmono := h.monotone_ramp (not_lt.mp hc)
      rw [← wallApprox_eq_ramp, ← wallApprox_eq_ramp, hwall] at hmono
      linarith
    exact (h.monotone_slope hsu.le).trans (hle M u hu0 huv)
  · rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · have hz : wallSecond D ψ 0 = fun _ => 0 := by
        funext r
        unfold wallSecond
        rw [Nat.cast_zero, zero_mul, ψ.one 0 zero_le_one, sub_self, mul_zero, ite_self]
      simpa [slope, hz] using hA
    · have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
      have hhigh : ∀ r, v < r → wallSecond D ψ M r = 0 := by
        intro r hr
        unfold wallSecond
        split_ifs with hr'
        · have h1 : (M : ℝ) * (2 * D.σ ^ 2 - r) ≤ 1 := by
            have h2 : 2 * D.σ ^ 2 - r ≤ (2 * D.σ ^ 2 - u) / 2 := by
              dsimp [v] at hr
              linarith
            have h3 := mul_le_mul_of_nonneg_left h2 hMr.le
            rw [mul_div_assoc'] at h3
            linarith [not_le.mp hM]
          rw [ψ.one _ h1, sub_self, mul_zero]
        · rfl
      have h' : Hump (wallSecond D ψ M) (D.σ ^ 2 / 2) v :=
        ⟨h.smooth, h.nonneg, h.pos, h.low, hhigh⟩
      exact (h'.slope_le s).trans (hle M v hv0 le_rfl)

end SigmaModel.ConditionalInterpolation
