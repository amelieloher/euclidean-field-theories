module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import YMFlow.M1.Statements.Facts

/-!
# YMFlow.Lib.Gaussian.Gaussian01

Library subject `Gaussian`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Byparts.Ibp`
- `YMFlow.M1.Proofs.F2_3.Density`
- `YMFlow.M1.Proofs.F2_3.Gauss`
- `YMFlow.M1.Proofs.GaussCompare.Moments`
- `YMFlow.M1.Proofs.LocalFn.Slot`
- `YMFlow.M1.Proofs.Maxwell.Ibp`
- `YMFlow.M2.Proofs.GaugeDiff.Calc`
- `YMFlow.M2.Proofs.HeatGauss.PolyCalc`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Gaussian

open MeasureTheory Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- The integral of a directional derivative of a compactly supported `C¹` function vanishes. -/
theorem integral_fderiv_eq_zero {Ψ : E → ℝ} (h : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ) (v : E) :
    ∫ x, fderiv ℝ Ψ x v ∂μ = 0 := by
  have hd : ∀ x, HasFDerivAt Ψ (fderiv ℝ Ψ x) x := fun x =>
    (h.differentiable one_ne_zero x).hasFDerivAt
  have hint : Integrable (fun x => fderiv ℝ Ψ x v) μ := by
    have hcont : Continuous fun x => fderiv ℝ Ψ x v :=
      (h.continuous_fderiv one_ne_zero).clm_apply continuous_const
    refine hcont.integrable_of_hasCompactSupport ?_
    exact (hc.fderiv (𝕜 := ℝ)).mono' fun x hx => subset_tsupport _
      (Function.mem_support.2 fun h0 => (Function.mem_support.1 hx) (by rw [h0]; rfl))
  have key := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable (μ := μ)
    (f := fun _ : E => (1 : ℝ)) (f' := fun _ => 0) (g := Ψ) (g' := fderiv ℝ Ψ) (v := v)
    (B := ContinuousLinearMap.mul ℝ ℝ) (by simp) (by simpa using hint)
    (by simpa using h.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => hasFDerivAt_const _ _) (fun x _ => hd x)
  simpa using key

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MeasureTheory Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A product with a continuous function vanishing outside `closedBall 0 R` is continuous if the other
factor is continuous on the larger ball `ball 0 ρ`. -/
theorem continuous_mul_cut {κ g : E → ℝ} {R ρ : ℝ} (hRρ : R < ρ) (hκ : Continuous κ)
    (hκ0 : ∀ x, R ≤ ‖x‖ → κ x = 0) (hg : ContinuousOn g (ball 0 ρ)) :
    Continuous fun x => κ x * g x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : ‖x‖ < ρ
  · exact hκ.continuousAt.mul (hg.continuousAt (isOpen_ball.mem_nhds (by simpa using hx)))
  · have hev : (fun y => κ y * g y) =ᶠ[nhds x] fun _ => 0 := by
      have : {y : E | R < ‖y‖} ∈ nhds x :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds (by simp; linarith)
      filter_upwards [this] with y hy
      rw [hκ0 y hy.le, zero_mul]
    exact (continuousAt_const.congr hev.symm)

/-- The same for `C¹`: a product with a `C¹` function vanishing outside `closedBall 0 R` is `C¹` if the
other factor is `C¹` at every point of `ball 0 ρ`. -/
theorem contDiff_mul_cut {κ g : E → ℝ} {R ρ : ℝ} (hRρ : R < ρ) (hκ : ContDiff ℝ 1 κ)
    (hκ0 : ∀ x, R ≤ ‖x‖ → κ x = 0) (hg : ∀ x ∈ ball (0 : E) ρ, ContDiffAt ℝ 1 g x) :
    ContDiff ℝ 1 fun x => κ x * g x := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : ‖x‖ < ρ
  · exact hκ.contDiffAt.mul (hg x (by simpa using hx))
  · have hev : (fun y => κ y * g y) =ᶠ[nhds x] fun _ => 0 := by
      have : {y : E | R < ‖y‖} ∈ nhds x :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds (by simp; linarith)
      filter_upwards [this] with y hy
      rw [hκ0 y hy.le, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

omit [NormedSpace ℝ E] in
theorem hasCompactSupport_mul_cut [ProperSpace E] {κ g : E → ℝ} {R : ℝ}
    (hκ0 : ∀ x, R ≤ ‖x‖ → κ x = 0) :
    HasCompactSupport fun x => κ x * g x := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E) R) fun x hx => ?_
  have : R ≤ ‖x‖ := by
    simp only [mem_closedBall, dist_zero_right, not_le] at hx
    exact hx.le
  rw [hκ0 x this, zero_mul]

/-- **The identity of Step 1** (note:1553-1555): for a `C¹` cut-off `κ` vanishing outside
`closedBall 0 R`, `C¹` functions `φ`, `ω` and a continuous `P` on `ball 0 ρ` (`R < ρ`), a direction `v` and a
number `s`:
`∫ κ (φ P - s ∂_vφ) ω = ∫ (s ∂_vκ φ ω + κ φ (s ∂_vω + P ω))`. -/
theorem ibp_identity [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {κ φ ω P : E → ℝ} {R ρ : ℝ} (hRρ : R < ρ) (hκ : ContDiff ℝ 1 κ)
    (hκ0 : ∀ x, R ≤ ‖x‖ → κ x = 0) (hφ : ∀ x ∈ ball (0 : E) ρ, ContDiffAt ℝ 1 φ x)
    (hω : ∀ x ∈ ball (0 : E) ρ, ContDiffAt ℝ 1 ω x) (hP : ContinuousOn P (ball 0 ρ)) (v : E)
    (s : ℝ) :
    ∫ x, κ x * ((φ x * P x - s * fderiv ℝ φ x v) * ω x) ∂μ =
      ∫ x, (s * fderiv ℝ κ x v * (φ x * ω x) + κ x * (φ x * (s * fderiv ℝ ω x v + P x * ω x))) ∂μ := by
  have hO : IsOpen (ball (0 : E) ρ) := isOpen_ball
  have hφO : ContDiffOn ℝ 1 φ (ball 0 ρ) := fun x hx => (hφ x hx).contDiffWithinAt
  have hωO : ContDiffOn ℝ 1 ω (ball 0 ρ) := fun x hx => (hω x hx).contDiffWithinAt
  have hφ' : ContinuousOn (fun x => fderiv ℝ φ x v) (ball 0 ρ) :=
    ((hφO.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const)
  have hω' : ContinuousOn (fun x => fderiv ℝ ω x v) (ball 0 ρ) :=
    ((hωO.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const)
  -- the derivative of the cut-off vanishes outside `closedBall 0 R`
  have hκ'0 : ∀ x, R < ‖x‖ → fderiv ℝ κ x = 0 := by
    intro x hx
    have hev : κ =ᶠ[nhds x] fun _ => 0 := by
      have : {y : E | R < ‖y‖} ∈ nhds x :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds hx
      filter_upwards [this] with y hy
      exact hκ0 y hy.le
    rw [hev.fderiv_eq]
    simp
  set R' := (R + ρ) / 2 with hR'
  have hRR' : R < R' := by rw [hR']; linarith
  have hR'ρ : R' < ρ := by rw [hR']; linarith
  have hκ1 : ∀ x, R' ≤ ‖x‖ → fderiv ℝ κ x v = 0 := fun x hx => by
    rw [hκ'0 x (lt_of_lt_of_le hRR' hx)]; rfl
  have hκ0' : ∀ x, R' ≤ ‖x‖ → κ x = 0 := fun x hx => hκ0 x (hRR'.le.trans hx)
  have hκd : Continuous fun x => fderiv ℝ κ x v :=
    (hκ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- the function `Ψ = κ φ ω` and its derivative
  have hΨ : ContDiff ℝ 1 fun x => κ x * (φ x * ω x) :=
    contDiff_mul_cut hRρ hκ hκ0 fun x hx => (hφ x hx).mul (hω x hx)
  have hΨc : HasCompactSupport fun x => κ x * (φ x * ω x) := hasCompactSupport_mul_cut hκ0
  have hzero := integral_fderiv_eq_zero (μ := μ) hΨ hΨc v
  have hder : ∀ x, fderiv ℝ (fun x => κ x * (φ x * ω x)) x v =
      fderiv ℝ κ x v * (φ x * ω x) + κ x * (fderiv ℝ φ x v * ω x + φ x * fderiv ℝ ω x v) := by
    intro x
    by_cases hx : ‖x‖ < ρ
    · have hxb : x ∈ ball (0 : E) ρ := by simpa using hx
      have h1 := (hκ.differentiable one_ne_zero x).hasFDerivAt
      have h2 := ((hφ x hxb).differentiableAt one_ne_zero).hasFDerivAt
      have h3 := ((hω x hxb).differentiableAt one_ne_zero).hasFDerivAt
      change fderiv ℝ (κ * (φ * ω)) x v = _
      rw [(h1.mul (h2.mul h3)).fderiv]
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Pi.mul_apply]
      ring
    · have hx' : R < ‖x‖ := by linarith
      have hev : (fun x => κ x * (φ x * ω x)) =ᶠ[nhds x] fun _ => 0 := by
        have : {y : E | R < ‖y‖} ∈ nhds x :=
          (isOpen_lt continuous_const continuous_norm).mem_nhds hx'
        filter_upwards [this] with y hy
        rw [hκ0 y hy.le, zero_mul]
      rw [hev.fderiv_eq, hκ'0 x hx', hκ0 x hx'.le]
      simp
  simp_rw [hder] at hzero
  -- integrability of the three pieces
  have i1 : Integrable (fun x => fderiv ℝ κ x v * (φ x * ω x)) μ :=
    (continuous_mul_cut hR'ρ hκd hκ1 (hφO.continuousOn.mul hωO.continuousOn)).integrable_of_hasCompactSupport (hasCompactSupport_mul_cut hκ1)
  have i2 : Integrable (fun x => κ x * (fderiv ℝ φ x v * ω x)) μ :=
    (continuous_mul_cut hRρ hκ.continuous hκ0 (hφ'.mul hωO.continuousOn)).integrable_of_hasCompactSupport
      (hasCompactSupport_mul_cut hκ0)
  have i3 : Integrable (fun x => κ x * (φ x * fderiv ℝ ω x v)) μ :=
    (continuous_mul_cut hRρ hκ.continuous hκ0 (hφO.continuousOn.mul hω')).integrable_of_hasCompactSupport
      (hasCompactSupport_mul_cut hκ0)
  have i4 : Integrable (fun x => κ x * (φ x * P x * ω x)) μ :=
    (continuous_mul_cut hRρ hκ.continuous hκ0 ((hφO.continuousOn.mul hP).mul
      hωO.continuousOn)).integrable_of_hasCompactSupport (hasCompactSupport_mul_cut hκ0)
  have hsplit : ∫ x, (fderiv ℝ κ x v * (φ x * ω x) +
      κ x * (fderiv ℝ φ x v * ω x + φ x * fderiv ℝ ω x v)) ∂μ =
      ∫ x, fderiv ℝ κ x v * (φ x * ω x) ∂μ + ∫ x, κ x * (fderiv ℝ φ x v * ω x) ∂μ +
        ∫ x, κ x * (φ x * fderiv ℝ ω x v) ∂μ := by
    have i12 : Integrable (fun x => fderiv ℝ κ x v * (φ x * ω x) +
        κ x * (fderiv ℝ φ x v * ω x)) μ := i1.add i2
    rw [← integral_add i1 i2, ← integral_add i12 i3]
    congr 1
    funext x
    ring
  rw [hsplit] at hzero
  have lhs_eq : ∫ x, κ x * ((φ x * P x - s * fderiv ℝ φ x v) * ω x) ∂μ =
      ∫ x, κ x * (φ x * P x * ω x) ∂μ - s * ∫ x, κ x * (fderiv ℝ φ x v * ω x) ∂μ := by
    have j2 : Integrable (fun x => s * (κ x * (fderiv ℝ φ x v * ω x))) μ := i2.const_mul s
    rw [← integral_const_mul, ← integral_sub i4 j2]
    congr 1
    funext x
    ring
  have rhs_eq : ∫ x, (s * fderiv ℝ κ x v * (φ x * ω x) +
      κ x * (φ x * (s * fderiv ℝ ω x v + P x * ω x))) ∂μ =
      s * ∫ x, fderiv ℝ κ x v * (φ x * ω x) ∂μ + s * ∫ x, κ x * (φ x * fderiv ℝ ω x v) ∂μ +
        ∫ x, κ x * (φ x * P x * ω x) ∂μ := by
    have j1 : Integrable (fun x => s * (fderiv ℝ κ x v * (φ x * ω x))) μ := i1.const_mul s
    have j3 : Integrable (fun x => s * (κ x * (φ x * fderiv ℝ ω x v))) μ := i3.const_mul s
    have j13 : Integrable (fun x => s * (fderiv ℝ κ x v * (φ x * ω x)) +
        s * (κ x * (φ x * fderiv ℝ ω x v))) μ := j1.add j3
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add j1 j3, ← integral_add j13 i4]
    congr 1
    funext x
    ring
  rw [lhs_eq, rhs_eq]
  linear_combination (-s) * hzero

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MeasureTheory Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {χ₀ : ℝ → ℝ}

/-- The derivative of a cut-off which is `1` on `[0,1]` vanishes on `(0,1]`. -/
theorem deriv_cutoff_eq_zero (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₀)
    (h1 : ∀ t, 0 ≤ t → t ≤ 1 → χ₀ t = 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    deriv χ₀ t = 0 := by
  have hd : HasDerivAt χ₀ (deriv χ₀ t) t :=
    ((hχ.differentiable (by simp)) t).hasDerivAt
  have hU : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) t :=
    uniqueDiffOn_Icc zero_lt_one t ⟨ht0.le, ht1⟩
  have hc : HasDerivWithinAt χ₀ 0 (Set.Icc (0 : ℝ) 1) t := by
    refine (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (1 : ℝ)).congr (fun y hy => ?_) ?_
    · exact h1 y hy.1 hy.2
    · exact h1 t ht0.le ht1
  exact hU.eq_deriv _ hd.hasDerivWithinAt hc

/-- The radial cut-off is `C¹`, vanishes for `‖x‖ ≥ 2a`, and its derivative is at most `Cχ/a` and
vanishes for `‖x‖ ≤ a`. -/
theorem radial_cutoff (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₀)
    (h1 : ∀ t, 0 ≤ t → t ≤ 1 → χ₀ t = 1) (h2 : ∀ t, 2 ≤ t → χ₀ t = 0) :
    ∃ Cχ : ℝ, 0 ≤ Cχ ∧ ∀ a : ℝ, 0 < a →
      ContDiff ℝ 1 (fun x : F => χ₀ (‖x‖ / a)) ∧
      (∀ x : F, 2 * a ≤ ‖x‖ → χ₀ (‖x‖ / a) = 0) ∧
      ∀ x v : F, |fderiv ℝ (fun y : F => χ₀ (‖y‖ / a)) x v| ≤ Cχ / a * ‖v‖ ∧
        (‖x‖ ≤ a → fderiv ℝ (fun y : F => χ₀ (‖y‖ / a)) x = 0) := by
  have hcd : Continuous (deriv χ₀) := hχ.continuous_deriv (by simp)
  obtain ⟨C0, hC0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcd.continuousOn
  refine ⟨max C0 0, le_max_right _ _, fun a ha => ?_⟩
  -- the derivative of `χ₀` is bounded on `[0, ∞)`
  have hdb : ∀ t, 0 ≤ t → |deriv χ₀ t| ≤ max C0 0 := by
    intro t ht
    by_cases ht2 : t ≤ 2
    · exact (hC0 t ⟨ht, ht2⟩).trans (le_max_left _ _)
    · have hev : χ₀ =ᶠ[nhds t] fun _ => 0 := by
        have : Set.Ioi (2 : ℝ) ∈ nhds t := Ioi_mem_nhds (by linarith)
        filter_upwards [this] with y hy
        exact h2 y (le_of_lt hy)
      rw [hev.deriv_eq]
      simp
  -- near `0` the cut-off is `1`
  have hnear0 : (fun y : F => χ₀ (‖y‖ / a)) =ᶠ[nhds 0] fun _ => 1 := by
    have : ball (0 : F) a ∈ nhds (0 : F) := ball_mem_nhds 0 ha
    filter_upwards [this] with y hy
    have hy' : ‖y‖ < a := by simpa using hy
    exact h1 _ (div_nonneg (norm_nonneg _) ha.le) ((div_le_one ha).2 hy'.le)
  have hdiff : ∀ x : F, x ≠ 0 → HasFDerivAt (fun y : F => χ₀ (‖y‖ / a))
      (deriv χ₀ (‖x‖ / a) • (a⁻¹ • fderiv ℝ (fun y : F => ‖y‖) x)) x := by
    intro x hx
    have hn : HasFDerivAt (fun y : F => ‖y‖) (fderiv ℝ (fun y : F => ‖y‖) x) x :=
      ((contDiffAt_norm (𝕜 := ℝ) hx (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
    have hn' : HasFDerivAt (fun y : F => ‖y‖ / a) (a⁻¹ • fderiv ℝ (fun y : F => ‖y‖) x) x := by
      rw [show (fun y : F => ‖y‖ / a) = fun y => a⁻¹ * ‖y‖ from
        funext fun y => div_eq_inv_mul _ _]
      exact hn.const_mul a⁻¹
    have hχd : HasDerivAt χ₀ (deriv χ₀ (‖x‖ / a)) (‖x‖ / a) :=
      ((hχ.differentiable (by simp)) _).hasDerivAt
    exact hχd.comp_hasFDerivAt x hn'
  refine ⟨?_, ?_, fun x v => ⟨?_, ?_⟩⟩
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x = 0
    · subst hx
      exact contDiffAt_const.congr_of_eventuallyEq hnear0
    · exact (hχ.contDiffAt.of_le (by norm_cast)).comp x
        ((contDiffAt_norm (𝕜 := ℝ) hx).div_const a)
  · intro x hx
    exact h2 _ ((le_div_iff₀ ha).2 (by linarith))
  · by_cases hx : x = 0
    · subst hx
      rw [hnear0.fderiv_eq]
      simp only [fderiv_const_apply]
      simp only [zero_apply, abs_zero]
      exact mul_nonneg (div_nonneg (le_max_right _ _) ha.le) (norm_nonneg _)
    · rw [(hdiff x hx).fderiv]
      have hlip : ‖fderiv ℝ (fun y : F => ‖y‖) x‖ ≤ 1 := by
        have := norm_fderiv_le_of_lipschitz ℝ (f := fun y : F => ‖y‖) (x₀ := x)
          lipschitzWith_one_norm
        simpa using this
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 ha)]
      have h3 : |fderiv ℝ (fun y : F => ‖y‖) x v| ≤ ‖v‖ := by
        have := (fderiv ℝ (fun y : F => ‖y‖) x).le_opNorm v
        rw [Real.norm_eq_abs] at this
        exact this.trans (mul_le_of_le_one_left (norm_nonneg _) hlip)
      have h4 := hdb (‖x‖ / a) (div_nonneg (norm_nonneg _) ha.le)
      calc |deriv χ₀ (‖x‖ / a)| * (a⁻¹ * |fderiv ℝ (fun y : F => ‖y‖) x v|)
          ≤ max C0 0 * (a⁻¹ * ‖v‖) := by
            gcongr
      _ = max C0 0 / a * ‖v‖ := by ring
  · intro hxa
    by_cases hx : x = 0
    · subst hx
      rw [hnear0.fderiv_eq]
      simp
    · rw [(hdiff x hx).fderiv, deriv_cutoff_eq_zero hχ h1 (div_pos (norm_pos_iff.2 hx) ha)
        ((div_le_one ha).2 hxa), zero_smul]

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MeasureTheory Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {μ : Measure F} [μ.IsAddHaarMeasure] {χ₀ : ℝ → ℝ}

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- The pointwise bound behind `slice_bound`. -/
theorem slice_pointwise {Cχ σ s Fb : ℝ} (hσ : 0 < σ) (hs : 0 ≤ s) (hsσ : s ≤ σ) (hCχ : 0 ≤ Cχ)
    (hκ0 : ∀ x : F, 2 * σ ≤ ‖x‖ → χ₀ (‖x‖ / σ) = 0)
    (hκd : ∀ x v : F, |fderiv ℝ (fun y : F => χ₀ (‖y‖ / σ)) x v| ≤ Cχ / σ * ‖v‖)
    (hκd0 : ∀ x : F, ‖x‖ ≤ σ → fderiv ℝ (fun y : F => χ₀ (‖y‖ / σ)) x = 0)
    (hχ01 : ∀ t, 0 ≤ χ₀ t ∧ χ₀ t ≤ 1)
    {φ ω P g : F → ℝ} (v : F) (hv : ‖v‖ ≤ 1)
    (hφb : ∀ x : F, ‖x‖ ≤ 2 * σ → |φ x| ≤ Fb) (hω0 : ∀ x : F, ‖x‖ ≤ 2 * σ → 0 ≤ ω x)
    (herr : ∀ x : F, ‖x‖ < 2 * σ → |s * fderiv ℝ ω x v + P x * ω x| ≤ g x * ω x) (x : F) :
    |s * fderiv ℝ (fun y : F => χ₀ (‖y‖ / σ)) x v * (φ x * ω x) +
        χ₀ (‖x‖ / σ) * (φ x * (s * fderiv ℝ ω x v + P x * ω x))| ≤
      (Fb * Cχ * ({x : F | σ < ‖x‖ ∧ ‖x‖ ≤ 2 * σ}.indicator 1 x) +
        χ₀ (‖x‖ / σ) * (Fb * g x)) * ω x := by
  set κ : F → ℝ := fun y => χ₀ (‖y‖ / σ) with hκdef
  by_cases hx2 : 2 * σ < ‖x‖
  · -- outside the support both terms vanish
    have hev : κ =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx2] with y hy
      exact hκ0 y (le_of_lt hy)
    have hd : fderiv ℝ κ x = 0 := by rw [hev.fderiv_eq]; simp
    have hk : κ x = 0 := hκ0 x hx2.le
    have hind : ({x : F | σ < ‖x‖ ∧ ‖x‖ ≤ 2 * σ}.indicator (1 : F → ℝ) x) = 0 :=
      Set.indicator_of_notMem (fun h => absurd h.2 (not_le.2 hx2)) _
    rw [hd, show χ₀ (‖x‖ / σ) = 0 from hk, hind]
    simp
  have hx2' : ‖x‖ ≤ 2 * σ := not_lt.1 hx2
  have hFb : 0 ≤ Fb := (abs_nonneg _).trans (hφb x hx2')
  have hωx := hω0 x hx2'
  have hφx := hφb x hx2'
  have hκx := hχ01 (‖x‖ / σ)
  -- the cut-off term
  have h1 : |s * fderiv ℝ κ x v * (φ x * ω x)| ≤
      Fb * Cχ * ({x : F | σ < ‖x‖ ∧ ‖x‖ ≤ 2 * σ}.indicator 1 x) * ω x := by
    by_cases hx1 : σ < ‖x‖
    · have hind : ({x : F | σ < ‖x‖ ∧ ‖x‖ ≤ 2 * σ}.indicator (1 : F → ℝ) x) = 1 :=
        Set.indicator_of_mem (show x ∈ {x : F | σ < ‖x‖ ∧ ‖x‖ ≤ 2 * σ} from ⟨hx1, hx2'⟩) _
      rw [hind, abs_mul, abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg hωx, mul_one]
      have hk := hκd x v
      have hsk : s * |fderiv ℝ κ x v| ≤ Cχ := by
        calc s * |fderiv ℝ κ x v| ≤ s * (Cχ / σ * ‖v‖) := mul_le_mul_of_nonneg_left hk hs
          _ ≤ σ * (Cχ / σ * 1) := by
              apply mul_le_mul hsσ (mul_le_mul_of_nonneg_left hv (div_nonneg hCχ hσ.le))
                (mul_nonneg (div_nonneg hCχ hσ.le) (norm_nonneg _)) hσ.le
          _ = Cχ := by field_simp
      calc s * |fderiv ℝ κ x v| * (|φ x| * ω x) ≤ Cχ * (Fb * ω x) :=
            mul_le_mul hsk (mul_le_mul_of_nonneg_right hφx hωx)
              (mul_nonneg (abs_nonneg _) hωx) hCχ
        _ = Fb * Cχ * ω x := by ring
    · have hd : fderiv ℝ κ x = 0 := hκd0 x (not_lt.1 hx1)
      simp [hd]
      exact mul_nonneg (mul_nonneg (mul_nonneg hFb hCχ) (Set.indicator_nonneg
        (fun _ _ => zero_le_one) _)) hωx
  -- the main term
  have h2 : |κ x * (φ x * (s * fderiv ℝ ω x v + P x * ω x))| ≤ κ x * (Fb * g x) * ω x := by
    by_cases hx : ‖x‖ < 2 * σ
    · rw [abs_mul, abs_mul, abs_of_nonneg hκx.1, mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hκx.1
      calc |φ x| * |s * fderiv ℝ ω x v + P x * ω x| ≤ Fb * (g x * ω x) :=
            mul_le_mul hφx (herr x hx) (abs_nonneg _) hFb
        _ = Fb * g x * ω x := by ring
      exact le_of_eq (by ring)
    · have hk : κ x = 0 := hκ0 x (not_lt.1 hx)
      simp [hk]
  calc _ ≤ |s * fderiv ℝ κ x v * (φ x * ω x)| + |κ x * (φ x * (s * fderiv ℝ ω x v + P x * ω x))| :=
        abs_add_le _ _
    _ ≤ _ := by
        have := add_le_add h1 h2
        simp only [hκdef] at this ⊢
        linarith

/-- **The slice inequality**: integration by parts against the radial cut-off at the scale `σ`, with
the error `g` of the logarithmic derivative of the weight `ω`. -/
theorem slice_bound {Cχ σ s Fb : ℝ} (hσ : 0 < σ) (hs : 0 ≤ s) (hsσ : s ≤ σ) (hCχ : 0 ≤ Cχ)
    (hκ : ContDiff ℝ 1 (fun x : F => χ₀ (‖x‖ / σ)))
    (hκ0 : ∀ x : F, 2 * σ ≤ ‖x‖ → χ₀ (‖x‖ / σ) = 0)
    (hκd : ∀ x v : F, |fderiv ℝ (fun y : F => χ₀ (‖y‖ / σ)) x v| ≤ Cχ / σ * ‖v‖)
    (hκd0 : ∀ x : F, ‖x‖ ≤ σ → fderiv ℝ (fun y : F => χ₀ (‖y‖ / σ)) x = 0)
    (hχ01 : ∀ t, 0 ≤ χ₀ t ∧ χ₀ t ≤ 1)
    {φ ω P g : F → ℝ} (v : F) (hv : ‖v‖ ≤ 1)
    (hφ : ∀ x ∈ ball (0 : F) (3 * σ), ContDiffAt ℝ 1 φ x)
    (hφb : ∀ x : F, ‖x‖ ≤ 2 * σ → |φ x| ≤ Fb)
    (hω : ∀ x ∈ ball (0 : F) (3 * σ), ContDiffAt ℝ 1 ω x) (hω0 : ∀ x : F, ‖x‖ ≤ 2 * σ → 0 ≤ ω x)
    (hP : ContinuousOn P (ball 0 (3 * σ)))
    (herr : ∀ x : F, ‖x‖ < 2 * σ → |s * fderiv ℝ ω x v + P x * ω x| ≤ g x * ω x) :
    ‖∫ x, χ₀ (‖x‖ / σ) * ((φ x * P x - s * fderiv ℝ φ x v) * ω x) ∂μ‖ₑ ≤
      ∫⁻ x, ENNReal.ofReal ((Fb * Cχ * ({x : F | σ < ‖x‖ ∧ ‖x‖ ≤ 2 * σ}.indicator 1 x) +
        χ₀ (‖x‖ / σ) * (Fb * g x)) * ω x) ∂μ := by
  have h23 : 2 * σ < 3 * σ := by linarith
  rw [ibp_identity (μ := μ) (κ := fun x : F => χ₀ (‖x‖ / σ)) h23 hκ hκ0 hφ hω hP v s]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => ?_)
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (slice_pointwise hσ hs hsσ hCχ hκ0 hκd hκd0 hχ01 v hv hφb hω0 herr x)

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MeasureTheory ProbabilityTheory Complex
open scoped RealInnerProductSpace
variable {ι : Type} [Fintype ι]

/-- The density of the standard Gaussian law of `EuclideanSpace ℝ ι` with respect to Lebesgue measure. -/
def gdens (ι : Type) [Fintype ι] (x : EuclideanSpace ℝ ι) : ℝ :=
  ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2))⁻¹ * Real.exp (-(‖x‖ ^ 2 / 2))

theorem gdens_pos (x : EuclideanSpace ℝ ι) : 0 < gdens ι x := by
  unfold gdens; positivity

theorem continuous_gdens : Continuous (gdens ι) := by
  unfold gdens; fun_prop

theorem integrable_gdens : Integrable (gdens ι) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ ι) (b := (1 / 2 : ℂ))
    (by norm_num) 0 0
  have h2 := h.norm
  have h3 : Integrable (fun v : EuclideanSpace ℝ ι => Real.exp (-(‖v‖ ^ 2 / 2))) := by
    refine h2.congr (Filter.Eventually.of_forall fun v => ?_)
    simp only [Complex.norm_exp]
    congr 1
    simp [← Complex.ofReal_pow]
    ring
  exact h3.const_mul _

theorem std_eq_withDensity :
    stdGaussian (EuclideanSpace ℝ ι) =
      volume.withDensity (fun x => ENNReal.ofReal (gdens ι x)) := by
  haveI : IsFiniteMeasure (volume.withDensity (fun x : EuclideanSpace ℝ ι => ENNReal.ofReal (gdens ι x))) :=
    isFiniteMeasure_withDensity_ofReal integrable_gdens.hasFiniteIntegral
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_stdGaussian, charFun_apply,
    integral_withDensity_eq_integral_toReal_smul continuous_gdens.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun x => by simp)]
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ ι)
    (b := (1 / 2 : ℂ)) (by norm_num) Complex.I t
  have e : ∀ x : EuclideanSpace ℝ ι, (ENNReal.ofReal (gdens ι x)).toReal • cexp (↑⟪x, t⟫ * I) =
      (((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2))⁻¹ : ℝ) *
        cexp (-(1 / 2 : ℂ) * ‖x‖ ^ 2 + Complex.I * ⟪t, x⟫) := by
    intro x
    rw [ENNReal.toReal_ofReal (gdens_pos x).le, Complex.real_smul]
    unfold gdens
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    rw [real_inner_comm]
    ring_nf
  simp_rw [e]
  rw [integral_const_mul, h]
  rw [finrank_euclideanSpace]
  have hc : ((Real.pi : ℂ) / (1 / 2)) ^ ((Fintype.card ι : ℂ) / 2) =
      (((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast
    congr 1
    ring
  have hne : (((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) ≠ 0)
  rw [hc, ← mul_assoc, Complex.ofReal_inv, inv_mul_cancel₀ hne, one_mul, Complex.I_sq]
  congr 1
  ring

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MeasureTheory ProbabilityTheory
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem mvG_translate (m : EuclideanSpace ℝ ι) (Γ : Matrix ι ι ℝ) :
    multivariateGaussian m Γ = (multivariateGaussian 0 Γ).map (fun x => m + x) := by
  unfold multivariateGaussian
  rw [Measure.map_map (measurable_const_add m) (by fun_prop)]
  simp [Function.comp_def]

theorem realize (m : EuclideanSpace ℝ ι) (A Γ : Matrix ι ι ℝ) (h : A * A.transpose = Γ) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun z => m + YMFlow.matCLM A z) = multivariateGaussian m Γ := by
  have h1 := map_matCLM_multivariateGaussian (Matrix.PosSemidef.one (n := ι) (R := ℝ)) A
  rw [multivariateGaussian_zero_one, Matrix.mul_one, h] at h1
  rw [mvG_translate, ← h1, Measure.map_map (measurable_const_add m) (YMFlow.matCLM A).continuous.measurable]
  rfl

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MeasureTheory ProbabilityTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The absolute power of a coordinate is integrable. -/
theorem integrable_abs_pow (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (p : ι) {k : ℕ} (hk : 0 < k) :
    Integrable (fun x : EuclideanSpace ℝ ι => |x p| ^ k) (multivariateGaussian 0 S) := by
  have h := ((hM ι 0 S hS).2.2.2.2.2 p (k : ℝ) (by exact_mod_cast hk)).1
  simpa [Real.rpow_natCast] using h

/-- The absolute moment of a coordinate. -/
theorem integral_abs_pow (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (p : ι) {k : ℕ} (hk : 0 < k) :
    ∫ x : EuclideanSpace ℝ ι, |x p| ^ k ∂(multivariateGaussian 0 S) =
      S p p ^ ((k : ℝ) / 2) * ∫ y, |y| ^ (k : ℝ) ∂(gaussianReal 0 1) := by
  have h := (hM ι 0 S hS).2.1 p (k : ℝ) (by exact_mod_cast hk)
  simpa [Real.rpow_natCast] using h

/-- A product of `k` reals is at most the sum of their `k`-th powers (in absolute value). -/
theorem abs_prod_le_sum_pow {κ : Type} (T : Finset κ) (y : κ → ℝ) (hT : T.Nonempty) :
    |∏ j ∈ T, y j| ≤ ∑ j ∈ T, |y j| ^ T.card := by
  obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image T (fun j => |y j|) hT
  rw [Finset.abs_prod]
  calc ∏ j ∈ T, |y j| ≤ ∏ _j ∈ T, |y j0| :=
        Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j hj => hmax j hj)
    _ = |y j0| ^ T.card := by rw [Finset.prod_const]
    _ ≤ ∑ j ∈ T, |y j| ^ T.card :=
        Finset.single_le_sum (f := fun j => |y j| ^ T.card) (fun j _ => by positivity) hj0

theorem integrable_prod_coord (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {κ : Type} (T : Finset κ) (p : κ → ι) :
    Integrable (fun x : EuclideanSpace ℝ ι => ∏ j ∈ T, x (p j)) (multivariateGaussian 0 S) := by
  haveI : IsProbabilityMeasure (multivariateGaussian (0 : EuclideanSpace ℝ ι) S) := inferInstance
  rcases T.eq_empty_or_nonempty with h | hne
  · subst h; simp
  · have hk : 0 < T.card := Finset.card_pos.2 hne
    have hb : Integrable (fun x : EuclideanSpace ℝ ι => ∑ j ∈ T, |x (p j)| ^ T.card)
        (multivariateGaussian 0 S) :=
      integrable_finsetSum _ fun j _ => integrable_abs_pow hM hS (p j) hk
    refine Integrable.mono' hb (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact abs_prod_le_sum_pow T (fun j => x (p j)) hne

/-- The mean of a coordinate. -/
theorem integral_coord {S : Matrix ι ι ℝ} (i : ι) :
    ∫ x : EuclideanSpace ℝ ι, x i ∂(multivariateGaussian 0 S) = 0 := by
  have h := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (IsGaussian.integrable_fun_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S))
  simpa using h

/-- The covariance of two coordinates. -/
theorem integral_coord_mul {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    ∫ x : EuclideanSpace ℝ ι, x i * x j ∂(multivariateGaussian 0 S) = S i j := by
  have h := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hS i j
  simpa [covariance, integral_coord] using h

theorem integral_coord_mul3 (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (i j k : ι) :
    ∫ x : EuclideanSpace ℝ ι, x i * x j * x k ∂(multivariateGaussian 0 S) = 0 := by
  simpa using (hM ι 0 S hS).2.2.1 i j k

theorem integral_coord_mul4 (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (i j k m : ι) :
    ∫ x : EuclideanSpace ℝ ι, x i * x j * x k * x m ∂(multivariateGaussian 0 S) =
      S i j * S k m + S i k * S j m + S i m * S j k := by
  simpa using (hM ι 0 S hS).2.2.2.1 i j k m

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open YMFlow
variable {N : ℕ}

theorem evalFin_eq_of_subset {l : ℕ} (F : Form N l) (A : Fin l → (Link ℤ →₀ Lie N))
    (T : Fin l → Finset (Link ℤ)) (hT : ∀ j, (A j).support ⊆ T j) :
    F.evalFin A = ∑ es ∈ Fintype.piFinset T, F es (fun j => A j (es j)) := by
  classical
  unfold Form.evalFin
  refine Finset.sum_subset (fun es hes => ?_) fun es hes hn => ?_
  · simp only [Fintype.mem_piFinset] at hes ⊢
    exact fun j => hT j (hes j)
  · obtain ⟨j, hj⟩ : ∃ j, es j ∉ (A j).support := by
      by_contra h
      push Not at h
      exact hn (Fintype.mem_piFinset.2 h)
    exact (F es).map_coord_zero j (Finsupp.notMem_support_iff.1 hj)

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MeasureTheory Set Complex

/-- The wave `e^{iRx}`. -/
def wave (R : ℝ) (x : ℝ) : ℂ := Complex.exp ((R : ℂ) * (x : ℂ) * Complex.I)

lemma hasDerivAt_wave (R x : ℝ) :
    HasDerivAt (wave R) ((R : ℂ) * Complex.I * wave R x) x := by
  have h1 : HasDerivAt (fun y : ℝ => (R : ℂ) * (y : ℂ) * Complex.I) ((R : ℂ) * 1 * Complex.I) x :=
    (((hasDerivAt_id x).ofReal_comp).const_mul (R : ℂ)).mul_const Complex.I
  have h2 := h1.cexp
  unfold wave
  convert h2 using 1
  ring

lemma hasDerivAt_wave_div (R x : ℝ) (hR : R ≠ 0) :
    HasDerivAt (fun y => wave R y / ((R : ℂ) * Complex.I)) (wave R x) x := by
  have hc : (R : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hR) Complex.I_ne_zero
  have h := (hasDerivAt_wave R x).div_const ((R : ℂ) * Complex.I)
  rwa [mul_div_cancel_left₀ _ hc] at h

lemma norm_wave (R x : ℝ) : ‖wave R x‖ = 1 := by
  unfold wave
  rw [show (R : ℂ) * (x : ℂ) = ((R * x : ℝ) : ℂ) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma continuous_wave (R : ℝ) : Continuous (wave R) := by
  unfold wave
  fun_prop

lemma wave_pi (R : ℤ) : wave R Real.pi = wave R (-Real.pi) := by
  unfold wave
  have h : ((R : ℝ) : ℂ) * (Real.pi : ℂ) * Complex.I =
      ((R : ℝ) : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I + (R : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- One integration by parts over a period. -/
lemma ibp_step (R : ℤ) (hR : R ≠ 0) (v v' : ℝ → ℂ)
    (hv : ∀ x ∈ uIcc (-Real.pi) Real.pi, HasDerivAt v (v' x) x)
    (hv' : IntervalIntegrable v' volume (-Real.pi) Real.pi) (hb : v (-Real.pi) = v Real.pi) :
    ∫ x in (-Real.pi)..Real.pi, v x * wave R x =
      -(((R : ℂ) * Complex.I)⁻¹ * ∫ x in (-Real.pi)..Real.pi, v' x * wave R x) := by
  have hR' : (R : ℝ) ≠ 0 := by exact_mod_cast hR
  have hw : ∀ x ∈ uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun y => wave R y / ((R : ℂ) * Complex.I)) (wave R x) x :=
    fun x _ => hasDerivAt_wave_div R x hR'
  have hwi : IntervalIntegrable (wave R) volume (-Real.pi) Real.pi :=
    (continuous_wave _).intervalIntegrable _ _
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hv hw hv' hwi, hb, wave_pi, sub_self,
    zero_sub]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

lemma hasDerivAt_iteratedDeriv {u : ℝ → ℂ} {J : Set ℝ} (hJ : IsOpen J) (hu : ContDiffOn ℝ 5 u J)
    {j : ℕ} (hj : j < 5) {x : ℝ} (hx : x ∈ J) :
    HasDerivAt (iteratedDeriv j u) (iteratedDeriv (j + 1) u x) x := by
  have hd := hu.differentiableOn_iteratedDerivWithin (m := j) (by exact_mod_cast hj)
    hJ.uniqueDiffOn
  have heq : iteratedDerivWithin j u J =ᶠ[nhds x] iteratedDeriv j u :=
    Filter.eventuallyEq_of_mem (hJ.mem_nhds hx) (iteratedDerivWithin_of_isOpen hJ)
  have hda : DifferentiableAt ℝ (iteratedDeriv j u) x :=
    ((hd x hx).differentiableAt (hJ.mem_nhds hx)).congr_of_eventuallyEq heq.symm
  rw [iteratedDeriv_succ]
  exact hda.hasDerivAt

lemma continuousOn_iteratedDeriv {u : ℝ → ℂ} {J : Set ℝ} (hJ : IsOpen J)
    (hu : ContDiffOn ℝ 5 u J) {j : ℕ} (hj : j ≤ 5) : ContinuousOn (iteratedDeriv j u) J := by
  have hc := hu.continuousOn_iteratedDerivWithin (m := j) (by exact_mod_cast hj) hJ.uniqueDiffOn
  exact hc.congr fun x hx => (iteratedDerivWithin_of_isOpen hJ hx).symm

/-- Five integrations by parts over a period: `∫ u e^{iRx} = (-(iR)⁻¹)^5 ∫ u⁽⁵⁾ e^{iRx}`. -/
lemma ibp_box_eq (R : ℤ) (hR : R ≠ 0) (u : ℝ → ℂ) (J : Set ℝ) (hJ : IsOpen J)
    (hIJ : Icc (-Real.pi) Real.pi ⊆ J) (hu : ContDiffOn ℝ 5 u J)
    (hb : ∀ j < 5, iteratedDeriv j u (-Real.pi) = iteratedDeriv j u Real.pi) :
    ∀ j ≤ 5, ∫ x in (-Real.pi)..Real.pi, u x * wave R x =
      (-((R : ℂ) * Complex.I)⁻¹) ^ j *
        ∫ x in (-Real.pi)..Real.pi, iteratedDeriv j u x * wave R x := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ih (by omega), ibp_step R hR (iteratedDeriv j u) (iteratedDeriv (j + 1) u)
      (fun x hx => hasDerivAt_iteratedDeriv hJ hu (by omega)
        (hIJ (by rwa [uIcc_of_le hpi] at hx)))
      ((continuousOn_iteratedDeriv hJ hu hj).mono (by rwa [uIcc_of_le hpi])).intervalIntegrable
      (hb j (by omega))]
    ring

/-- **Five integrations by parts over a period.** -/
theorem ibp_box (R : ℤ) (hR : R ≠ 0) (u : ℝ → ℂ) (J : Set ℝ) (hJ : IsOpen J)
    (hIJ : Icc (-Real.pi) Real.pi ⊆ J) (hu : ContDiffOn ℝ 5 u J)
    (hb : ∀ j < 5, iteratedDeriv j u (-Real.pi) = iteratedDeriv j u Real.pi) :
    ‖∫ x in (-Real.pi)..Real.pi, u x * wave R x‖ ≤
      (|(R : ℝ)| ^ 5)⁻¹ * ∫ x in (-Real.pi)..Real.pi, ‖iteratedDeriv 5 u x‖ := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [ibp_box_eq R hR u J hJ hIJ hu hb 5 le_rfl, norm_mul, norm_pow, norm_neg, norm_inv, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_intCast, inv_pow]
  gcongr
  refine (intervalIntegral.norm_integral_le_integral_norm
    (f := fun x => iteratedDeriv 5 u x * wave R x) hpi).trans (le_of_eq ?_)
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp [norm_wave]

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open Filter
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Faà di Bruno: the same `n`-jet of `g` gives the same derivatives of order `≤ n` of `g ∘ γ`. -/
theorem iteratedFDeriv_comp_congr_jet {g₁ g₂ : F → G} {γ : E → F} {x : E} {n : ℕ}
    (h₁ : ContDiffAt ℝ n g₁ (γ x)) (h₂ : ContDiffAt ℝ n g₂ (γ x)) (hγ : ContDiffAt ℝ n γ x)
    (hj : ∀ k ≤ n, iteratedFDeriv ℝ k g₁ (γ x) = iteratedFDeriv ℝ k g₂ (γ x)) {i : ℕ}
    (hi : i ≤ n) : iteratedFDeriv ℝ i (g₁ ∘ γ) x = iteratedFDeriv ℝ i (g₂ ∘ γ) x := by
  have hi' : (i : WithTop ℕ∞) ≤ n := by exact_mod_cast hi
  rw [iteratedFDeriv_comp h₁ hγ hi', iteratedFDeriv_comp h₂ hγ hi']
  unfold FormalMultilinearSeries.taylorComp
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [FormalMultilinearSeries.compAlongOrderedFinpartition, ftaylorSeries]
  rw [hj c.length (c.length_le.trans hi)]

/-- An ordered partition of `n` into `n` parts has parts of size one. -/
theorem partSize_eq_one {n : ℕ} (c : OrderedFinpartition n) (hc : c.length = n)
    (m : Fin c.length) : c.partSize m = 1 := by
  have hsum : ∑ m, c.partSize m = n := by
    have := Fintype.card_congr c.equivSigma
    simpa [Fintype.card_sigma] using this
  have hle : ∀ m ∈ (Finset.univ : Finset (Fin c.length)), 1 ≤ c.partSize m :=
    fun m _ => c.partSize_pos m
  have h2 : ∑ _m : Fin c.length, 1 = ∑ m, c.partSize m := by simp [hsum, hc]
  exact ((Finset.sum_eq_sum_iff_of_le hle).1 h2 m (Finset.mem_univ m)).symm

/-- Faà di Bruno: if `g` is flat of order `< n` at `γ₁ x = γ₂ x` and `γ₁`, `γ₂` have the same first
derivative at `x`, then `g ∘ γ₁` and `g ∘ γ₂` have the same `n`-th derivative at `x`. -/
theorem iteratedFDeriv_comp_congr_curve {g : F → G} {γ₁ γ₂ : E → F} {x : E} {n : ℕ}
    (hg : ContDiffAt ℝ n g (γ₁ x)) (h₁ : ContDiffAt ℝ n γ₁ x) (h₂ : ContDiffAt ℝ n γ₂ x)
    (h0 : γ₁ x = γ₂ x) (hlow : ∀ k < n, iteratedFDeriv ℝ k g (γ₁ x) = 0)
    (hd : iteratedFDeriv ℝ 1 γ₁ x = iteratedFDeriv ℝ 1 γ₂ x) :
    iteratedFDeriv ℝ n (g ∘ γ₁) x = iteratedFDeriv ℝ n (g ∘ γ₂) x := by
  have hg₂ : ContDiffAt ℝ n g (γ₂ x) := h0 ▸ hg
  rw [iteratedFDeriv_comp hg h₁ le_rfl, iteratedFDeriv_comp hg₂ h₂ le_rfl, ← h0]
  unfold FormalMultilinearSeries.taylorComp
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [FormalMultilinearSeries.compAlongOrderedFinpartition, ftaylorSeries]
  rcases lt_or_eq_of_le c.length_le with hlt | heq
  · rw [hlow _ hlt]
    ext v
    simp
  · have h1 : ∀ k, k = 1 → iteratedFDeriv ℝ k γ₁ x = iteratedFDeriv ℝ k γ₂ x := by
      rintro k rfl
      exact hd
    congr 1
    funext m
    exact h1 _ (partSize_eq_one c heq m)

/-- The diagonal of a continuous multilinear map is smooth. -/
theorem contDiff_diag {l : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin l => E) F)
    {k : WithTop ℕ∞} : ContDiff ℝ k (fun x : E => M (fun _ => x)) :=
  M.contDiff.comp (contDiff_pi.2 fun _ => contDiff_id)

/-- The diagonal of a multilinear map of degree `l` is homogeneous of degree `l`. -/
theorem diag_smul {l : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin l => E) F) (s : ℝ) (x : E) :
    M (fun _ => s • x) = s ^ l • M (fun _ => x) := by
  have := M.map_smul_univ (fun _ => s) (fun _ => x)
  simpa [Finset.prod_const] using this

/-- The derivatives at `0` of the diagonal of a multilinear map of degree `l` vanish in the orders
`k ≠ l` (homogeneity: `x ↦ 2x` multiplies them by `2^k` and by `2^l`). -/
theorem iteratedFDeriv_diag_of_ne {l k : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin l => E) F)
    (hk : k ≠ l) : iteratedFDeriv ℝ k (fun x : E => M (fun _ => x)) 0 = 0 := by
  set Q : E → F := fun x => M (fun _ => x) with hQdef
  set L : E →L[ℝ] E := (2 : ℝ) • ContinuousLinearMap.id ℝ E
  have hQ : ContDiff ℝ k Q := contDiff_diag M
  have h1 : Q ∘ L = fun x => (2 : ℝ) ^ l • Q x := by
    funext x
    simp only [Function.comp_apply, L, smul_apply, ContinuousLinearMap.id_apply, hQdef]
    exact diag_smul M 2 x
  have h2 := L.iteratedFDeriv_comp_right hQ (0 : E) (i := k) le_rfl
  rw [h1, iteratedFDeriv_const_smul_apply' hQ.contDiffAt, map_zero] at h2
  set D := iteratedFDeriv ℝ k Q 0
  have h3 : (2 : ℝ) ^ l • D = (2 : ℝ) ^ k • D := by
    rw [h2]
    ext v
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, smul_apply,
      L, ContinuousLinearMap.id_apply]
    rw [D.map_smul_univ (fun _ => (2 : ℝ)) v]
    simp [Finset.prod_const]
  have h4 : ((2 : ℝ) ^ l - (2 : ℝ) ^ k) • D = 0 := by rw [sub_smul, h3, sub_self]
  have h5 : (2 : ℝ) ^ l - (2 : ℝ) ^ k ≠ 0 := by
    intro h
    exact hk ((pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)) (sub_eq_zero.1 h)).symm
  exact (smul_eq_zero.1 h4).resolve_left h5

/-- `fderiv f x t = t • f'(x)` on the real line. -/
theorem fderiv_apply_eq_smul_deriv (f : ℝ → E) (x t : ℝ) : fderiv ℝ f x t = t • deriv f x := by
  have h := (fderiv ℝ f x).map_smul t (1 : ℝ)
  rw [smul_eq_mul, mul_one] at h
  exact h

/-- `D^n_z M(γ z,…,γ z)|₀ = n! M(γ'(0),…,γ'(0))` for `γ` of class `C^n` with `γ(0) = 0`, `n ≥ 1`. -/
theorem iteratedDeriv_diag_comp {n : ℕ} (hn : 1 ≤ n)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ) {γ : ℝ → E} (hγ : ContDiffAt ℝ n γ 0)
    (h0 : γ 0 = 0) :
    iteratedDeriv n (fun z => M (fun _ => γ z)) 0 = n.factorial * M (fun _ => deriv γ 0) := by
  set Q : E → ℝ := fun x => M (fun _ => x) with hQdef
  set v := deriv γ 0
  set γ₂ : ℝ → E := fun z => z • v with hγ₂def
  have hQ : ContDiff ℝ n Q := contDiff_diag M
  have hγ₂ : ContDiffAt ℝ n γ₂ 0 := (contDiff_id.smul contDiff_const).contDiffAt
  have hn' : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have hd : iteratedFDeriv ℝ 1 γ 0 = iteratedFDeriv ℝ 1 γ₂ 0 := by
    ext
    rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply, fderiv_apply_eq_smul_deriv,
      fderiv_apply_eq_smul_deriv]
    congr 1
    exact (((hasDerivAt_id (0 : ℝ)).smul_const v).deriv.trans (one_smul ℝ v)).symm
  have hlow : ∀ k < n, iteratedFDeriv ℝ k Q (γ 0) = 0 := fun k hk => by
    rw [h0]
    exact iteratedFDeriv_diag_of_ne M hk.ne
  have hT := iteratedFDeriv_comp_congr_curve hQ.contDiffAt hγ hγ₂ (by simp [h0, γ₂]) hlow hd
  have e1 : (fun z => M (fun _ => γ z)) = Q ∘ γ := rfl
  rw [e1, iteratedDeriv_eq_iteratedFDeriv, hT, ← iteratedDeriv_eq_iteratedFDeriv]
  have e2 : Q ∘ γ₂ = fun z => M (fun _ => v) * z ^ n := by
    funext z
    simp only [Function.comp_apply, hQdef, hγ₂def, diag_smul, smul_eq_mul]
    ring
  rw [e2, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, if_pos rfl]
  ring

/-- The polarisation of 08:40: a symmetric multilinear map `M` of degree `k + 1` whose diagonal is
invariant under the translations by `w` vanishes when its last argument is `w`. -/
theorem multilinear_eq_zero_of_invariant {k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => E) ℝ)
    (hM : ∀ (σ : Equiv.Perm (Fin (k + 1))) (v : Fin (k + 1) → E), M (v ∘ σ) = M v) (w : E)
    (hinv : ∀ (x : E) (t : ℝ), M (fun _ => x + t • w) = M (fun _ => x))
    (v : Fin (k + 1) → E) (hv : v (Fin.last k) = w) : M v = 0 := by
  set P : E → ℝ := fun x => M (fun _ => x) with hPdef
  have hP : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) P := contDiff_diag M
  have hdir : ∀ y : E, fderiv ℝ P y w = 0 := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => y + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
    have h2 : HasDerivAt (fun t : ℝ => P (y + t • w)) (fderiv ℝ P y w) 0 := by
      have hPd : HasFDerivAt P (fderiv ℝ P (y + (0 : ℝ) • w)) (y + (0 : ℝ) • w) :=
        ((contDiff_diag M (k := 1)).differentiable (by simp) _).hasFDerivAt
      have h4 := hPd.comp_hasDerivAt (0 : ℝ) h1
      simp only [zero_smul, add_zero] at h4
      exact h4
    have h3 : (fun t : ℝ => P (y + t • w)) = fun _ => P y := by
      funext t
      exact hinv y t
    rw [h3] at h2
    exact h2.unique (hasDerivAt_const 0 (P y))
  have hD : iteratedFDeriv ℝ (k + 1) P 0 v = 0 := by
    rw [iteratedFDeriv_succ_apply_right, hv]
    set L : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
    have hf : ContDiffAt ℝ k (fun y => fderiv ℝ P y) 0 :=
      (hP.fderiv_right (m := k) (by norm_cast)).contDiffAt
    have h1 := L.iteratedFDeriv_comp_left hf (i := k) le_rfl
    have h2 : L ∘ (fun y => fderiv ℝ P y) = fun _ => 0 := by
      funext y
      exact hdir y
    rw [h2] at h1
    have h3 := congrArg (fun T => T (Fin.init v)) h1
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply] at h3
    rw [iteratedFDeriv_fun_zero] at h3
    simpa [L] using h3.symm
  have hsum := M.iteratedFDeriv_comp_diagonal (0 : E) v
  rw [hD] at hsum
  have h4 : ∑ σ : Equiv.Perm (Fin (k + 1)), M (fun i => v (σ i)) = (k + 1).factorial * M v := by
    have : ∀ σ : Equiv.Perm (Fin (k + 1)), M (fun i => v (σ i)) = M v := fun σ => hM σ v
    simp [this, Finset.card_univ, Fintype.card_perm]
  rw [h4] at hsum
  have hf : ((k + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  exact (mul_eq_zero.1 hsum.symm).resolve_left hf

end YMFlow.Lib.Gaussian

namespace YMFlow.Lib.Gaussian

open MeasureTheory ProbabilityTheory MvPolynomial
variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The polynomial `p` at the point `V + x`. -/
def evA (V : σ → ℝ) (p : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) : ℝ := eval (fun a => V a + x a) p

omit [Fintype σ] [DecidableEq σ] in
theorem evA_add (V : σ → ℝ) (p q : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) :
    evA V (p + q) x = evA V p x + evA V q x := by simp [evA]

omit [Fintype σ] [DecidableEq σ] in
theorem evA_mul (V : σ → ℝ) (p q : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) :
    evA V (p * q) x = evA V p x * evA V q x := by simp [evA]

omit [Fintype σ] [DecidableEq σ] in
theorem evA_C (V : σ → ℝ) (c : ℝ) (x : EuclideanSpace ℝ σ) : evA V (C c) x = c := by simp [evA]

omit [Fintype σ] [DecidableEq σ] in
theorem evA_X (V : σ → ℝ) (a : σ) (x : EuclideanSpace ℝ σ) : evA V (X a) x = V a + x a := by simp [evA]

end YMFlow.Lib.Gaussian
