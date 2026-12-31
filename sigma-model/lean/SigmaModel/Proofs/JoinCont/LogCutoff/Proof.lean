module

public import SigmaModel.Statements.JoinCont.Polar
public import SigmaModel.Proofs.JoinCont.LogCutoff.Profile
public import SigmaModel.Proofs.JoinCont.LogCutoff.SmoothStep
public import SigmaModel.Proofs.JoinCont.LogCutoff.TimeWeightBound
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # `JoinContLogCutoff`: the logarithmic cutoff of the plane, P2:L4158–4219

The cutoff is `χ x = ramp R (Λ / 2) (log ‖x‖)` with `R = log r` and `Λ = log (r / a)`.
Its weighted Dirichlet cost is at most that of a radial majorant, which is computed in
polar coordinates.
-/

public section

open MeasureTheory Filter Topology

namespace SigmaModel.JoinContLogCutoff

noncomputable section

/-- The radial cutoff with logarithmic ramps. -/
def cut (R L : ℝ) (x : E2) : ℝ := ramp R L (Real.log ‖x‖)

/-- The radial majorant of the weighted cost. -/
def major (R L T s : ℝ) : ℝ :=
  deriv (ramp R L) (Real.log s) ^ 2 * weight T (ramp R L (Real.log s)) / s ^ 2

theorem cut_zero_near_origin {R L : ℝ} (hL : 0 < L) (hp : 0 < R - L) {x : E2} (hx : ‖x‖ < 1) :
    Real.log ‖x‖ < R - L ∧ cut R L x = 0 := by
  have h : Real.log ‖x‖ < R - L :=
    (Real.log_nonpos (norm_nonneg x) hx.le).trans_lt hp
  exact ⟨h, ramp_eq_zero hL (Or.inl h.le)⟩

theorem deriv_ramp_eq_zero {R L ρ : ℝ} (hL : 0 < L) (h : ρ < R - L ∨ R + 1 + L < ρ) :
    deriv (ramp R L) ρ = 0 := by
  have he : ramp R L =ᶠ[𝓝 ρ] fun _ => (0 : ℝ) := by
    rcases h with h | h
    · exact (eventually_lt_nhds h).mono fun y hy => ramp_eq_zero hL (Or.inl hy.le)
    · exact (eventually_gt_nhds h).mono fun y hy => ramp_eq_zero hL (Or.inr hy.le)
  rw [he.deriv_eq, deriv_const]

theorem contDiff_cut {R L : ℝ} (hL : 0 < L) (hp : 0 < R - L) {n : ℕ∞} :
    ContDiff ℝ n (cut R L) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst hx
    have he : cut R L =ᶠ[𝓝 (0 : E2)] fun _ => (0 : ℝ) := by
      have h : ∀ᶠ y : E2 in 𝓝 0, ‖y‖ < 1 :=
        continuous_norm.continuousAt.eventually_lt_const (by simp)
      exact h.mono fun y hy => (cut_zero_near_origin hL hp hy).2
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact (contDiff_ramp R L).contDiffAt.comp x
      ((contDiffAt_norm ℝ hx).log (norm_ne_zero_iff.mpr hx))

theorem tsupport_cut {R L : ℝ} (hL : 0 < L) (hp : 0 < R - L) :
    tsupport (cut R L) ⊆ {x : E2 | Real.exp (R - L) ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp (R + 1 + L)} := by
  refine closure_minimal (fun x hx => ?_)
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
  have h₁ : R - L < Real.log ‖x‖ :=
    lt_of_not_ge fun h => hx (ramp_eq_zero hL (Or.inl h))
  have h₂ : Real.log ‖x‖ < R + 1 + L :=
    lt_of_not_ge fun h => hx (ramp_eq_zero hL (Or.inr h))
  have h0 : 0 < ‖x‖ := by
    refine (norm_nonneg x).lt_of_ne fun h => ?_
    rw [← h, Real.log_zero] at h₁
    linarith
  exact ⟨((Real.lt_log_iff_exp_lt h0).mp h₁).le, ((Real.log_lt_iff_lt_exp h0).mp h₂).le⟩

theorem norm_fderiv_cut_le {R L : ℝ} {x : E2} (hx : x ≠ 0) :
    ‖fderiv ℝ (cut R L) x‖ ≤ |deriv (ramp R L) (Real.log ‖x‖)| / ‖x‖ := by
  have hn : DifferentiableAt ℝ (fun y : E2 => ‖y‖) x :=
    (contDiffAt_norm ℝ (n := 1) hx).differentiableAt one_ne_zero
  have hg : HasDerivAt (ramp R L) (deriv (ramp R L) (Real.log ‖x‖)) (Real.log ‖x‖) :=
    ((contDiff_ramp R L (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h := hg.comp_hasFDerivAt x (hn.hasFDerivAt.log (norm_ne_zero_iff.mpr hx))
  have h' : fderiv ℝ (cut R L) x = deriv (ramp R L) (Real.log ‖x‖) •
      (‖x‖⁻¹ • fderiv ℝ (fun y : E2 => ‖y‖) x) := h.fderiv
  have h1 : ‖fderiv ℝ (fun y : E2 => ‖y‖) x‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (lipschitzWith_one_norm (E := E2))
  rw [h', norm_smul, norm_smul, Real.norm_eq_abs, norm_inv, norm_norm, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (inv_nonneg.mpr (norm_nonneg x)) h1)
    (abs_nonneg _)

theorem cost_le_major {R L T : ℝ} (hL : 0 < L) (hp : 0 < R - L) (hT : 0 ≤ T) (x : E2) :
    ‖fderiv ℝ (cut R L) x‖ ^ 2 * joinTimeWeight (cut R L x) T ≤ major R L T ‖x‖ := by
  by_cases hx : x = 0
  · subst hx
    have he : cut R L =ᶠ[𝓝 (0 : E2)] fun _ => (0 : ℝ) := by
      have h : ∀ᶠ y : E2 in 𝓝 0, ‖y‖ < 1 :=
        continuous_norm.continuousAt.eventually_lt_const (by simp)
      exact h.mono fun y hy => (cut_zero_near_origin hL hp hy).2
    rw [he.fderiv_eq]
    simp [major]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_cut_le (R := R) (L := L) hx) 2
  rw [div_pow, sq_abs] at h
  have hw : joinTimeWeight (cut R L x) T ≤ weight T (cut R L x) :=
    joinTimeWeight_le_two_mul_div hT _
  refine (mul_le_mul h hw
    (JoinTimeWeight.proof _ T hT).1 (by positivity)).trans_eq ?_
  rw [major, cut, div_mul_eq_mul_div]

theorem integrable_major {R L T : ℝ} (hL : 0 < L) (hp : 0 < R - L) (hT : 0 ≤ T) :
    Integrable (fun x : E2 => major R L T ‖x‖) := by
  have hw : Continuous (weight T) := by
    unfold weight
    exact continuous_const.div (by fun_prop) fun v => by positivity
  have hg : Continuous fun ρ => deriv (ramp R L) ρ ^ 2 * weight T (ramp R L ρ) :=
    (((contDiff_ramp R L (n := 1)).continuous_deriv le_rfl).pow 2).mul
      (hw.comp (contDiff_ramp R L (n := 1)).continuous)
  have hc : Continuous fun x : E2 => major R L T ‖x‖ := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x = 0
    · subst hx
      have he : (fun x : E2 => major R L T ‖x‖) =ᶠ[𝓝 (0 : E2)] fun _ => (0 : ℝ) := by
        have h : ∀ᶠ y : E2 in 𝓝 0, ‖y‖ < 1 :=
          continuous_norm.continuousAt.eventually_lt_const (by simp)
        refine h.mono fun y hy => ?_
        simp [major, deriv_ramp_eq_zero hL (Or.inl (cut_zero_near_origin hL hp hy).1)]
      exact continuousAt_const.congr he.symm
    have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    exact (hg.continuousAt.comp (continuous_norm.continuousAt.log h0)).div
      (continuous_norm.continuousAt.pow 2) (pow_ne_zero 2 h0)
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : E2) (Real.exp (R + 1 + L)))
      fun x hx => ?_)
  rw [mem_closedBall_zero_iff, not_le] at hx
  have h : R + 1 + L < Real.log ‖x‖ :=
    (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hx)).mpr hx
  simp [major, deriv_ramp_eq_zero hL (Or.inr h)]

theorem integral_major_le {R L M T : ℝ} (hL : 0 < L) (hp : 0 < R - L)
    (hM : ∀ u, |deriv Real.smoothTransition u| ≤ M) (hT : 0 ≤ T) :
    ∫ x : E2, major R L T ‖x‖ ≤ 4 * Real.pi ^ 2 * M * √T / L := by
  have hq : 0 ≤ R + 1 + L := by linarith
  have h1 : (1 : ℝ) ≤ Real.exp (R + 1 + L) := Real.one_le_exp hq
  have hball : (volume : Measure E2).real (Metric.ball 0 1) = Real.pi := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two]
    simp [Real.pi_nonneg]
  have hzero : ∀ s ∈ Set.Ioi (0 : ℝ) \ Set.Ioc 1 (Real.exp (R + 1 + L)),
      s ^ 1 • major R L T s = 0 := by
    rintro s ⟨hs, hs'⟩
    have hs0 : 0 < s := hs
    have h : Real.log s < R - L ∨ R + 1 + L < Real.log s := by
      rcases le_or_gt s 1 with h | h
      · exact Or.inl ((Real.log_nonpos hs0.le h).trans_lt hp)
      · exact Or.inr ((Real.lt_log_iff_exp_lt hs0).mpr
          (lt_of_not_ge fun h' => hs' ⟨h, h'⟩))
    simp [major, deriv_ramp_eq_zero hL h]
  have hrad : ∫ s in Set.Ioi (0 : ℝ), s ^ 1 • major R L T s =
      ∫ s in (1 : ℝ)..Real.exp (R + 1 + L),
        deriv (ramp R L) (Real.log s) ^ 2 * weight T (ramp R L (Real.log s)) / s := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun s hs => zero_lt_one.trans hs.1) hzero, intervalIntegral.integral_of_le h1]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hs0 : s ≠ 0 := (zero_lt_one.trans hs.1).ne'
    simp only [major, pow_one, smul_eq_mul]
    field_simp
  have hdim : Module.finrank ℝ E2 = 2 := finrank_euclideanSpace_fin
  rw [integral_fun_norm_addHaar volume (major R L T), hdim, hball]
  simp only [Nat.add_one_sub_one, nsmul_eq_mul, smul_eq_mul (a := Real.pi), Nat.cast_ofNat]
  rw [hrad]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (integral_ramp_cost_le hL hM hT hp.le le_rfl) Real.pi_nonneg) zero_le_two).trans_eq ?_
  ring

end

end SigmaModel.JoinContLogCutoff

namespace SigmaModel

open JoinContLogCutoff

/-- C2, the smooth logarithmic cutoff and the bound of its weighted cost, P2:L4158–4219. -/
theorem JoinContLogCutoff.proof : JoinContLogCutoff.Stmt := by
  obtain ⟨M, hM0, hM⟩ := exists_deriv_smoothTransition_bound
  refine ⟨8 * Real.pi ^ 2 * M, by positivity, fun a r ha hr => ?_⟩
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hr0 : 0 < r := (mul_pos (Real.exp_pos 1) ha0).trans_le hr
  have hA : 0 ≤ Real.log a := Real.log_nonneg ha
  have hΛ : Real.log (r / a) = Real.log r - Real.log a := Real.log_div hr0.ne' ha0.ne'
  have hΛ1 : 1 ≤ Real.log r - Real.log a := by
    rw [← hΛ, Real.le_log_iff_exp_le (div_pos hr0 ha0), le_div_iff₀ ha0]
    exact hr
  set R := Real.log r with hR
  set L := (Real.log r - Real.log a) / 2 with hLdef
  have hL : 0 < L := by linarith
  have hp : 0 < R - L := by linarith
  have hin : a < Real.exp (R - L) :=
    (Real.log_lt_iff_lt_exp ha0).mp (by linarith)
  have hout : Real.exp (R + 1 + L) < 2 * Real.exp 1 * r ^ 2 / a := by
    have hb : 0 < 2 * Real.exp 1 * r ^ 2 / a := by positivity
    rw [← Real.lt_log_iff_exp_lt hb, Real.log_div (by positivity) ha0.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_mul two_ne_zero (Real.exp_ne_zero 1),
      Real.log_exp, Real.log_pow, ← hR]
    have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    push_cast
    linarith
  have hsupp := tsupport_cut hL hp
  refine ⟨cut R L, ⟨contDiff_cut hL hp, ?_, ?_, fun x => ramp_mem _ _ _, ?_⟩, fun T hT => ?_⟩
  · exact (isCompact_closedBall (0 : E2) (Real.exp (R + 1 + L))).of_isClosed_subset
      (isClosed_tsupport _) fun x hx => mem_closedBall_zero_iff.mpr (hsupp hx).2
  · exact fun x hx => ⟨hin.trans_le (hsupp hx).1, (hsupp hx).2.trans_lt hout⟩
  · intro x h₁ h₂
    have h0 : 0 < ‖x‖ := hr0.trans_le h₁
    refine ramp_eq_one hL (Real.log_le_log hr0 h₁) ?_
    have h := Real.log_le_log h0 h₂
    rw [Real.log_mul (Real.exp_ne_zero 1) hr0.ne', Real.log_exp, ← hR] at h
    linarith
  have hint := integrable_major hL hp hT
  have hmeas : Measurable fun x : E2 =>
      ‖fderiv ℝ (cut R L) x‖ ^ 2 * joinTimeWeight (cut R L x) T := by
    have hc : Measurable (cut R L) := (contDiff_cut hL hp (n := 0)).continuous.measurable
    refine ((measurable_fderiv ℝ (cut R L)).norm.pow_const 2).mul ?_
    unfold joinTimeWeight
    exact Measurable.ite (measurableSet_eq_fun hc measurable_const) measurable_const
      (by fun_prop)
  have hF : Integrable (fun x : E2 =>
      ‖fderiv ℝ (cut R L) x‖ ^ 2 * joinTimeWeight (cut R L x) T) := by
    refine hint.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (JoinTimeWeight.proof _ T hT).1)]
    exact cost_le_major hL hp hT x
  refine ⟨hF, ?_⟩
  refine (integral_mono hF hint fun x => cost_le_major hL hp hT x).trans
    ((integral_major_le hL hp hM hT).trans_eq ?_)
  have hLΛ : Real.log (r / a) = 2 * L := by
    rw [hΛ, hLdef, hR]
    ring
  rw [hLΛ]
  ring_nf

end SigmaModel
