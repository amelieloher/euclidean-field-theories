module

public import YMFlow.M1.Proofs.Maxwell.FibreP
public import YMFlow.Lib.Gaussian.Gaussian01
public import YMFlow.Lib.Gaussian.Gaussian07
public import YMFlow.Lib.Laplace.Laplace01
public import YMFlow.Lib.Misc.Misc11

/-!
# The tail `(1 - χ) Q e^{-q}` on `ℝ⁴` (helper of Maxwell)

`∫_{[-π,π]⁴} χ I e_R = ∫_{ℝ⁴} I e_R - ∫_{ℝ⁴} (1 - χ) I e_R`. On the line `x ↦ (y, x)`, `(1 - χ) I`
vanishes near `‖k‖ < ϱ/2`; otherwise `I = Q e^{-q}` is holomorphic on the disc of radius `ϱ/16` with
`|I| ≤ 4 e^{(ϱ/16)²} e^{-|k|²/2}`. Five integrations by parts on `ℝ` give `C R⁻⁵`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology MeasureTheory

namespace YMFlow.M1.Maxwell

open YMFlow

/-- The Gaussian `e^{-t²/2}`. -/
def gau (t : ℝ) : ℝ := Real.exp (-(1 / 2) * t ^ 2)

theorem integrable_gau : Integrable gau := integrable_exp_neg_mul_sq (by norm_num)

theorem exp_qr_kpt (y : Fin 3 → ℝ) (x : ℝ) :
    Real.exp (-Lib.Misc.sqn (Lib.Laplace.kpt y x) / 2) = (∏ j, gau (y j)) * gau x := by
  rw [qr_kpt, Fin.prod_univ_three]
  unfold gau
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem tail_disc {ρ : ℝ} (hρ : 0 < ρ) {y : Fin 3 → ℝ} {x : ℝ} (hk : ρ / 2 ≤ ‖Lib.Laplace.kpt y x‖) {ζ : ℂ}
    (hζ : ‖ζ - x‖ ≤ ρ / 16) :
    qform (zpt y ζ) ≠ 0 ∧
      ‖Mz (zpt y ζ)‖ ≤ 4 * Real.exp ((ρ / 16) ^ 2) * Real.exp (-Lib.Misc.sqn (Lib.Laplace.kpt y x) / 2) := by
  have hQ : Lib.Misc.sqn (Lib.Laplace.kpt y x) = (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) + x ^ 2 := qr_kpt y x
  have hQk : ‖Lib.Laplace.kpt y x‖ ^ 2 ≤ Lib.Misc.sqn (Lib.Laplace.kpt y x) := sq_norm_le_qr _
  have huv : (ζ.re - x) ^ 2 + ζ.im ^ 2 ≤ (ρ / 16) ^ 2 := by
    have h1 : ‖ζ - x‖ ^ 2 = (ζ.re - x) ^ 2 + ζ.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
      ring
    rw [← h1]
    exact pow_le_pow_left₀ (norm_nonneg _) hζ 2
  have hre : (qform (zpt y ζ)).re = (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) + (ζ.re ^ 2 - ζ.im ^ 2) := by
    rw [qform_zpt, Complex.add_re, Complex.ofReal_re, sq ζ, Complex.mul_re]
    ring
  have hk2 : ρ ^ 2 / 4 ≤ Lib.Misc.sqn (Lib.Laplace.kpt y x) := by nlinarith
  have hs : 0 ≤ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by positivity
  have hlow : Lib.Misc.sqn (Lib.Laplace.kpt y x) / 2 - (ρ / 16) ^ 2 ≤ (qform (zpt y ζ)).re := by
    rw [hre]
    nlinarith [sq_nonneg (ζ.re - x / 2)]
  have hq4 : Lib.Misc.sqn (Lib.Laplace.kpt y x) / 4 ≤ ‖qform (zpt y ζ)‖ :=
    le_trans (by nlinarith) (hlow.trans (Complex.re_le_norm _))
  have hQpos : 0 < Lib.Misc.sqn (Lib.Laplace.kpt y x) := by nlinarith
  have hq0 : qform (zpt y ζ) ≠ 0 := fun h => by rw [h, norm_zero] at hq4; linarith
  refine ⟨hq0, ?_⟩
  unfold Mz Qz
  rw [zpt_zero, zpt_one, norm_mul, norm_div, Complex.norm_exp]
  have hnum : ‖(y 0 : ℂ) ^ 2 + (y 1 : ℂ) ^ 2‖ ≤ Lib.Misc.sqn (Lib.Laplace.kpt y x) := by
    rw [show (y 0 : ℂ) ^ 2 + (y 1 : ℂ) ^ 2 = ((y 0 ^ 2 + y 1 ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), hQ]
    nlinarith [sq_nonneg (y 2), sq_nonneg x]
  have h1 : ‖(y 0 : ℂ) ^ 2 + (y 1 : ℂ) ^ 2‖ / ‖qform (zpt y ζ)‖ ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h2 : Real.exp (-qform (zpt y ζ)).re ≤
      Real.exp ((ρ / 16) ^ 2) * Real.exp (-Lib.Misc.sqn (Lib.Laplace.kpt y x) / 2) := by
    rw [← Real.exp_add, Complex.neg_re]
    exact Real.exp_le_exp.2 (by linarith)
  calc _ ≤ 4 * (Real.exp ((ρ / 16) ^ 2) * Real.exp (-Lib.Misc.sqn (Lib.Laplace.kpt y x) / 2)) :=
        mul_le_mul h1 h2 (Real.exp_nonneg _) (by norm_num)
    _ = _ := by ring

section Tail

variable {ρ : ℝ} {y : Fin 3 → ℝ}

/-- `(1 - χ) I` on the line `x ↦ (y, x)`. -/
def uL (ρ : ℝ) (y : Fin 3 → ℝ) (x : ℝ) : ℂ := ((1 - cutF ρ (cY ρ y) x : ℝ) : ℂ) * Mz (zpt y x)

/-- `(1 - χ) I` on `ℝ⁴`. -/
def Lk (ρ : ℝ) (k : Dir → ℝ) : ℂ := ((1 - chiK ρ k : ℝ) : ℂ) * (Lib.Gaussian.Imod k : ℂ)

theorem Lk_kpt (y : Fin 3 → ℝ) (x : ℝ) : Lk ρ (Lib.Laplace.kpt y x) = uL ρ y x := by
  unfold Lk uL
  rw [chiK_kpt, Mz_zpt]

/-- The constant of `|∂ⁿ((1 - χ) I)| ≤ K e^{-|k|²/2}`. -/
def KL (ρ Bχ : ℝ) : ℝ := 3840 * (1 + Bχ / ρ ^ 5) * (4 * Real.exp ((ρ / 16) ^ 2)) / (ρ / 16) ^ 5

theorem uL_eventually_zero (hρ : 0 < ρ) {x : ℝ} (h : ‖Lib.Laplace.kpt y x‖ < ρ / 2) :
    uL ρ y =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [fibre_cut_one hρ h] with t ht
  simp [uL, ht]

theorem mz_disc (hρ : 0 < ρ) {x : ℝ} (hk : ρ / 2 ≤ ‖Lib.Laplace.kpt y x‖) :
    DifferentiableOn ℂ (fun ζ => Mz (zpt y ζ)) (closedBall (x : ℂ) (ρ / 16)) ∧
    ∀ ζ ∈ closedBall (x : ℂ) (ρ / 16),
      ‖Mz (zpt y ζ)‖ ≤ 4 * Real.exp ((ρ / 16) ^ 2) * Real.exp (-Lib.Misc.sqn (Lib.Laplace.kpt y x) / 2) := by
  refine ⟨fun ζ hζ => ?_, fun ζ hζ => ?_⟩ <;> rw [mem_closedBall, dist_eq_norm] at hζ
  · exact ((differentiableAt_Mz (tail_disc hρ hk hζ).1).comp ζ
      (differentiable_zpt y ζ)).differentiableWithinAt
  · exact (tail_disc hρ hk hζ).2

theorem contDiff_uL (hρ : 0 < ρ) : ContDiff ℝ 5 (uL ρ y) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge ‖Lib.Laplace.kpt y x‖ (ρ / 2) with h | h
  · exact contDiffAt_const.congr_of_eventuallyEq (uL_eventually_zero hρ h)
  · have h1 : ContDiffAt ℝ 5 (fun t : ℝ => Mz (zpt y t)) x :=
      contDiffAt_ofReal_comp (g := fun ζ => Mz (zpt y ζ)) isOpen_ball
        ((mz_disc hρ h).1.mono ball_subset_closedBall) (mem_ball_self (by positivity)) 5
    have h2 : ContDiffAt ℝ 5 (fun t : ℝ => ((1 - cutF ρ (cY ρ y) t : ℝ) : ℂ)) x :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_cutF ρ _ 5))).contDiffAt
    exact h2.mul h1

theorem norm_iteratedDeriv_uL_le (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {Bχ : ℝ}
    (hB : ∀ i ≤ 5, ∀ t, ‖iteratedDeriv i chi1 t‖ ≤ Bχ) {n : ℕ} (hn : n ≤ 5) (x : ℝ) :
    ‖iteratedDeriv n (uL ρ y) x‖ ≤ KL ρ Bχ * Real.exp (-Lib.Misc.sqn (Lib.Laplace.kpt y x) / 2) := by
  have hB0 : 0 ≤ Bχ := (norm_nonneg _).trans (hB 0 (by norm_num) 0)
  rcases lt_or_ge ‖Lib.Laplace.kpt y x‖ (ρ / 2) with h | h
  · rw [iteratedDeriv_eq_zero_of_eventually (uL_eventually_zero hρ h), norm_zero]
    unfold KL
    positivity
  · obtain ⟨hg, hM⟩ := mz_disc hρ h
    refine (norm_iteratedDeriv_smul_ofReal_le (φ := fun t => 1 - cutF ρ (cY ρ y) t)
      (g := fun ζ => Mz (zpt y ζ)) (contDiff_const.sub (contDiff_cutF ρ _ 5)) (by positivity)
      (by linarith)
      (fun i hi => norm_iteratedDeriv_one_sub_cutF_le hρ hρ1 (cY_nonneg ρ y) (cY_le_one ρ y) hB hi x)
      hg hM hn).trans (le_of_eq ?_)
    unfold KL
    ring

theorem integrable_iteratedDeriv_uL (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {Bχ : ℝ}
    (hB : ∀ i ≤ 5, ∀ t, ‖iteratedDeriv i chi1 t‖ ≤ Bχ) {j : ℕ} (hj : j ≤ 5) :
    Integrable (iteratedDeriv j (uL ρ y)) := by
  refine Integrable.mono' ((integrable_gau.const_mul (KL ρ Bχ * ∏ i, gau (y i))))
    ((contDiff_uL hρ).continuous_iteratedDeriv j (by exact_mod_cast hj)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  refine (norm_iteratedDeriv_uL_le hρ hρ1 hB hj x).trans (le_of_eq ?_)
  rw [exp_qr_kpt]
  ring

theorem fibre_line_uL (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {Bχ : ℝ}
    (hB : ∀ i ≤ 5, ∀ t, ‖iteratedDeriv i chi1 t‖ ≤ Bχ) (R : ℤ) (hR : R ≠ 0) :
    ‖∫ x, uL ρ y x * Lib.Gaussian.wave (-(R : ℝ)) x‖ ≤
      (|(R : ℝ)| ^ 5)⁻¹ * (KL ρ Bχ * (∏ j, gau (y j)) * ∫ x, gau x) := by
  have h := ibp_line (-(R : ℝ)) (by exact_mod_cast neg_ne_zero.2 hR) (uL ρ y) (contDiff_uL hρ)
    fun j hj => integrable_iteratedDeriv_uL hρ hρ1 hB hj
  rw [abs_neg] at h
  refine h.trans ?_
  gcongr
  rw [← integral_const_mul]
  refine integral_mono (integrable_iteratedDeriv_uL hρ hρ1 hB le_rfl).norm
    (integrable_gau.const_mul _) fun x => ?_
  refine (norm_iteratedDeriv_uL_le hρ hρ1 hB le_rfl x).trans (le_of_eq ?_)
  rw [exp_qr_kpt]
  ring

theorem measurable_wave3 (R : ℝ) : Measurable fun k : Dir → ℝ => Lib.Gaussian.wave R (k 3) :=
  ((Lib.Gaussian.continuous_wave R).comp (continuous_apply 3)).measurable

theorem integrable_Imod_wave (R : ℝ) :
    Integrable fun k : Dir → ℝ => (Lib.Gaussian.Imod k : ℂ) * Lib.Gaussian.wave R (k 3) := by
  refine Integrable.mono' Lib.Gaussian.integrable_Imod
    ((Complex.measurable_ofReal.comp Lib.Gaussian.measurable_Imod).mul (measurable_wave3 R)).aestronglyMeasurable
    (Eventually.of_forall fun k => ?_)
  rw [norm_mul, Lib.Gaussian.norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Lib.Gaussian.Imod_nonneg k)]

theorem integrable_Lk (R : ℝ) : Integrable fun k : Dir → ℝ => Lk ρ k * Lib.Gaussian.wave R (k 3) := by
  refine Integrable.mono' Lib.Gaussian.integrable_Imod
    (((Complex.measurable_ofReal.comp (measurable_const.sub (continuous_chiK ρ).measurable)).mul
      (Complex.measurable_ofReal.comp Lib.Gaussian.measurable_Imod)).mul (measurable_wave3 R)).aestronglyMeasurable
    (Eventually.of_forall fun k => ?_)
  unfold Lk
  rw [norm_mul, Lib.Gaussian.norm_wave, mul_one, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Lib.Gaussian.Imod_nonneg k),
    abs_of_nonneg (by linarith [chiK_le_one ρ k])]
  have := chiK_nonneg ρ k
  have := Lib.Gaussian.Imod_nonneg k
  nlinarith

/-- **The tail**: `|∫_{ℝ⁴} (1 - χ) I e_R| ≤ C R⁻⁵`. -/
theorem line_L (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {Bχ : ℝ}
    (hB : ∀ i ≤ 5, ∀ t, ‖iteratedDeriv i chi1 t‖ ≤ Bχ) (R : ℤ) (hR : R ≠ 0) :
    ‖∫ k, Lk ρ k * Lib.Gaussian.wave (-(R : ℝ)) (k 3)‖ ≤
      (|(R : ℝ)| ^ 5)⁻¹ * (KL ρ Bχ * (∫ y : Fin 3 → ℝ, ∏ j, gau (y j)) * ∫ x, gau x) := by
  refine (norm_integral_univ_le _ (integrable_Lk _)
    (fun y => (|(R : ℝ)| ^ 5)⁻¹ * (KL ρ Bχ * (∏ j, gau (y j)) * ∫ x, gau x))
    ((((integrable_prod3 gau integrable_gau).const_mul _).mul_const _).const_mul _)
    fun y _ => ?_).trans (le_of_eq ?_)
  · simp only [Lk_kpt, Lib.Laplace.kpt_three]
    exact fibre_line_uL hρ hρ1 hB R hR
  · rw [integral_const_mul, integral_mul_const, integral_const_mul]

/-- `∫_{[-π,π]⁴} χ I e_R = ∫_{ℝ⁴} I e_R - ∫_{ℝ⁴} (1 - χ) I e_R`. -/
theorem integral_box_chi (hρ : 0 < ρ) (hρπ : ρ ≤ Real.pi) (R : ℝ) :
    ∫ k in kbox, (chiK ρ k : ℂ) * (Lib.Gaussian.Imod k : ℂ) * Lib.Gaussian.wave R (k 3) =
      (∫ k, (Lib.Gaussian.Imod k : ℂ) * Lib.Gaussian.wave R (k 3)) - ∫ k, Lk ρ k * Lib.Gaussian.wave R (k 3) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun k hk => by
    rw [chiK_eq_zero_of_notMem hρ hρπ hk]; simp, ← integral_sub (integrable_Imod_wave R)
    (integrable_Lk R)]
  congr 1
  funext k
  unfold Lk
  push_cast
  ring

end Tail

end YMFlow.M1.Maxwell
