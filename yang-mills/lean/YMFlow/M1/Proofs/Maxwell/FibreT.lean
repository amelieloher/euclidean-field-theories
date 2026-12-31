module

public import YMFlow.M1.Proofs.Maxwell.Region
public import YMFlow.Lib.Gaussian.Gaussian01
import YMFlow.Lib.Gaussian.Gaussian05
public import YMFlow.Lib.Gaussian.Gaussian07
public import YMFlow.Lib.Laplace.Laplace01
import YMFlow.Lib.Misc.Misc01

/-!
# The part `T = χ (S - Q e^{-q})` of Statement 4.18 (helper of Maxwell)

On the line `x ↦ (y, x)`, `T` is `χ₁`-cut and smooth (Step 3: `𝒫_m ≠ 0`, `q ≠ 0` on the discs
`|ζ - x| ≤ ‖k‖/8`); Leibniz and Cauchy give `|∂⁵T| ≤ K ‖k‖⁻³ ≤ K Π_α |k_α|^{-3/4}`, and five
integrations by parts give `|∫_{[-π,π]⁴} T e_R| ≤ C R⁻⁵`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology MeasureTheory

namespace YMFlow.M1.Maxwell

open YMFlow

theorem iteratedDeriv_eq_zero_of_eventually {f : ℝ → ℂ} {x : ℝ} (h : f =ᶠ[𝓝 x] fun _ => 0)
    (n : ℕ) : iteratedDeriv n f x = 0 := by
  rw [iteratedDeriv_eq_of_eventuallyEq h n]
  simp

theorem norm_kpt_pos {y : Fin 3 → ℝ} (hy : y 0 ≠ 0) (x : ℝ) : 0 < ‖Lib.Laplace.kpt y x‖ :=
  lt_of_lt_of_le (abs_pos.2 hy) (Lib.Laplace.abs_y_le_norm_kpt y x 0)

theorem cutF_cY_nonneg (ρ : ℝ) (y : Fin 3 → ℝ) (x : ℝ) : 0 ≤ cutF ρ (cY ρ y) x :=
  mul_nonneg (cY_nonneg ρ y) (chi1_nonneg _)

theorem cutF_cY_le_one (ρ : ℝ) (y : Fin 3 → ℝ) (x : ℝ) : cutF ρ (cY ρ y) x ≤ 1 :=
  mul_le_one₀ (cY_le_one ρ y) (chi1_nonneg _) (chi1_le_one _)

theorem measure_kbox_ne_top : volume kbox ≠ ⊤ := by
  unfold kbox
  exact isCompact_Icc.measure_lt_top.ne

theorem Mz_realK (k : Dir → ℝ) : Mz (realK k) = (Lib.Gaussian.Imod k : ℂ) := by
  have h := Mz_zpt (Fin.init k) (k 3)
  rwa [← realK_kpt, kpt_init] at h

theorem continuous_Nz (b r m : ℕ) :
    Continuous fun k : Dir → ℝ => Nz b r m (hsqc (k 0)) (hsqc (k 1)) (realK k) := by
  unfold Nz Lz
  simp only [Matrix.smul_apply, smul_eq_mul]
  have h0 := (continuous_tjz b r m 0 0 0).comp continuous_realK
  have h1 := (continuous_tjz b r m 0 1 1).comp continuous_realK
  have a0 := Complex.continuous_ofReal.comp (continuous_hsqc.comp (continuous_apply (0 : Dir) : Continuous fun k : Dir → ℝ => k 0))
  have a1 := Complex.continuous_ofReal.comp (continuous_hsqc.comp (continuous_apply (1 : Dir) : Continuous fun k : Dir → ℝ => k 1))
  exact (a1.mul (continuous_const.mul h0)).add (a0.mul (continuous_const.mul h1))

theorem measurable_Sz (b r m : ℕ) :
    Measurable fun k : Dir → ℝ => Sz b r m (hsqc (k 0)) (hsqc (k 1)) (realK k) := by
  unfold Sz
  exact (continuous_Nz b r m).measurable.div
    ((Lib.Misc.differentiable_Pm b m).continuous.comp continuous_realK).measurable

section T

variable {b r m : ℕ} {Cb ρ2 ρ : ℝ} {y : Fin 3 → ℝ}

/-- `S - Q e^{-q}` on the complex line through `(y, ·)`. -/
def gT (b r m : ℕ) (y : Fin 3 → ℝ) (ζ : ℂ) : ℂ :=
  Sz b r m (hsqc (y 0)) (hsqc (y 1)) (zpt y ζ) - Mz (zpt y ζ)

/-- `T` on the line `x ↦ (y, x)`. -/
def uT (b r m : ℕ) (ρ : ℝ) (y : Fin 3 → ℝ) (x : ℝ) : ℂ :=
  (cutF ρ (cY ρ y) x : ℂ) * gT b r m y x

/-- `T = χ (S - Q e^{-q})` on `ℝ⁴`. -/
def Tk (b r m : ℕ) (ρ : ℝ) (k : Dir → ℝ) : ℂ :=
  (chiK ρ k : ℂ) * (Sz b r m (hsqc (k 0)) (hsqc (k 1)) (realK k) - Mz (realK k))

theorem Tk_kpt (y : Fin 3 → ℝ) (x : ℝ) : Tk b r m ρ (Lib.Laplace.kpt y x) = uT b r m ρ y x := by
  unfold Tk uT gT
  rw [chiK_kpt, Lib.Laplace.kpt_zero, Lib.Laplace.kpt_one, realK_kpt]

theorem gT_disc (H : Hyp3 b r m Cb ρ2) {x : ℝ} (hk0 : 0 < ‖Lib.Laplace.kpt y x‖) (hk : ‖Lib.Laplace.kpt y x‖ < ρ2) :
    DifferentiableOn ℂ (gT b r m y) (closedBall (x : ℂ) (‖Lib.Laplace.kpt y x‖ / 8)) ∧
    ∀ ζ ∈ closedBall (x : ℂ) (‖Lib.Laplace.kpt y x‖ / 8),
      ‖gT b r m y ζ‖ ≤ (192 * Cb + 120) * ‖Lib.Laplace.kpt y x‖ ^ 2 := by
  refine ⟨fun ζ hζ => ?_, fun ζ hζ => ?_⟩ <;> rw [mem_closedBall, dist_eq_norm] at hζ
  · obtain ⟨hP, hq, -, -⟩ := step3 H hk0 hk hζ
    exact (((differentiableAt_Sz b r m _ _ hP).comp ζ (differentiable_zpt y ζ)).sub
      ((differentiableAt_Mz hq).comp ζ (differentiable_zpt y ζ))).differentiableWithinAt
  · exact (step3 H hk0 hk hζ).2.2.1

theorem uT_eventually_zero (hρ : 0 < ρ) {x : ℝ} (h : ρ < ‖Lib.Laplace.kpt y x‖) :
    uT b r m ρ y =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [fibre_cut_zero hρ h] with t ht
  simp only [uT, ht, Complex.ofReal_zero, zero_mul]

theorem contDiff_uT (H : Hyp3 b r m Cb ρ2) (hρ : 0 < ρ) (hρ2 : ρ < ρ2) (hy : y 0 ≠ 0) :
    ContDiff ℝ 5 (uT b r m ρ y) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge ρ ‖Lib.Laplace.kpt y x‖ with h | h
  · exact contDiffAt_const.congr_of_eventuallyEq (uT_eventually_zero hρ h)
  · have hk0 := norm_kpt_pos hy x
    have hg := (gT_disc H hk0 (by linarith)).1
    have h1 : ContDiffAt ℝ 5 (fun t : ℝ => gT b r m y t) x :=
      contDiffAt_ofReal_comp isOpen_ball (hg.mono ball_subset_closedBall)
        (mem_ball_self (by positivity)) 5
    have h2 : ContDiffAt ℝ 5 (fun t : ℝ => (cutF ρ (cY ρ y) t : ℂ)) x :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_cutF ρ _ 5)).contDiffAt
    exact h2.mul h1

theorem uT_boundary (hρ : 0 < ρ) (hρπ : ρ < Real.pi) (j : ℕ) :
    iteratedDeriv j (uT b r m ρ y) (-Real.pi) = iteratedDeriv j (uT b r m ρ y) Real.pi := by
  have h : ∀ x : ℝ, |x| = Real.pi → iteratedDeriv j (uT b r m ρ y) x = 0 := fun x hx =>
    iteratedDeriv_eq_zero_of_eventually
      (uT_eventually_zero hρ (by linarith [Lib.Laplace.abs_le_norm_kpt y x])) j
  rw [h _ (by rw [abs_neg, abs_of_pos Real.pi_pos]), h _ (abs_of_pos Real.pi_pos)]

/-- The constant of `|∂⁵T| ≤ K ‖k‖⁻³`. -/
def KT (Cb ρ Bχ : ℝ) : ℝ := 3840 * (Bχ / ρ ^ 5) * (192 * Cb + 120) * 8 ^ 5

theorem KT_nonneg (hC : 0 ≤ Cb) (hρ : 0 < ρ) {Bχ : ℝ} (hB : 0 ≤ Bχ) : 0 ≤ KT Cb ρ Bχ := by
  unfold KT; positivity

theorem norm_iteratedDeriv_uT_le (H : Hyp3 b r m Cb ρ2) (hρ : 0 < ρ) (hρ2 : ρ < ρ2) {Bχ : ℝ}
    (hB : ∀ i ≤ 5, ∀ t, ‖iteratedDeriv i chi1 t‖ ≤ Bχ) (hy : y 0 ≠ 0) (x : ℝ) :
    ‖iteratedDeriv 5 (uT b r m ρ y) x‖ ≤ KT Cb ρ Bχ * (‖Lib.Laplace.kpt y x‖ ^ 3)⁻¹ := by
  have hC := H.1
  have hρ1 : ρ ≤ 1 := by linarith [H.2.2.1]
  have hB0 : 0 ≤ Bχ := (norm_nonneg _).trans (hB 0 (by norm_num) 0)
  have hk0 := norm_kpt_pos hy x
  rcases lt_or_ge ρ ‖Lib.Laplace.kpt y x‖ with h | h
  · rw [iteratedDeriv_eq_zero_of_eventually (uT_eventually_zero hρ h), norm_zero]
    exact mul_nonneg (KT_nonneg hC hρ hB0) (by positivity)
  · obtain ⟨hg, hM⟩ := gT_disc H hk0 (by linarith)
    have hL := norm_iteratedDeriv_smul_ofReal_le (contDiff_cutF ρ (cY ρ y) 5)
      (by positivity : 0 < ‖Lib.Laplace.kpt y x‖ / 8) (by linarith : ‖Lib.Laplace.kpt y x‖ / 8 ≤ 1)
      (fun i hi => norm_iteratedDeriv_cutF_le hρ hρ1 (cY_nonneg ρ y) (cY_le_one ρ y) hB hi x)
      hg hM le_rfl
    refine hL.trans (le_of_eq ?_)
    unfold KT
    field_simp

theorem integral_uT_le (H : Hyp3 b r m Cb ρ2) (hρ : 0 < ρ) (hρ2 : ρ < ρ2) {Bχ : ℝ}
    (hB : ∀ i ≤ 5, ∀ t, ‖iteratedDeriv i chi1 t‖ ≤ Bχ) (hy : ∀ j, y j ≠ 0) :
    ∫ x in (-Real.pi)..Real.pi, ‖iteratedDeriv 5 (uT b r m ρ y) x‖ ≤
      KT Cb ρ Bχ * (∏ j, |y j| ^ (-(3 / 4) : ℝ)) *
        ∫ x in (-Real.pi)..Real.pi, |x| ^ (-(3 / 4) : ℝ) := by
  have hB0 : 0 ≤ Bχ := (norm_nonneg _).trans (hB 0 (by norm_num) 0)
  have hK := KT_nonneg H.1 hρ hB0
  rw [← intervalIntegral.integral_const_mul]
  have hcont : Continuous (iteratedDeriv 5 (uT b r m ρ y)) :=
    (contDiff_uT H hρ hρ2 (hy 0)).continuous_iteratedDeriv 5 le_rfl
  refine intervalIntegral.integral_mono_ae (by linarith [Real.pi_pos])
    (hcont.norm.intervalIntegrable _ _)
    ((Lib.Laplace.intervalIntegrable_abs_rpow (by norm_num) _ _).const_mul _) ?_
  have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [h0] with x hx
  refine (norm_iteratedDeriv_uT_le H hρ hρ2 hB (hy 0) x).trans ?_
  calc KT Cb ρ Bχ * (‖Lib.Laplace.kpt y x‖ ^ 3)⁻¹ ≤
        KT Cb ρ Bχ * ((∏ j, |y j| ^ (-(3 / 4) : ℝ)) * |x| ^ (-(3 / 4) : ℝ)) := by
        gcongr
        exact Lib.Laplace.inv_norm_cube_le hy hx
    _ = _ := by ring

theorem norm_uT_le (H : Hyp3 b r m Cb ρ2) (hρ : 0 < ρ) (hρ2 : ρ < ρ2) (hy : y 0 ≠ 0) (x : ℝ) :
    ‖uT b r m ρ y x‖ ≤ 192 * Cb + 120 := by
  have hC := H.1
  rcases lt_or_ge ρ ‖Lib.Laplace.kpt y x‖ with h | h
  · rw [(uT_eventually_zero hρ h).eq_of_nhds, norm_zero]
    linarith
  · have hk0 := norm_kpt_pos hy x
    have hM := (gT_disc H hk0 (by linarith)).2 x (mem_closedBall_self (by positivity))
    have hk1 : ‖Lib.Laplace.kpt y x‖ ^ 2 ≤ 1 := by
      have : ‖Lib.Laplace.kpt y x‖ ≤ 1 := by linarith [H.2.2.1]
      nlinarith
    unfold uT
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutF_cY_nonneg ρ y x)]
    calc cutF ρ (cY ρ y) x * ‖gT b r m y x‖ ≤ 1 * ((192 * Cb + 120) * 1) := by
          gcongr
          · exact cutF_cY_le_one ρ y x
          · exact hM.trans (by gcongr)
      _ = 192 * Cb + 120 := by ring

theorem measurable_Tk : Measurable (Tk b r m ρ) := by
  have hM : Measurable fun k : Dir → ℝ => Mz (realK k) := by
    simp only [Mz_realK]
    exact Complex.measurable_ofReal.comp Lib.Gaussian.measurable_Imod
  exact (Complex.measurable_ofReal.comp (continuous_chiK ρ).measurable).mul
    ((measurable_Sz b r m).sub hM)

theorem integrableOn_Tk (H : Hyp3 b r m Cb ρ2) (hρ : 0 < ρ) (hρ2 : ρ < ρ2) (R : ℝ) :
    IntegrableOn (fun k => Tk b r m ρ k * Lib.Gaussian.wave R (k 3)) kbox := by
  refine Measure.integrableOn_of_bounded (M := 192 * Cb + 120) measure_kbox_ne_top
    (measurable_Tk.mul ((Lib.Gaussian.continuous_wave R).comp (continuous_apply 3)).measurable).aestronglyMeasurable
    ?_
  have h0 : ∀ᵐ k : Dir → ℝ, k 0 ≠ 0 := Measure.ae_eval_ne (fun _ => volume) 0 0
  refine ae_restrict_of_ae ?_
  filter_upwards [h0] with k hk
  rw [norm_mul, Lib.Gaussian.norm_wave, mul_one, ← kpt_init k, Tk_kpt]
  exact norm_uT_le H hρ hρ2 (by simpa [Fin.init] using hk) _

/-- **The part `T`**: `|∫_{[-π,π]⁴} T e_R| ≤ C R⁻⁵`. -/
theorem box_T (H : Hyp3 b r m Cb ρ2) (hρ : 0 < ρ) (hρ2 : ρ < ρ2) {Bχ : ℝ}
    (hB : ∀ i ≤ 5, ∀ t, ‖iteratedDeriv i chi1 t‖ ≤ Bχ) (R : ℤ) (hR : R ≠ 0) :
    ‖∫ k in kbox, Tk b r m ρ k * Lib.Gaussian.wave (-(R : ℝ)) (k 3)‖ ≤
      (|(R : ℝ)| ^ 5)⁻¹ * (KT Cb ρ Bχ * (∫ y in Lib.Laplace.box3, ∏ j, |y j| ^ (-(3 / 4) : ℝ)) *
        ∫ x in (-Real.pi)..Real.pi, |x| ^ (-(3 / 4) : ℝ)) := by
  set c0 := ∫ x in (-Real.pi)..Real.pi, |x| ^ (-(3 / 4) : ℝ)
  have hP := Lib.Laplace.integrableOn_box3_prod (fun t => |t| ^ (-(3 / 4) : ℝ))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos])).1
      (Lib.Laplace.intervalIntegrable_abs_rpow (by norm_num) _ _))
  have hρπ : ρ < Real.pi := by linarith [H.2.2.1, Real.two_le_pi]
  refine (Lib.Laplace.norm_integral_box_le _ (integrableOn_Tk H hρ hρ2 _)
    (fun y => (|(R : ℝ)| ^ 5)⁻¹ * (KT Cb ρ Bχ * (∏ j, |y j| ^ (-(3 / 4) : ℝ)) * c0))
    (((hP.const_mul _).mul_const _).const_mul _) ?_).trans (le_of_eq ?_)
  · intro y _ hy
    simp only [Tk_kpt, Lib.Laplace.kpt_three]
    refine (Lib.Gaussian.fibre_box R hR _ univ isOpen_univ (subset_univ _)
      (contDiff_uT H hρ hρ2 (hy 0)).contDiffOn fun j _ => uT_boundary hρ hρπ j).trans ?_
    gcongr
    exact integral_uT_le H hρ hρ2 hB hy
  · rw [integral_const_mul, integral_mul_const, integral_const_mul]

end T

end YMFlow.M1.Maxwell
