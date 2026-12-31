module

import KPZ.Proofs.Sec11.Kernels.Scale
import KPZ.Proofs.Sec11.LimitIndependence.KernelSlice
public import KPZ.Proofs.Sec11.Units.Coupling
public import KPZ.Proofs.Sec11.Units.Distribution
public import KPZ.Proofs.Sec11.Units.Estimates
import KPZ.Proofs.Foundations.ContinuousModification.Moments
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.Exponential

/-! Identification of the limiting size and the two probability bounds at the origin. -/

public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.Units

variable {η : Mollifier} {Cw δ cStar G : ℝ}

/-- The affine normalization at the origin at duration t, in the units of B. -/
@[expose] def originNormalize (B : KernelScale Cw) (η : Mollifier) (t x : ℝ) : ℝ :=
  (x - velocity η B.d B.v B.Pp B.ξp * t - Real.log (2 * Real.pi * t)) / B.size η B.T

private theorem normalize_measurable (B : KernelScale Cw) (t : ℝ) :
    Measurable (originNormalize B η t) := by
  unfold originNormalize
  fun_prop

private theorem origin_log (t : ℝ) :
    Real.log (heatKernel t 0) = -Real.log (2 * Real.pi * t) := by
  simp only [heatKernel, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero,
    zero_div, Real.exp_zero, mul_one, Real.log_inv]

private theorem log_small {B : ℕ → KernelScale Cw} (hG : HasUniformGrowthBounds η Cw δ cStar G)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    ∀ᶠ n in atTop, |Real.log (2 * Real.pi * t n)| ≤ (B n).size η (t n) := by
  have hG₀ := zero_lt_one.trans_le hG.2.2.2.1
  have ht' : Tendsto (fun n => 2 * Real.pi * t n) atTop atTop :=
    (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * Real.pi)).comp ht
  have hh := ht'.eventually ((isLittleO_log_rpow_atTop hG.1).bound
    (show 0 < G⁻¹ / (4 * Real.pi) ^ δ by positivity))
  filter_upwards [hh, ht.eventually_ge_atTop 2] with n hn hn'
  change ‖Real.log (2 * Real.pi * t n)‖ ≤ G⁻¹ / (4 * Real.pi) ^ δ *
    ‖(2 * Real.pi * t n) ^ δ‖ at hn
  have htn : 0 ≤ t n := by linarith
  have he : (2 * Real.pi * t n) ^ δ = (4 * Real.pi) ^ δ * (t n / 2) ^ δ := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 2 * Real.pi * t n) _),
    he, ← mul_assoc, div_mul_cancel₀ _ (by positivity)] at hn
  exact hn.trans (size_lower hG (B n) hn')

private theorem origin_slice (B : KernelScale Cw) {r : ℝ} (hr : 0 < r)
    (ht : 2 ≤ r * B.T) (ω : B.Ω) :
    B.continuousSlice η (⟨(0, r), hr⟩ : OrderedTimes) ω (0, 0) =
      originNormalize B η (r * B.T) (twoEndedHeight η B.d B.v B.ξ 0 (r * B.T) 0 0 ω) := by
  have hguard : 2 ≤ B.T * (((⟨(0, r), hr⟩ : OrderedTimes).1).2 -
      ((⟨(0, r), hr⟩ : OrderedTimes).1).1) := by
    simpa only [sub_zero, mul_comm B.T r] using ht
  rw [KPZ.fixedTimes_continuousSlice_apply B _ hguard]
  simp only [KernelScale.landscape, freeHeight, originNormalize, mul_zero, smul_zero, sub_zero,
    mul_comm B.T r]
  rw [origin_log]
  ring

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Landscape × LimitHeight} {S : ℕ → StationaryScale η Cw}

theorem origin_distribution (hS : StrongLimitAlong P Z S) {r : ℝ} (hr : 0 < r) :
    TendstoInDistribution (fun n ω => (S n).toKernelScale.continuousSlice η ⟨(0, r), hr⟩ ω (0, 0))
      atTop (fun ω => landscapeValue (Z ω).1 0 r hr 0 0) (fun n => (S n).P) P := by
  have h := hS.2.2 1 0 (fun _ => ⟨(0, r), hr⟩) (fun i => Fin.elim0 i)
  exact h.continuous_comp (g := fun w : (Fin 1 → KernelSlice) × (Fin 0 → Height) =>
    w.1 0 (0, 0)) ((continuous_eval_const _).comp ((continuous_apply 0).comp continuous_fst))

private theorem exp_normalize {W : Type} [MeasurableSpace W] {M : Measure W}
    {B : KernelScale Cw} {t b c C : ℝ} {F : W → ℝ} (hF : Measurable F)
    (hb : 0 < b) (hc : 0 < c) (hlog : |Real.log (2 * Real.pi * t)| ≤ B.size η t)
    (hscale : B.size η t / B.size η B.T ≤ b)
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (c *
      |(F ω - velocity η B.d B.v B.Pp B.ξp * t) / B.size η t|)) ∂M ≤ ENNReal.ofReal C) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (c / b * |originNormalize B η t (F ω)|)) ∂M) ≤
      ENNReal.ofReal (Real.exp c * C) := by
  let A := B.size η t
  let A₀ := B.size η B.T
  let γ := velocity η B.d B.v B.Pp B.ξp
  have hA := size_pos (η := η) B t
  have hA₀ := size_pos (η := η) B B.T
  have hA' : A ≤ b * A₀ := (div_le_iff₀ hA₀).mp hscale
  have hm : Measurable fun ω => ENNReal.ofReal (Real.exp (c * |(F ω - γ * t) / A|)) := by
    fun_prop
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp c) *
        ENNReal.ofReal (Real.exp (c * |(F ω - γ * t) / A|)) ∂M := by
      refine lintegral_mono fun ω => ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos c).le]
      apply ENNReal.ofReal_le_ofReal
      rw [← Real.exp_add, Real.exp_le_exp, originNormalize, abs_div, abs_div,
        abs_of_pos hA₀, abs_of_pos hA]
      change (c / b) * (|(F ω - γ * t) - Real.log (2 * Real.pi * t)| / A₀) ≤
        c + c * (|F ω - γ * t| / A)
      have hh := (abs_sub (F ω - γ * t) (Real.log (2 * Real.pi * t))).trans
        (add_le_add_right hlog |F ω - γ * t|)
      calc
        _ ≤ c / b * ((|F ω - γ * t| + A) / A₀) := by gcongr
        _ ≤ c * ((|F ω - γ * t| + A) / A) := by
          rw [div_mul_div_comm, ← mul_div_assoc]
          exact div_le_div_of_nonneg_left (by positivity) hA (by simpa only [mul_comm] using hA')
        _ = _ := by rw [add_div, div_self hA.ne']; ring
    _ ≤ _ := by
      rw [lintegral_const_mul _ hm, ENNReal.ofReal_mul (Real.exp_pos c).le]
      exact mul_le_mul_right h _

private theorem power_moment_of_exp {W : Type} [MeasurableSpace W] {M : Measure W} {F : W → ℝ}
    (hF : AEMeasurable F M) {c C : ℝ} (hc : 0 < c)
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * |F ω|)) ∂M ≤ ENNReal.ofReal C) :
    (∫⁻ ω, ENNReal.ofReal (|F ω| ^ (3 : ℝ)) ∂M) ≤ ENNReal.ofReal ((6 / c ^ 3) * C) := by
  have hf : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (c * |F ω|))) M :=
    (Real.continuous_exp.comp (continuous_abs.const_mul c)).measurable.ennreal_ofReal.comp_aemeasurable hF
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (6 / c ^ 3) * ENNReal.ofReal (Real.exp (c * |F ω|)) ∂M := by
      refine lintegral_mono fun ω => ?_
      rw [← ENNReal.ofReal_mul (by positivity), show (3 : ℝ) = (3 : ℕ) by norm_num,
        Real.rpow_natCast]
      apply ENNReal.ofReal_le_ofReal
      have hh := Real.pow_div_factorial_le_exp (c * |F ω|) (by positivity) 3
      norm_num [mul_pow] at hh
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith only [hh]
    _ ≤ _ := by
      rw [lintegral_const_mul'' _ hf, ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_right h _

private theorem sqrt_variance_tendsto {W : ℕ → Type} [∀ n, MeasurableSpace (W n)]
    {M : ∀ n, Measure (W n)} [∀ n, IsProbabilityMeasure (M n)] {X : ∀ n, W n → ℝ} {Y : Ω → ℝ}
    (h : TendstoInDistribution X atTop Y M P) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (|X n ω| ^ (3 : ℝ)) ∂M n ≤ ENNReal.ofReal C) :
    MemLp Y 2 P ∧ Tendsto (fun n => Real.sqrt (variance (X n) (M n))) atTop
      (𝓝 (Real.sqrt (variance Y P))) := by
  obtain ⟨hl, hm, h₁, h₂⟩ :=
    Foundations.firstTwoMomentsConverge 3 C (by norm_num) hC W M Ω P X Y h hb
  refine ⟨hl, Real.continuous_sqrt.continuousAt.tendsto.comp ?_⟩
  rw [variance_eq_sub hl]
  exact (h₂.sub (h₁.pow 2)).congr' (hm.mono fun n hn => (variance_eq_sub hn).symm)

theorem origin_ratio (hbox : PeriodicBoxBounds.Stmt) (hw : 1 ≤ Cw)
    (hG : HasUniformGrowthBounds η Cw δ cStar G) (hS : StrongLimitAlong P Z S)
    (r : ℝ) (hr : 0 < r) :
    MemLp (fun ω => landscapeValue (Z ω).1 0 r hr 0 0) 2 P ∧
    0 < limitSize P (fun ω => (Z ω).1) r hr ∧
    Tendsto (fun n => (S n).toKernelScale.size η (r * (S n).T) /
      (S n).toKernelScale.size η (S n).T) atTop (𝓝 (limitSize P (fun ω => (Z ω).1) r hr)) := by
  let B := fun n => (S n).toKernelScale
  let t := fun n => r * (B n).T
  let N := fun n => originNormalize (B n) η (t n)
  let A := fun n => (B n).size η (B n).T
  let Y : (n : ℕ) → (B n).Ωp → ℝ := fun n ω =>
    if 2 ≤ t n then N n (twoEndedHeight η (B n).d (B n).v (B n).ξp 0 (t n) 0 0 ω) else 0
  have ht := time_mul_tendsto hS.1 hr
  have hA := size_tendsto hS.1 hG
  have hR := side_scaled_tendsto hS.1 hG hr
  have hlog := log_small (B := B) hG ht
  obtain ⟨K, D, c, C, _, hD, hc, hC, hbound⟩ := origin_exponential (η := η) hbox hw
  obtain ⟨a, b, ha, hb, hab⟩ := ratio_uniform hS.1 hG hr
  have hmeas (n : ℕ) (hn : 2 ≤ t n) :
      Measurable (twoEndedHeight η (B n).d (B n).v (B n).ξp 0 (t n) 0 0) :=
    (Foundations.twoEndedConvex η (B n).d (B n).v ⊤ (B n).window.d_pos (B n).window.v_pos.le
      le_top (B n).Ωp (B n).Pp (B n).ξp (B n).whiteP.toIsWhiteNoise 0 (t n)
      (by simpa only [zero_add] using hn)).2.1 0 0
  have hY (n : ℕ) : AEMeasurable (Y n) (B n).Pp := by
    by_cases hn : 2 ≤ t n
    · simpa only [Y, N, ite_eq_left hn, Function.comp_def] using ((normalize_measurable (η := η) (B n) (t n)).comp
        (hmeas n hn)).aemeasurable
    · simp only [Y, ite_eq_right hn, aemeasurable_const]
  have hside (K' : ℝ) : ∀ᶠ n in atTop,
      K' * growthRadius η (B n).d (B n).v (B n).Pp (B n).ξp (t n) ≤ (B n).side.toReal := by
    filter_upwards [hR.eventually_ge_atTop K', ht.eventually_ge_atTop 2] with n hn htn
    exact (le_div_iff₀ (Real.sqrt_pos_of_pos (mul_pos (by linarith : 0 < t n)
      (size_pos (η := η) (B n) (t n))))).mp hn
  have hd := origin_distribution hS hr
  have hdist : TendstoInDistribution Y atTop (fun ω => landscapeValue (Z ω).1 0 r hr 0 0)
      (fun n => (B n).Pp) P := by
    apply distribution_of_close_couplings hd hY
    intro ε κ hε hκ
    obtain ⟨E, d, hE, hd', hcoup⟩ := couple_origin (η := η) (Cw := Cw)
    have hdecay : Tendsto (fun z : ℝ => 4 * (E * Real.exp (-(d * z ^ 2)))) atTop (𝓝 0) := by
      have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_id.const_mul_atTop hd').comp (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)))
      simpa only [zero_mul, mul_zero, Function.comp_def, id_eq] using hh.const_mul E |>.const_mul 4
    obtain ⟨z, hz, hzsmall⟩ :=
      ((eventually_ge_atTop (0 : ℝ)).and (hdecay.eventually (gt_mem_nhds hκ))).exists
    let K' := max K (4 * z * Real.sqrt D)
    filter_upwards [ht.eventually_ge_atTop 2, hside K', hA.eventually_ge_atTop (Real.log 2 / ε)]
      with n htn hs hnA
    change 2 ≤ t n at htn
    have hradius : 0 ≤ growthRadius η (B n).d (B n).v (B n).Pp (B n).ξp (t n) :=
      Real.sqrt_nonneg _
    have hK := (mul_le_mul_of_nonneg_right (le_max_left K _) hradius).trans hs
    have hZ := (mul_le_mul_of_nonneg_right (le_max_right K _) hradius).trans hs
    have hR₁ : z * Real.sqrt (t n * (B n).size η (t n)) ≤ (B n).side.toReal / 4 := by
      have hD' : 1 ≤ Real.sqrt D := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hD
      change 4 * z * Real.sqrt D * Real.sqrt (t n * (B n).size η (t n)) ≤ _ at hZ
      have hh := mul_le_mul_of_nonneg_right hD' (mul_nonneg hz
        (Real.sqrt_nonneg (t n * (B n).size η (t n))))
      nlinarith only [hZ, hh]
    have hR₂ : z * Real.sqrt (t n * twoEndedGrowthSize η (B n).d (B n).v (B n).P (B n).ξ (t n)) ≤
        (B n).side.toReal / 4 := by
      have hscale := (hbound (B n) (t n) htn hK).1
      have hh := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hscale (by linarith : 0 ≤ t n))
      rw [mul_left_comm (t n) D, Real.sqrt_mul (zero_le_one.trans hD)] at hh
      have hh' := mul_le_mul_of_nonneg_left hh hz
      change 4 * z * Real.sqrt D * Real.sqrt (t n * (B n).size η (t n)) ≤ _ at hZ
      nlinarith only [hh', hZ]
    obtain ⟨W, mW, M, hM, F, H, hp, hl, hdiff⟩ := hcoup (B n) (t n) htn
    let : MeasurableSpace W := mW
    let : IsProbabilityMeasure M := hM
    have hp' := hp.comp (normalize_measurable (η := η) (B n) (t n))
    have hl' := hl.comp (normalize_measurable (η := η) (B n) (t n))
    refine ⟨W, mW, M, hM, N n ∘ H, N n ∘ F, ?_, ?_, ?_⟩
    · convert hl' using 1
      funext ω
      exact origin_slice (B n) hr htn ω
    · simpa only [Y, N, ite_eq_left htn, Function.comp_def] using hp'
    · refine (measure_mono ?_).trans ((hdiff z hz hR₁ hR₂).trans ?_)
      · intro ω hω
        have hAs := size_pos (η := η) (B n) (B n).T
        have hlogA : Real.log 2 ≤ ε * A n := by
          have hh := (div_le_iff₀ hε).mp hnA
          linarith only [hh]
        have he : N n (H ω) - N n (F ω) = (H ω - F ω) / A n := by
          dsimp only [N, originNormalize, A]
          rw [← sub_div]
          congr 1
          ring
        change ε < |N n (H ω) - N n (F ω)| at hω
        rw [he, abs_div, abs_of_pos hAs] at hω
        exact hlogA.trans_lt ((lt_div_iff₀ hAs).mp hω)
      · rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
        exact ENNReal.ofReal_le_ofReal hzsmall.le
  let C₃ := (6 / (c / b) ^ 3) * (Real.exp c * C)
  have hmoment : ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (|Y n ω| ^ (3 : ℝ)) ∂(B n).Pp ≤
      ENNReal.ofReal C₃ := by
    filter_upwards [ht.eventually_ge_atTop 2, hside K, hab, hlog] with n htn hsn hbn hln
    change 2 ≤ t n at htn
    refine power_moment_of_exp (hY n) (div_pos hc hb) ?_
    simp only [Y, N, ite_eq_left htn]
    exact exp_normalize (hmeas n htn) hb hc hln hbn.2 (hbound (B n) (t n) htn hsn).2.2
  obtain ⟨hLp, hsd⟩ := sqrt_variance_tendsto hdist (by positivity : 0 ≤ C₃) hmoment
  have hsd' : Tendsto (fun n => (B n).size η (t n) / A n) atTop
      (𝓝 (limitSize P (fun ω => (Z ω).1) r hr)) := by
    have hinv := tendsto_inv_atTop_zero.comp hA
    have hh := hsd.add hinv
    rw [add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [ht.eventually_ge_atTop 2] with n hn
    change 2 ≤ t n at hn
    have hAn := size_pos (η := η) (B n) (B n).T
    let F := twoEndedHeight η (B n).d (B n).v (B n).ξp 0 (t n) 0 0
    have hYn : Y n = fun ω => (A n)⁻¹ *
        (F ω - (velocity η (B n).d (B n).v (B n).Pp (B n).ξp * t n + Real.log (2 * Real.pi * t n))) := by
      funext ω
      simp only [Y, ite_eq_left hn, N, originNormalize, A, F]
      ring
    rw [hYn, variance_const_mul, variance_sub_const (hmeas n hn).aestronglyMeasurable,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hAn.le)]
    change (A n)⁻¹ * Real.sqrt (variance F (B n).Pp) + (A n)⁻¹ =
      (1 + Real.sqrt (variance F (B n).Pp)) / A n
    ring
  exact ⟨hLp, ha.trans_le (ge_of_tendsto hsd' (hab.mono fun _ hn => hn.1)), hsd'⟩

theorem origin_limit_bounds (hbox : PeriodicBoxBounds.Stmt) (hhigh : PeriodicHighValues.Stmt)
    (hw : 1 ≤ Cw) (hG : HasUniformGrowthBounds η Cw δ cStar G) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Z : Ω → Landscape × LimitHeight) (S : ℕ → StationaryScale η Cw), StrongLimitAlong P Z S →
        (∫⁻ ω, ENNReal.ofReal (Real.exp (c * |landscapeGain (Z ω).1 0 1 zero_lt_one 0 0|)) ∂P) ≤
          ENNReal.ofReal C ∧
        ENNReal.ofReal c ≤ P {ω | 1 ≤ landscapeGain (Z ω).1 0 1 zero_lt_one 0 0} := by
  obtain ⟨K, D, c, C, _, _, hc, hC, hbound⟩ := origin_exponential (η := η) hbox hw
  obtain ⟨K', T₀, c', _, hT₀, hc', hhigh'⟩ := hhigh η Cw 2 hw (by norm_num)
  refine ⟨min c c', Real.exp c * C, lt_min hc hc', by positivity, ?_⟩
  intro Ω _ P _ Z S hS
  let B := fun n => (S n).toKernelScale
  let t := fun n => (B n).T
  have hlog := log_small (B := B) hG hS.1.1
  have hlarge : ∀ᶠ n in atTop, max K K' * (B n).radius η ≤ (B n).side.toReal := by
    filter_upwards [hS.1.2.eventually_ge_atTop (max K K'), hS.1.1.eventually_ge_atTop 2] with n hn ht
    exact (le_div_iff₀ (radius_pos (η := η) (B n) (by linarith))).mp hn
  have hd := origin_distribution hS zero_lt_one
  have heq (ω : Ω) : landscapeGain (Z ω).1 0 1 zero_lt_one 0 0 =
      landscapeValue (Z ω).1 0 1 zero_lt_one 0 0 := by
    simp only [landscapeGain, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div,
      add_zero]
  simp only [heq]
  constructor
  · apply distribution_lintegral_bound hd (f := fun x => Real.exp (min c c' * |x|))
      (Real.continuous_exp.comp (continuous_abs.const_mul _)) (fun _ => (Real.exp_pos _).le)
    filter_upwards [hS.1.1.eventually_ge_atTop 2, hlarge, hlog] with n htn hn hln
    have hsn := (mul_le_mul_of_nonneg_right (le_max_left K K') (Real.sqrt_nonneg _)).trans hn
    have he := exp_normalize (B := B n) (t := t n) (b := 1)
      ((Foundations.twoEndedConvex η (B n).d (B n).v (B n).side (B n).window.d_pos (B n).window.v_pos.le
        (KernelEstimates.cutoff_le_side (B n)) (B n).Ω (B n).P (B n).ξ
        (B n).white.toIsWhiteNoise 0 (t n)
        (by simpa only [zero_add] using htn)).2.1 0 0)
      zero_lt_one hc hln (le_of_eq (div_self (size_pos (η := η) (B n) _).ne')) (hbound (B n) (t n) htn hsn).2.1
    refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)).trans he
    rw [origin_slice (B n) zero_lt_one (by simpa only [one_mul] using htn), one_mul, div_one]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
  · apply distribution_closed_lower hd (F := Ici 1) isClosed_Ici
    filter_upwards [hS.1.1.eventually_ge_atTop T₀, hlarge, hlog] with n htn hn hln
    have hsn := (mul_le_mul_of_nonneg_right (le_max_right K K') (Real.sqrt_nonneg _)).trans hn
    have hh := hhigh' (B n).side (B n).side_ge (B n).side_lt (B n).Ωp (B n).Pp (B n).ξp
      (B n).whiteP (B n).Ω (B n).P (B n).ξ (B n).white (B n).d (B n).v (B n).window 0 (t n) htn hsn
    refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (hh.trans (measure_mono ?_))
    intro ω hω
    simp only [mem_preimage, mem_Ici]
    rw [origin_slice (B n) zero_lt_one (by simpa only [one_mul] using hT₀.trans htn),
      one_mul, originNormalize, le_div_iff₀ (size_pos (η := η) (B n) _), one_mul]
    change velocity η (B n).d (B n).v (B n).Pp (B n).ξp * t n + 2 * (B n).size η (t n) <
      twoEndedHeight η (B n).d (B n).v (B n).ξ 0 (0 + t n) 0 0 ω at hω
    rw [zero_add] at hω
    linarith only [hω, (le_abs_self _).trans hln]

end KPZ.Units
