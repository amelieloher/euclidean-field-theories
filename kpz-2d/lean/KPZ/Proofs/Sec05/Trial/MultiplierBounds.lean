module

import KPZ.Proofs.Common.Coupling
public import KPZ.Statements.Sec05.Basic
import KPZ.Proofs.Sec05.Trial.Multiplier
import KPZ.Proofs.Sec05.Kernel.Coupling
import KPZ.Proofs.Sec05.Gauss.Lattice
import KPZ.Proofs.Sec08.MomentKernels.Periodized
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Sec08.Resolvent.Weight
import KPZ.Proofs.Foundations.Profile.Periodization
import KPZ.Proofs.Common.CellDecomposition

/-!
# Size and mass of the multiplier

The two estimates in Step 1 of the proof of Proposition 5.15, including the case `D < 2d`.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace KPZ.Trial

private noncomputable def circle (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

private theorem continuous_circle : Continuous circle := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

private theorem norm_circle (θ : ℝ) : ‖circle θ‖ = 1 := by
  have h : ‖circle θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    exact Real.cos_sq_add_sin_sq θ
  nlinarith only [h, norm_nonneg (circle θ)]

private theorem scaled_circle_eq (η : Mollifier) {D : ℝ} (hD : 0 < D) (x : Plane) :
    rescale D (circleProfile η) x =
      (2 * Real.pi)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
        rescale (D/2) η.autocorr (x - D • circle θ) := by
  unfold rescale circleProfile
  rw [intervalIntegral.integral_of_le (by positivity), mul_left_comm, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun θ => ?_
  have h : (1 / 2 : ℝ)⁻¹ • (D⁻¹ • x - circle θ) = (D / 2)⁻¹ • (x - D • circle θ) := by
    simp only [smul_sub, smul_smul]
    congr 2 <;> field_simp
  change _ * (_ * η.autocorr ((1 / 2 : ℝ)⁻¹ • (D⁻¹ • x - circle θ))) =
    _ * η.autocorr ((D/2)⁻¹ • (x - D • circle θ))
  rw [h, ← mul_assoc]
  congr 1
  field_simp

private theorem scaled_circle_nonneg (η : Mollifier) {D : ℝ} (hD : 0 < D) (x : Plane) :
    0 ≤ rescale D (circleProfile η) x := by
  rw [scaled_circle_eq η hD]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => resolvent_rescale_autocorr_nonneg η _)

private theorem scaled_circle_vanishes (η : Mollifier) {D : ℝ} (hD : 0 < D) {x : Plane}
    (hx : 9 * D / 8 < ‖x‖) : rescale D (circleProfile η) x = 0 := by
  rw [scaled_circle_eq η hD]
  have h (θ : ℝ) : rescale (D/2) η.autocorr (x - D • circle θ) = 0 := by
    have ht := norm_add_le (x - D • circle θ) (D • circle θ)
    rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg hD.le, norm_circle, mul_one] at ht
    exact resolvent_rescale_autocorr_vanishes η (by positivity : 0 < D/2) (by linarith)
  simp only [h, integral_zero, mul_zero]

private theorem lintegral_translate {f : Plane → ℝ≥0∞} (hf : Measurable f) (z : Plane) :
    (∫⁻ y : Plane, f (y-z)) = ∫⁻ y, f y := by
  simpa only [Function.comp_def, sub_eq_add_neg] using
    (measurePreserving_add_right volume (-z)).lintegral_comp hf

private theorem lintegral_reflect_translate {f : Plane → ℝ≥0∞} (hf : Measurable f) (z : Plane) :
    (∫⁻ y : Plane, f (z-y)) = ∫⁻ y, f y := by
  have h := (Measure.measurePreserving_neg (volume : Measure Plane)).lintegral_comp
    (hf.comp (measurable_const.add measurable_id) : Measurable (fun y : Plane => f (z+y)))
  simp only [Function.comp_def, ← sub_eq_add_neg] at h
  rw [h]
  simpa only [add_comm z, sub_neg_eq_add] using lintegral_translate hf (-z)

private theorem scaled_circle_mass (η : Mollifier) {D : ℝ} (hD : 0 < D) :
    (∫⁻ x, ENNReal.ofReal (rescale D (circleProfile η) x)) = 1 := by
  let R := 2 * Real.pi
  have hR : 0 < R := by dsimp [R]; positivity
  let g (x : Plane) (θ : ℝ) := rescale (D/2) η.autocorr (x - D • circle θ)
  have hc : Continuous (Function.uncurry g) :=
    (resolvent_continuous_rescale_autocorr η _).comp
      (continuous_fst.sub ((continuous_circle.const_smul D).comp continuous_snd))
  have hg (x : Plane) : IntegrableOn (g x) (Ioc 0 R) :=
    ((hc.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have he (x : Plane) : ENNReal.ofReal (rescale D (circleProfile η) x) =
      ENNReal.ofReal R⁻¹ * ∫⁻ θ in Ioc 0 R, ENNReal.ofReal (g x θ) := by
    rw [scaled_circle_eq η hD, ENNReal.ofReal_mul (inv_nonneg.mpr hR.le)]
    rw [ofReal_integral_eq_lintegral_ofReal (hg x) (ae_of_all _ fun _ =>
      resolvent_rescale_autocorr_nonneg η _)]
  simp_rw [he]
  have hm : Measurable (Function.uncurry fun x θ => ENNReal.ofReal (g x θ)) :=
    hc.measurable.ennreal_ofReal
  rw [lintegral_const_mul _ hm.lintegral_prod_right, lintegral_lintegral_swap hm.aemeasurable]
  have hi (θ : ℝ) : ∫⁻ x, ENNReal.ofReal (g x θ) = 1 := by
    rw [show (∫⁻ x, ENNReal.ofReal (g x θ)) =
      ∫⁻ x, ENNReal.ofReal (rescale (D/2) η.autocorr x) from lintegral_translate
        (resolvent_continuous_rescale_autocorr η _).measurable.ennreal_ofReal (D • circle θ)]
    exact resolvent_lintegral_rescale_autocorr η (by positivity)
  simp only [hi, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, one_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hR.le),
    inv_mul_cancel₀ hR.ne', ENNReal.ofReal_one]

private theorem periodized_mass {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {f : Plane → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    {R : ℝ} (hR : ∀ x, R < ‖x‖ → f x = 0) (z : Plane) :
    (∫⁻ y in cell l, ENNReal.ofReal (periodize l f (z-y))) =
      ∫⁻ y, ENNReal.ofReal (f y) := by
  have ha := (ENNReal.toReal_pos hl.ne' hlt.ne).ne'
  have hsum (x : Plane) : Summable (fun β : lattice l => f (x-β)) := by
    obtain ⟨B,hB⟩ := Foundations.Profile.periodize_eq_sum_on_ball ha (S := ‖x‖) hR
    exact summable_of_ne_finset_zero fun β hb => hB x le_rfl β hb
  calc
    _ = ∫⁻ y in cell l, ∑' β : lattice l, ENNReal.ofReal (f (z-(y+β))) := by
      apply lintegral_congr
      intro y
      rw [periodize, ENNReal.ofReal_tsum_of_nonneg (fun _ => hf₀ _) (hsum _)]
      apply tsum_congr
      intro β
      congr 2
      abel
    _ = ∫⁻ y, ENNReal.ofReal (f (z-y)) :=
      KPZ.lintegral_cell_tsum_translate hl (hf.ennreal_ofReal.comp (measurable_const.sub
        measurable_id))
    _ = _ := lintegral_reflect_translate hf.ennreal_ofReal z

private theorem circle_uniform (η : Mollifier) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖circleProfile η x‖ ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Plane) (9 / 8)).exists_bound_of_continuousOn
    (continuous_circleProfile η).continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ 9 / 8
  · exact (hB _ (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _)
  · have hz := scaled_circle_vanishes η (D := 1) (x := x) zero_lt_one
      (by linarith [lt_of_not_ge hx])
    simp only [rescale, one_pow, inv_one, one_smul, one_mul] at hz
    rw [hz, norm_zero]
    exact le_max_right _ _

private theorem periodize_le_of_small_support {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {f : Plane → ℝ} {R B : ℝ} (hR : R < 1 / 2) (hB : 0 ≤ B) (hf : ∀ x, f x ≤ B)
    (hfR : ∀ x, R < ‖x‖ → f x = 0) (x : Plane) : periodize l f x ≤ B := by
  classical
  have hℓ : 1 ≤ l.toReal := by exact_mod_cast ENNReal.toReal_mono hlt.ne hl
  let e := gaussLatticeDilation l (by norm_num : (0 : ℝ) < 2)
  have hsep {β γ : lattice l} (hne : β ≠ γ) : 1 ≤ ‖β.1 - γ.1‖ := by
    have he : 2 ≤ (ENNReal.ofReal 2 * l).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
      linarith
    have hab := he.trans (gauss_lattice_separated he (e.injective.ne hne))
    change (2 : ℝ) ≤ ‖(2 : ℝ) • β.1 - (2 : ℝ) • γ.1‖ at hab
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)] at hab
    linarith
  by_cases h : ∃ β : lattice l, ‖x - β.1‖ ≤ R
  · obtain ⟨β,hβ⟩ := h
    rw [periodize, tsum_eq_single β]
    · exact hf _
    · intro γ hγ
      have h := norm_add_le (β.1 - x) (x - γ.1)
      rw [sub_add_sub_cancel, norm_sub_rev β.1 x] at h
      exact hfR _ (by linarith [hsep hγ.symm])
  · have hz (β : lattice l) : f (x - β.1) = 0 := hfR _ (lt_of_not_ge (fun hh => h ⟨β,hh⟩))
    simpa only [periodize, hz, tsum_zero] using hB

/-- At every small cutoff the periodized multiplier is nonnegative, has the
cutoff-size supremum bound, and has mass at most the coupling. -/
public theorem multiplier_bounds (η : Mollifier) :
    ∃ u₀ K : ℝ, 0 < u₀ ∧ 0 ≤ K ∧
      ∀ {d v D : ℝ} {l : ℝ≥0∞}, WeakCoupling η u₀ d v → 0 < D → D ≤ 1 / 8 →
        1 ≤ l → l < ⊤ →
        let W := periodize l (referenceMultiplier η d v D)
        (∀ x, 0 ≤ W x ∧ W x ≤ K * referenceCoupling η d v / D^2) ∧
        ∀ x, (∫⁻ y in cell l, ENNReal.ofReal (W (x-y))) ≤ ENNReal.ofReal (referenceCoupling η d v) := by
  obtain ⟨u₀,hu₀,hid⟩ := Kernel.exists_coupling_identity η
  obtain ⟨B,hB,hcir⟩ := circle_uniform η
  have hA := resolvent_rescale_autocorr_nonneg η (d := 1) 0
  simp only [rescale, one_pow, inv_one, one_smul, one_mul] at hA
  let K := max B (4 * η.autocorr 0)
  refine ⟨u₀,K,hu₀,hB.trans (le_max_left _ _),?_⟩
  intro d v D l h hD hD₁ hl hlt
  have hl₀ := zero_lt_one.trans_le hl
  have hv := h.v_pos
  have hvu := Kernel.strength_le h
  have hv₀ := hvu.trans h.coupling_le
  have hu := h.coupling_pos
  unfold referenceMultiplier
  split_ifs with hsmall
  · have hdD : d ≤ D := by linarith [h.d_pos]
    obtain ⟨hweak, _⟩ := Kernel.coupling_at_radius h hdD (hD₁.trans (by norm_num))
      (fun he he₁ hp => hid hv hv₀ he he₁ hp)
    let uD := referenceCoupling η (d/D) v
    have huD : 0 < uD := hweak.coupling_pos
    have hKu := KPZ.one_le_gammaFactor h (hD₁.trans (by norm_num : (1:ℝ)/8 ≤ 1))
    have huDu : uD ≤ referenceCoupling η d v := by
      have he := (Kernel.coupling_at_radius h hdD (hD₁.trans (by norm_num))
        (fun he he₁ hp => hid hv hv₀ he he₁ hp)).2
      exact (le_mul_of_one_le_right huD.le hKu).trans_eq he
    let f := fun x => uD * rescale D (circleProfile η) x
    have hf₀ (x : Plane) : 0 ≤ f x := mul_nonneg huD.le (scaled_circle_nonneg η hD x)
    have hfR (x : Plane) (hx : 9*D/8 < ‖x‖) : f x = 0 := by
      simp only [f, scaled_circle_vanishes η hD hx, mul_zero]
    have hf : Continuous f := continuous_const.mul (continuous_const.mul
      ((continuous_circleProfile η).comp (continuous_const_smul D⁻¹)))
    refine ⟨fun x => ⟨tsum_nonneg fun _ => hf₀ _, ?_⟩, fun x => ?_⟩
    · apply periodize_le_of_small_support hl hlt (R := 9*D/8) (by linarith)
        (by positivity) ?_ hfR
      intro x
      calc
        f x ≤ uD * ((D^2)⁻¹ * B) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans (hcir _)) (by positivity)) huD.le
        _ ≤ referenceCoupling η d v * ((D^2)⁻¹ * K) := by
          gcongr
          exact le_max_left _ _
        _ = _ := by ring
    · rw [periodized_mass hl₀ hlt hf.measurable hf₀ hfR]
      simp only [f, ENNReal.ofReal_mul huD.le]
      rw [lintegral_const_mul _ (by exact (continuous_const.mul ((continuous_circleProfile η).comp
        (continuous_const_smul D⁻¹))).measurable.ennreal_ofReal), scaled_circle_mass η hD, mul_one]
      exact ENNReal.ofReal_le_ofReal huDu
  · have hdl : ENNReal.ofReal d ≤ l :=
      (ENNReal.ofReal_le_ofReal h.d_le_one).trans (by simpa using hl)
    have hD₂ : D < 2*d := lt_of_not_ge hsmall
    have hDd : D^2 ≤ 4*d^2 := by nlinarith [sq_le_sq₀ hD.le (mul_nonneg (by norm_num) h.d_pos.le) |>.mpr hD₂.le]
    refine ⟨fun x => ⟨(moments_periodized_pairPotential_bounds η h.d_pos hv.le hl₀ hdl x).1, ?_⟩,
      fun x => ?_⟩
    · have hds := h.d_pos
      calc
        _ ≤ v * rescale d η.autocorr 0 :=
          (moments_periodized_pairPotential_bounds η hds hv.le hl₀ hdl x).2
        _ = (η.autocorr 0 * v) / d^2 := by simp only [rescale, smul_zero]; ring
        _ ≤ (η.autocorr 0 * referenceCoupling η d v) / d^2 := by gcongr
        _ ≤ (η.autocorr 0 * referenceCoupling η d v) / (D^2 / 4) :=
          div_le_div_of_nonneg_left (mul_nonneg hA hu.le) (by positivity) (by linarith)
        _ = (4 * η.autocorr 0) * referenceCoupling η d v / D^2 := by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
    · have hf₀ (z : Plane) : 0 ≤ pairPotential η d v z :=
        mul_nonneg hv.le (resolvent_rescale_autocorr_nonneg η z)
      have hfR (z : Plane) (hz : d/4 < ‖z‖) : pairPotential η d v z = 0 := by
        simp only [pairPotential, resolvent_rescale_autocorr_vanishes η h.d_pos hz, mul_zero]
      have hf := (resolvent_continuous_rescale_autocorr η d)
      have hfm : Measurable (pairPotential η d v) := (continuous_const.mul hf).measurable
      rw [periodized_mass hl₀ hlt hfm hf₀ hfR]
      simp only [pairPotential, ENNReal.ofReal_mul hv.le]
      rw [lintegral_const_mul _ hf.measurable.ennreal_ofReal,
        resolvent_lintegral_rescale_autocorr η h.d_pos, mul_one]
      exact ENNReal.ofReal_le_ofReal hvu

end KPZ.Trial
