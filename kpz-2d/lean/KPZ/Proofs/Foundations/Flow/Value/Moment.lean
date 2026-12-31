module

public import KPZ.Statements.Foundations.Value
public import KPZ.Statements.Foundations.Interpolation
public import KPZ.Statements.Foundations.FlowMass
public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Foundations.Flow.Value.Centres
import KPZ.Proofs.Foundations.Flow.Value.MomentEstimates
import KPZ.Proofs.Foundations.Flow.Value.Path
import KPZ.Proofs.Foundations.Flow.Adapted.PathFunctionalMoments
import KPZ.Proofs.Foundations.Flow.Adapted.JointTime
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Common.Moments

/-!
# Moments under an independent initial law

The scalar even-power drift replaces the stochastic integral estimate in
the proof of Corollary 5.11. Uniform positive and inverse path-mass moments
bound the value before averaging the drift over the initial heights.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ}

private theorem fixed_initial_value_bound (h2 : FlowMass.Stmt) (h3 : FlowBasic.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    [IsProbabilityMeasure P] (hξ : IsRegularWhiteNoise l ξ P)
    {p : ℕ} (hp : 1 ≤ p) {S T : ℝ} (hT : 0 ≤ T) (hTS : T < S) (x : Plane) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ h : Height, IsPeriodic l h →
      eLpNorm (fun ω => valueAlong η d v ξ S t h x ω) p P ≤ ENNReal.ofReal B := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  obtain ⟨C, hC⟩ := pathFunctionalMoments η d v l hd hv hdl 0 p T (by exact_mod_cast hp) hT
  let B := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨B + B, add_nonneg hB hB, ?_⟩
  intro t ht h hh
  by_cases ht0 : t = 0
  · subst t
    have hz : (fun ω => valueAlong η d v ξ S 0 h x ω) = (0 : Ω → ℝ) := by
      funext ω
      have he : evolve η d v ξ 0 0 h ω = (h : Plane → ℝ) := by funext y; simp [evolve]
      have hflow : flow η d v ξ 0 0 h ω = h := by
        rw [flow, he]
        exact ContinuousMap.ext (congrFun (toHeight_of_continuous h.continuous))
      simp [valueAlong, hflow]
    rw [hz, eLpNorm_zero]
    exact zero_le
  have ht' := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  let μ := Value.endpointBridge S h x
  let hμ : IsProbabilityMeasure μ :=
    Value.endpointBridge_probability (hT.trans_lt hTS) hl hlt hh x
  let M := massAt η d v ξ t μ
  obtain ⟨_, hC₁, hC₂, _⟩ := (hC Ω P ξ hξ.toIsWhiteNoise 0 t le_rfl ht.1 ht.2).2 μ hμ
  have hEq : ∀ᵐ ω ∂P, M ω = Real.exp (valueAlong η d v ξ S t h x ω) := by
    filter_upwards [Value.weightedEndpoint (η := η) h2 hd hv hdl hlt hξ ht'
      (ht.2.trans_lt hTS) hh x, (h3 η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht.1).2.2.1]
      with ω hω hper
    let := Value.periodicMaximiser_probability (sub_pos.mpr (ht.2.trans_lt hTS)) hl hlt
      (hper h hh).1 x
    have hw := Value.measurable_valueWeight (η := η) hd hv hl hξ.toIsWhiteNoise t ω
    have hi := Value.endpointIntegral hw (fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le
      hω (f := fun _ => 1) measurable_const
    simpa [M, massAt] using hi
  let f (ω : Ω) : (ℝ × Height) × Ω := ((t, h), ω)
  have hf : Measurable f := measurable_const.prodMk measurable_id
  have hV' := (measurable_valueAt (η := η) hd hv hdl hξ.toIsWhiteNoise S x).comp hf
  have hV : Measurable (fun ω => valueAlong η d v ξ S t h x ω) := by
    change Measurable (fun ω => valueAlong η d v ξ S (max 0 t) h x ω) at hV'
    rwa [max_eq_right ht.1] at hV' 
  simp only [ENNReal.ofReal_natCast] at hC₁ hC₂
  have hsum : eLpNorm (fun ω => M ω + (M ω)⁻¹) p P ≤ ENNReal.ofReal (B + B) := by
    have htri := eLpNorm_add_le (f := M) (g := fun ω => (M ω)⁻¹)
      (μ := P) (by exact_mod_cast hp : (1 : ℝ≥0∞) ≤ p)
    simp only [Pi.add_def] at htri
    rw [ENNReal.ofReal_add hB hB]
    exact htri.trans (add_le_add (hC₁.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      (hC₂.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
  apply le_trans (eLpNorm_mono_ae hV.aestronglyMeasurable ?_) hsum
  filter_upwards [hEq] with ω hω
  have hpM : 0 < M ω := hω ▸ Real.exp_pos _
  have hb := KPZ.abs_log_le_add_inv hpM
  rw [hω, Real.log_exp] at hb
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (add_nonneg hpM.le (inv_nonneg.mpr hpM.le)), hω]
  exact hb

private theorem pairing_nonneg_value (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (m m' : Measure Plane) :
    0 ≤ pairing η d v l m m' := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  exact integral_nonneg fun y => integral_nonneg fun z =>
    (moments_periodized_pairPotential_bounds η hd hv hl hdl (y - z)).1

private theorem value_power_identity (h1 : Interpolation.Stmt) (h2 : FlowMass.Stmt)
    (h3 : FlowBasic.Stmt) (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    [IsProbabilityMeasure P] (hξ : IsRegularWhiteNoise l ξ P)
    {h : Height} (hh : IsPeriodic l h) (x : Plane) {S t : ℝ} (ht : 0 ≤ t) (htS : t < S)
    {p : ℕ} (hp : 0 < p) :
    let Y := fun r ω => valueAlong η d v ξ S r h x ω
    let E := fun r ω =>
      let m := maximiser (S - r) (flow η d v ξ 0 r h ω) x
      pairing η d v l m m
    let D := fun r ω => ((p.descFactorial 2 : ℝ) / 2) * Y r ω ^ (p - 2) * E r ω -
      ((p : ℝ) / 2) * Y r ω ^ (p - 1) * E r ω
    ∫ ω, Y t ω ^ p ∂P = ∫ r in (0 : ℝ)..t, ∫ ω, D r ω ∂P := by
  have hG : ContDiff ℝ 3 (fun z : Fin 1 → ℝ => z 0 ^ p) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).contDiff).pow p
  have hI := (valueDriftCentres_of h1 h2 h3) η d v l hd hv hdl hlt Ω P ξ hξ h hh
    1 (fun _ => x) S t ht htS (fun z => z 0 ^ p) hG (Value.powTestGrowth p)
  dsimp only
  have h := hI.2.2
  simp only [Pi.zero_apply, zero_pow hp.ne', zero_add] at h
  convert h using 1
  apply intervalIntegral.integral_congr
  intro r _
  apply integral_congr_ae
  exact ae_of_all _ fun ω => (Value.powerDrift p _ _).symm

private theorem drift_integrable_of_sections {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {D : ℝ × A → ℝ} (hD : Measurable D)
    {t L : ℝ}
    (hsec : ∀ r ∈ Ioc 0 t, Integrable (fun z => D (r, z)) μ ∧ ∫ z, ‖D (r, z)‖ ∂μ ≤ L) :
    Integrable D ((volume.restrict (Ioc 0 t)).prod μ) := by
  let τ := (volume : Measure ℝ).restrict (Ioc 0 t)
  have ht : ∀ᵐ r ∂τ, r ∈ Ioc 0 t := ae_restrict_mem measurableSet_Ioc
  apply (integrable_prod_iff hD.aestronglyMeasurable).2
  refine ⟨ht.mono (fun r hr => (hsec r hr).1), ?_⟩
  apply (integrable_const L).mono' (hD.norm.stronglyMeasurable.integral_prod_right'
    (ν := μ)).aestronglyMeasurable
  filter_upwards [ht] with r hr
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (hsec r hr).2

private theorem measurable_section {A : Type*} [MeasurableSpace A] {f : ℝ → A → ℝ}
    (hf : Measurable (Function.uncurry f)) (r : ℝ) : Measurable (f r) :=
  hf.comp (f := Prod.mk r) measurable_prodMk_left

/-- Average the even-power drift over the independent law of the initial height. -/
public theorem valueMoment_of (h1 : Interpolation.Stmt) (h2 : FlowMass.Stmt)
    (h3 : FlowBasic.Stmt) : ValueMoment.Stmt := by
  classical
  intro q hq
  let p := 2 * q
  have hp : 2 ≤ p := by dsimp [p]; omega
  have hp0 : p ≠ 0 := by omega
  let a : ℝ := (p.descFactorial 2 : ℝ) / 2
  let b : ℝ := (p : ℝ) / 2
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  refine ⟨(2 * a) ^ q + (2 * b) ^ p, ?_⟩
  intro η d v l hd hv hdl hlt Ω _ P _ ξ hξ ν hν hh x S T K hT hTS hK
  dsimp only
  intro hEnergy
  let := hν
  let μ : Measure (Height × Ω) := ν.prod P
  let Y (r : ℝ) (z : Height × Ω) := valueAlong η d v ξ S (max 0 r) z.1 x z.2
  let E (r : ℝ) (z : Height × Ω) :=
    let m := maximiser (S - max 0 r) (flow η d v ξ 0 (max 0 r) z.1 z.2) x
    pairing η d v l m m
  let D (r : ℝ) (z : Height × Ω) := a * Y r z ^ (p - 2) * E r z - b * Y r z ^ (p - 1) * E r z
  let J (z : ℝ × (Height × Ω)) : (ℝ × Height) × Ω := ((z.1, z.2.1), z.2.2)
  have hJ : Measurable J := (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  have hY : Measurable (fun z : ℝ × (Height × Ω) => Y z.1 z.2) :=
    (measurable_valueAt (η := η) hd hv hdl hξ.toIsWhiteNoise S x).comp (f := J) hJ
  have hE : Measurable (fun z : ℝ × (Height × Ω) => E z.1 z.2) :=
    (measurable_energyAt (η := η) hd hv hdl hξ.toIsWhiteNoise S x x).comp (f := J) hJ
  have hD : Measurable (fun z : ℝ × (Height × Ω) => D z.1 z.2) :=
    (((hY.pow_const (p - 2)).const_mul a).mul hE).sub (((hY.pow_const (p - 1)).const_mul b).mul hE)
  have hYt (t : ℝ) : Measurable (Y t) := measurable_section (f := Y) hY t
  have hEt (t : ℝ) : Measurable (E t) := measurable_section (f := E) hE t
  have hEnn (r : ℝ) (z : Height × Ω) : 0 ≤ E r z := pairing_nonneg_value (η := η) hd hv hdl _ _
  have hELp (r : ℝ) (hr : r ∈ Icc 0 T) : eLpNorm (E r) p μ ≤ ENNReal.ofReal K := by
    have hpR : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp0
    apply (ENNReal.rpow_le_rpow_iff hpR).mp
    simp only [ENNReal.rpow_natCast]
    rw [← KPZ.lintegral_norm_pow_eq_eLpNorm (hEt r).aestronglyMeasurable hp0,
      ← ENNReal.ofReal_pow hK]
    rw [lintegral_prod _ (((hEt r).norm.pow_const p).ennreal_ofReal).aemeasurable]
    simp_rw [Real.norm_of_nonneg (hEnn r _)]
    simpa only [E, max_eq_right hr.1, p] using hEnergy r hr
  obtain ⟨B, hB, hBound⟩ := fixed_initial_value_bound (η := η) h2 h3 hd hv hdl hlt hξ
    (show 1 ≤ p by omega) hT hTS x
  have hYLp (r : ℝ) (hr : r ∈ Icc 0 T) : eLpNorm (Y r) p μ ≤ ENNReal.ofReal B := by
    apply KPZ.product_moment_bound (hYt r) hp0
    filter_upwards [hh] with h hh'
    simpa only [Y, max_eq_right hr.1] using hBound r hr h hh'
  let L (r : ℝ) := (eLpNorm (Y r) p μ).toReal
  let F := L '' Icc 0 T
  have hF : BddAbove F := ⟨B, by
    rintro z ⟨r, hr, rfl⟩
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hYLp r hr)).trans_eq (ENNReal.toReal_ofReal hB)⟩
  let M := sSup F
  have hL (r : ℝ) (hr : r ∈ Icc 0 T) : L r ≤ M := le_csSup hF ⟨r, hr, rfl⟩
  have hM : 0 ≤ M := ENNReal.toReal_nonneg.trans (hL 0 ⟨le_rfl, hT⟩)
  have hYsup (r : ℝ) (hr : r ∈ Icc 0 T) : eLpNorm (Y r) p μ ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal ((hYLp r hr).trans_lt ENNReal.ofReal_lt_top).ne]
    exact ENNReal.ofReal_le_ofReal (hL r hr)
  have hMoment (r : ℝ) (hr : r ∈ Icc 0 T) : Integrable (fun z => Y r z ^ p) μ ∧
      ∫ z, Y r z ^ p ∂μ = (L r) ^ p := by
    have hh : MemLp (Y r) p μ := memLp_iff.mpr ((hYLp r hr).trans_lt ENNReal.ofReal_lt_top)
    have hEven : Even p := even_two_mul q
    have hPow (z) : ‖Y r z‖ ^ p = Y r z ^ p := by rw [Real.norm_eq_abs, hEven.pow_abs]
    have hi := hh.integrable_norm_pow hp0
    simp_rw [hPow] at hi
    refine ⟨hi, ?_⟩
    have he := KPZ.lintegral_norm_pow_eq_eLpNorm (hYt r).aestronglyMeasurable hp0 (μ := μ)
    simp_rw [hPow, ← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun z => hEven.pow_nonneg _)] at he
    simpa only [L, ENNReal.toReal_ofReal (integral_nonneg fun _ => hEven.pow_nonneg _),
      ENNReal.toReal_pow] using congrArg ENNReal.toReal he
  let W := a * M ^ (p - 2) * K + b * M ^ (p - 1) * K
  have hW : 0 ≤ W := by positivity
  have hSections (r : ℝ) (hr : r ∈ Icc 0 T) :
      Integrable (D r) μ ∧ ∫ z, ‖D r z‖ ∂μ ≤ W := by
    have h₂ := Value.valueMoment_holder (hYt r).aestronglyMeasurable (hEt r).aestronglyMeasurable
      (hEnn r) (show p - 2 < p by omega) hM hK (hYsup r hr) (hELp r hr)
    have h₁ := Value.valueMoment_holder (hYt r).aestronglyMeasurable (hEt r).aestronglyMeasurable
      (hEnn r) (show p - 1 < p by omega) hM hK (hYsup r hr) (hELp r hr)
    let U (z : Height × Ω) := a * (|Y r z| ^ (p - 2) * E r z) +
      b * (|Y r z| ^ (p - 1) * E r z)
    have hu : Integrable U μ := (h₂.1.const_mul a).add (h₁.1.const_mul b)
    have hbnd (z) : ‖D r z‖ ≤ U z := by
      refine (norm_sub_le _ _).trans_eq ?_
      simp only [U, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ha,
        abs_of_nonneg hb, abs_of_nonneg (hEnn r z), mul_assoc]
    have hDt : Integrable (D r) μ := hu.mono' (hD.comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ hbnd)
    refine ⟨hDt, (integral_mono hDt.norm hu hbnd).trans ?_⟩
    rw [show (∫ z, U z ∂μ) = a * (∫ z, |Y r z| ^ (p - 2) * E r z ∂μ) +
        b * (∫ z, |Y r z| ^ (p - 1) * E r z ∂μ) by
      rw [show U = _ from rfl, integral_add (h₂.1.const_mul a) (h₁.1.const_mul b)]
      simp only [integral_const_mul]]
    simpa only [W, mul_assoc] using
      add_le_add (mul_le_mul_of_nonneg_left h₂.2 ha) (mul_le_mul_of_nonneg_left h₁.2 hb)
  have hDiff (t : ℝ) (ht : t ∈ Icc 0 T) :
      L t ^ p = ∫ r in (0 : ℝ)..t, ∫ z, D r z ∂μ := by
    let τ := (volume : Measure ℝ).restrict (Ioc 0 t)
    have hInt : Integrable (fun z : ℝ × (Height × Ω) => D z.1 z.2) (τ.prod μ) :=
      drift_integrable_of_sections hD fun r hr => hSections r ⟨hr.1.le, hr.2.trans ht.2⟩
    rw [← (hMoment t ht).2, integral_prod _ (hMoment t ht).1,
      intervalIntegral.integral_of_le ht.1]
    trans ∫ h, ∫ r, ∫ ω, D r (h, ω) ∂P ∂τ ∂ν
    · apply integral_congr_ae
      filter_upwards [hh] with h hh'
      rw [← intervalIntegral.integral_of_le ht.1]
      have hI := value_power_identity (η := η) h1 h2 h3 hd hv hdl hlt hξ hh' x
        ht.1 (ht.2.trans_lt hTS) (Nat.pos_of_ne_zero hp0)
      simp only [Y, max_eq_right ht.1]
      rw [hI]
      apply intervalIntegral.integral_congr
      intro r hr
      have hr0 : 0 ≤ r := (show r ∈ Icc 0 t from uIcc_of_le ht.1 ▸ hr).1
      simp only [D, Y, E, a, b, max_eq_right hr0]
    · rw [← Value.integral_triple_swap hInt]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      exact (integral_prod _ (hSections r ⟨hr.1.le, hr.2.trans ht.2⟩).1).symm
  have hU (t : ℝ) (ht : t ∈ Icc 0 T) : L t ^ p ≤ T * W := by
    rw [hDiff t ht, intervalIntegral.integral_of_le ht.1]
    let τ := (volume : Measure ℝ).restrict (Ioc 0 t)
    have hInt : Integrable (fun z : ℝ × (Height × Ω) => D z.1 z.2) (τ.prod μ) :=
      drift_integrable_of_sections hD fun r hr => hSections r ⟨hr.1.le, hr.2.trans ht.2⟩
    calc
      _ ≤ ∫ _ : ℝ, W ∂τ := by
        apply integral_mono_ae hInt.integral_prod_left (integrable_const W)
        filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 t) measurableSet_Ioc] with r hr
        exact (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans
          (hSections r ⟨hr.1.le, hr.2.trans ht.2⟩).2)
      _ = t * W := by simp [τ, ht.1]
      _ ≤ _ := mul_le_mul_of_nonneg_right ht.2 hW
  have hMax : M ^ p ≤ T * W := by
    have hTP : 0 ≤ T * W := mul_nonneg hT hW
    have hroot : M ≤ (T * W) ^ ((p : ℝ)⁻¹) := by
      have hF0 : F.Nonempty := ⟨L 0, ⟨0, ⟨le_rfl, hT⟩, rfl⟩⟩
      apply csSup_le hF0
      rintro _ ⟨t, ht, rfl⟩
      have hL0 : 0 ≤ L t := ENNReal.toReal_nonneg
      calc
        _ = ((L t) ^ p) ^ ((p : ℝ)⁻¹) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL0, mul_inv_cancel₀ (by exact_mod_cast hp0),
            Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hL0 _) (hU t ht) (by positivity)
    calc
      _ ≤ ((T * W) ^ ((p : ℝ)⁻¹)) ^ p := pow_le_pow_left₀ hM hroot _
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hTP, inv_mul_cancel₀ (by exact_mod_cast hp0),
          Real.rpow_one]
  have hFinal := Value.close_valueMoment hq ha hb (mul_nonneg hK hT) hM
    (show M ^ (2 * q) ≤ a * (K * T) * M ^ (2 * q - 2) + b * (K * T) * M ^ (2 * q - 1) by
      convert hMax using 1
      dsimp [W, p]
      ring)
  intro t ht
  change (∫⁻ h, ∫⁻ ω, ENNReal.ofReal (valueAlong η d v ξ S t h x ω ^ p) ∂P ∂ν) ≤ _
  simp_rw [← show ∀ h ω, Y t (h, ω) = valueAlong η d v ξ S t h x ω by simp [Y, max_eq_right ht.1]]
  rw [← lintegral_prod _ ((hYt t).pow_const p).ennreal_ofReal.aemeasurable,
    ← ofReal_integral_eq_lintegral_ofReal (hMoment t ht).1 (ae_of_all _ fun _ => (even_two_mul q).pow_nonneg _),
    (hMoment t ht).2]
  apply ENNReal.ofReal_le_ofReal
  have hLt : 0 ≤ L t := ENNReal.toReal_nonneg
  exact ((pow_le_pow_left₀ hLt (hL t ht) p).trans hFinal).trans (by
    dsimp [p]
    nlinarith only [mul_nonneg (pow_nonneg (by positivity : 0 ≤ 2 * a) q)
      (pow_nonneg (mul_nonneg hK hT) (2 * q)),
      mul_nonneg (pow_nonneg (by positivity : 0 ≤ 2 * b) (2 * q))
        (pow_nonneg (mul_nonneg hK hT) q)])

end KPZ.Foundations
