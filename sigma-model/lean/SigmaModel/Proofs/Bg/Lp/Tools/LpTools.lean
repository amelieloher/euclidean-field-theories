module

public import SigmaModel.Statements.Bg.Lp.LpTools
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Proof of `LpTools.Stmt`

Interpolation and duality are used at L4783–L4785, L4923–L4926 and L5102–L5107.
The tested divergence estimate is used at L3597–L3602 and L5228–L5236.
The finite Hölder and kernel estimates support L4776–L4782 and L5324–L5345.



-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace SigmaModel.Bg.LpTools

private theorem holderProduct : HolderProduct := by
  intro Ω ι _ μ s p r f hr hp hsum hf
  have hm : AEStronglyMeasurable (fun ω => ∏ i ∈ s, f i ω) μ :=
    Finset.aestronglyMeasurable_fun_prod s fun i hi => (hf i hi).aestronglyMeasurable
  have key : eLpNorm (fun ω => ∏ i ∈ s, f i ω) (ENNReal.ofReal r) μ ≤
      ∏ i ∈ s, eLpNorm (f i) (ENNReal.ofReal (p i)) μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hr) ENNReal.ofReal_ne_top hm,
      ENNReal.toReal_ofReal hr.le]
    have h1 : ∀ ω, ‖∏ i ∈ s, f i ω‖ₑ ^ r = ∏ i ∈ s, (‖f i ω‖ₑ ^ p i) ^ (r / p i) := by
      intro ω
      rw [show ‖∏ i ∈ s, f i ω‖ₑ = ∏ i ∈ s, ‖f i ω‖ₑ by simp [enorm, nnnorm_prod],
        ← ENNReal.prod_rpow_of_nonneg hr.le]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ (hp i hi).ne']
    simp_rw [h1]
    have h2 := ENNReal.lintegral_prod_norm_pow_le (μ := μ) s (f := fun i ω => ‖f i ω‖ₑ ^ p i)
      (fun i hi => (hf i hi).aestronglyMeasurable.enorm.pow_const _) (p := fun i => r / p i)
      (by simp_rw [div_eq_mul_inv]; rw [← Finset.mul_sum, hsum, mul_inv_cancel₀ hr.ne'])
      (fun i hi => (div_pos hr (hp i hi)).le)
    refine (ENNReal.rpow_le_rpow h2 (by positivity)).trans_eq ?_
    rw [← ENNReal.prod_rpow_of_nonneg (by positivity)]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp i hi) ENNReal.ofReal_ne_top
      (hf i hi).aestronglyMeasurable, ENNReal.toReal_ofReal (hp i hi).le, ← ENNReal.rpow_mul]
    congr 1
    field_simp
  have hfin : ∏ i ∈ s, eLpNorm (f i) (ENNReal.ofReal (p i)) μ ≠ ∞ :=
    ENNReal.prod_ne_top fun i hi => (hf i hi).eLpNorm_ne_top
  refine ⟨key.trans_lt hfin.lt_top, ?_⟩
  simp only [← toReal_eLpNorm]
  rw [← ENNReal.toReal_prod]
  exact ENNReal.toReal_mono hfin key

private theorem kernelJensen : KernelJensen := by
  intro X Y E _ _ _ _ μ κ _ p f hp hf
  have hp0 : 0 < p := by linarith
  have hκ : AEMeasurable κ μ := κ.measurable.aemeasurable
  obtain ⟨g, hg, hfg⟩ := hf.aestronglyMeasurable
  have hae : ∀ᵐ x ∂μ, f =ᵐ[κ x] g := Measure.ae_ae_of_ae_comp hfg
  have hcongr : (fun x => ∫ y, f y ∂κ x) =ᵐ[μ] fun x => ∫ y, g y ∂κ x := by
    filter_upwards [hae] with x hx using integral_congr_ae hx
  have hgL : MemLp g (ENNReal.ofReal p) (μ.bind κ) := (memLp_congr_ae hfg).1 hf
  have hpne : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  have hlin : ∫⁻ x, ∫⁻ y, ‖g y‖ₑ ^ p ∂κ x ∂μ = ∫⁻ y, ‖g y‖ₑ ^ p ∂(μ.bind κ) :=
    (Measure.lintegral_bind hκ (hg.enorm.pow_const p).aemeasurable).symm
  have hfinG : ∫⁻ y, ‖g y‖ₑ ^ p ∂(μ.bind κ) < ∞ := by
    have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hpne ENNReal.ofReal_ne_top hgL
    simpa [ENNReal.toReal_ofReal hp0.le] using this
  have hmeasI : AEStronglyMeasurable (fun x => ∫ y, g y ∂κ x) μ :=
    (hg.integral_kernel (κ := κ)).aestronglyMeasurable
  have hpt : ∀ x, ‖∫ y, g y ∂κ x‖ₑ ^ p ≤ ∫⁻ y, ‖g y‖ₑ ^ p ∂κ x := by
    intro x
    have h1 : ‖∫ y, g y ∂κ x‖ₑ ≤ eLpNorm g (ENNReal.ofReal p) (κ x) := by
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      rw [← eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable]
      exact eLpNorm_le_eLpNorm_of_exponent_le (by simpa using hp)
    refine (ENNReal.rpow_le_rpow h1 hp0.le).trans_eq ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpne ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne',
      ENNReal.rpow_one]
  have key : eLpNorm (fun x => ∫ y, f y ∂κ x) (ENNReal.ofReal p) μ ≤
      eLpNorm f (ENNReal.ofReal p) (μ.bind κ) := by
    rw [eLpNorm_congr_ae hcongr, eLpNorm_congr_ae hfg,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hpne ENNReal.ofReal_ne_top hmeasI,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hpne ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, ← hlin]
    exact ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
  refine ⟨?_, key.trans_lt hf, ENNReal.toReal_mono hf.ne key⟩
  have hfinx : ∀ᵐ x ∂μ, ∫⁻ y, ‖g y‖ₑ ^ p ∂κ x < ∞ :=
    ae_lt_top' (Measurable.lintegral_kernel (hg.enorm.pow_const p)).aemeasurable
      (hlin.trans_lt hfinG).ne
  filter_upwards [hae, hfinx] with x hx hfx
  refine (memLp_congr_ae hx).2 ?_
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal hpne ENNReal.ofReal_ne_top
    hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfx.ne


/-- Binary Hölder in real norms for finite positive exponents. -/
theorem memLp_mul_and_lpNorm_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p q r : ℝ} {f g : Ω → ℝ} (hr : 0 < r) (hp : 0 < p) (hq : 0 < q)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (hf : MemLp f (ENNReal.ofReal p) μ)
    (hg : MemLp g (ENNReal.ofReal q) μ) :
    MemLp (fun x => f x * g x) (ENNReal.ofReal r) μ ∧
      lpNorm (fun x => f x * g x) (ENNReal.ofReal r) μ ≤
        lpNorm f (ENNReal.ofReal p) μ * lpNorm g (ENNReal.ofReal q) μ := by
  classical
  have hpos : ∀ i : Fin 2, 0 < (![p, q] : Fin 2 → ℝ) i := by
    simpa [Fin.forall_fin_two] using And.intro hp hq
  have hmem : ∀ i : Fin 2, MemLp (![f, g] i) (ENNReal.ofReal (![p, q] i)) μ := by
    simpa [Fin.forall_fin_two] using And.intro hf hg
  simpa [Fin.prod_univ_two] using
    holderProduct Ω (Fin 2) μ Finset.univ ![p, q] r ![f, g] hr
      (fun i _ => hpos i) (by simpa [Fin.sum_univ_two] using hpqr) (fun i _ => hmem i)


private theorem lpNorm_power {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} {p q t : ℝ} (hq : 0 < q) (ht : 0 < t)
    (hqt : q * t = p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    MemLp (fun x => ‖f x‖ ^ t) (ENNReal.ofReal q) μ ∧
      lpNorm (fun x => ‖f x‖ ^ t) (ENNReal.ofReal q) μ =
        lpNorm f (ENNReal.ofReal p) μ ^ t := by
  have he : eLpNorm (fun x => ‖f x‖ ^ t) (ENNReal.ofReal q) μ =
      eLpNorm f (ENNReal.ofReal p) μ ^ t := by
    rw [eLpNorm_norm_rpow f hf.aestronglyMeasurable ht, ← ENNReal.ofReal_mul hq.le, hqt]
  have hm : MemLp (fun x => ‖f x‖ ^ t) (ENNReal.ofReal q) μ := by
    rw [memLp_iff, he]
    exact ENNReal.rpow_lt_top_of_nonneg ht.le hf.eLpNorm_ne_top
  exact ⟨hm, by simp only [← toReal_eLpNorm, he, ENNReal.toReal_rpow]⟩


private theorem interpolation : Interpolation := by
  intro Ω E _ _ μ f r p s θ hr hrp hps hθ hθ' hEq hf hs
  by_cases h0 : θ = 0
  · subst θ
    have h : p = s := inv_injective (by simpa [div_eq_mul_inv] using hEq)
    subst p
    exact ⟨hs, by simp⟩
  by_cases h1 : θ = 1
  · subst θ
    have h : p = r := inv_injective (by simpa [div_eq_mul_inv] using hEq)
    subst p
    exact ⟨hf, by simp⟩
  have hθ0 : 0 < θ := lt_of_le_of_ne hθ (Ne.symm h0)
  have hθ1 : 0 < 1 - θ := sub_pos.mpr (lt_of_le_of_ne hθ' h1)
  have hr0 : 0 < r := by linarith
  have hp0 : 0 < p := hr0.trans_le hrp
  have hs0 : 0 < s := hp0.trans_le hps
  obtain ⟨hmr, hnr⟩ := lpNorm_power (div_pos hr0 hθ0) hθ0 (div_mul_cancel₀ _ h0) hf
  obtain ⟨hms, hns⟩ := lpNorm_power (q := s / (1 - θ)) (div_pos hs0 hθ1)
    hθ1 (div_mul_cancel₀ _ hθ1.ne') hs
  have hrecip : (r / θ)⁻¹ + (s / (1 - θ))⁻¹ = p⁻¹ := by
    rw [inv_div, inv_div, hEq]
  have h := memLp_mul_and_lpNorm_le hp0 (div_pos hr0 hθ0) (div_pos hs0 hθ1) hrecip hmr hms
  have hnorm : (fun x => ‖f x‖ ^ θ * ‖f x‖ ^ (1 - θ)) = (fun x => ‖f x‖) := by
    funext x
    rw [← Real.rpow_add_of_nonneg (norm_nonneg _) hθ hθ1.le, add_sub_cancel,
      Real.rpow_one]
  rw [hnorm, hnr, hns, lpNorm_norm hf.aestronglyMeasurable] at h
  refine ⟨h.1.of_le hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_), h.2⟩
  simp


private theorem squareMinkowski : SquareMinkowski := by
  intro Ω ι E _ _ _ μ p f hp hf
  have hq : 1 ≤ p / 2 := by linarith
  have hq0 : 0 < p / 2 := by linarith
  have hp0 : 0 < p := by linarith
  let g : ι → Ω → ℝ := fun i x => ‖f i x‖ ^ 2
  have hg (i : ι) : MemLp (g i) (ENNReal.ofReal (p / 2)) μ ∧
      lpNorm (g i) (ENNReal.ofReal (p / 2)) μ = lpNorm (f i) (ENNReal.ofReal p) μ ^ 2 := by
    simpa [Real.rpow_natCast] using lpNorm_power hq0 (by norm_num : (0 : ℝ) < 2)
      (by ring : p / 2 * 2 = p) (hf i)
  have hm := memLp_finsetSum Finset.univ (fun i _ => (hg i).1)
  have hs := lpNorm_sum_le (s := Finset.univ) (fun i _ => (hg i).1)
    (by simpa using hq)
  simp_rw [(hg _).2] at hs
  have hlength : (fun x => ‖∑ i, g i x‖ ^ (1 / 2 : ℝ)) =
      (fun x => Real.sqrt (∑ i, ‖f i x‖ ^ 2)) := by
    funext x
    rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs]
    exact congrArg Real.sqrt (abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg ‖f i x‖))
  have h := lpNorm_power hp0 (by norm_num : (0 : ℝ) < 1 / 2) (by ring) hm
  rw [hlength, ← Real.sqrt_eq_rpow] at h
  refine ⟨h.1, ?_⟩
  rw [h.2, Real.sq_sqrt lpNorm_nonneg]
  rw [← show (∑ i, g i) = (fun x => ∑ i, g i x) by
    funext x
    exact Finset.sum_apply x Finset.univ g]
  exact hs


private theorem integral_le_lpNorm_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 1 μ) : (∫ x, f x ∂μ) ≤ lpNorm f 1 μ := by
  rw [lpNorm_one_eq_integral_norm hf.aestronglyMeasurable]
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using
    norm_integral_le_integral_norm f)

private theorem moment_eq_lpNorm_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    (∫ x, |f x| ^ p ∂μ) = lpNorm f (ENNReal.ofReal p) μ ^ p := by
  obtain ⟨hm, he⟩ := lpNorm_power (q := 1) zero_lt_one hp (one_mul p) hf
  rw [ENNReal.ofReal_one,
    lpNorm_one_eq_integral_norm (by simpa using hm.aestronglyMeasurable)] at he
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using he

private theorem integral_mul_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p q : ℝ} {f g : Ω → ℝ} (hp : 0 < p) (hq : 0 < q) (h : p⁻¹ + q⁻¹ = 1)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    Integrable (fun x => f x * g x) μ ∧
      (∫ x, f x * g x ∂μ) ≤ lpNorm f (ENNReal.ofReal p) μ * lpNorm g (ENNReal.ofReal q) μ := by
  have ⟨hm, hb⟩ := memLp_mul_and_lpNorm_le zero_lt_one hp hq (by simpa using h) hf hg
  rw [ENNReal.ofReal_one] at hm hb
  exact ⟨memLp_one_iff_integrable.mp hm, (integral_le_lpNorm_one hm).trans hb⟩

private theorem positiveDuality : PositiveDuality := by
  intro Ω _ μ p f hp hfm hfn hf
  let q := p / (p - 1)
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hq : 0 < q := div_pos hp0 hp1
  have hqmul : q * (p - 1) = p := div_mul_cancel₀ _ hp1.ne'
  have hqp : q⁻¹ + p⁻¹ = 1 := by
    dsimp [q]
    rw [inv_div, ← one_div p, ← add_div, sub_add_cancel, div_self hp0.ne']
  refine ⟨fun w hw _ hwn => ?_, ?_⟩
  · obtain ⟨hi, hb⟩ := integral_mul_le hq hp0 hqp hw hf
    exact ⟨hi, hb.trans (by simpa using mul_le_mul_of_nonneg_right hwn lpNorm_nonneg)⟩
  let N := lpNorm f (ENNReal.ofReal p) μ
  by_cases hN : N = 0
  · exact ⟨0, measurable_const, fun _ => le_rfl, by simp, by simp, by simpa using hN.symm⟩
  have hn : 0 < N := lt_of_le_of_ne lpNorm_nonneg (Ne.symm hN)
  let c := (N ^ (p - 1))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.rpow_pos_of_pos hn _)
  let w : Ω → ℝ := c • fun x => ‖f x‖ ^ (p - 1)
  obtain ⟨hw, hnorm⟩ := lpNorm_power hq hp1 hqmul hf
  have hpow (x : ℝ) (hx : 0 ≤ x) : x ^ (p - 1) * x = x ^ p := by
    calc
      x ^ (p - 1) * x = x ^ (p - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add_of_nonneg hx hp1.le zero_le_one, sub_add_cancel]
  refine ⟨w, measurable_const.smul (hfm.norm.pow_const _), fun x => ?_, hw.const_smul c, ?_, ?_⟩
  · exact mul_nonneg hc.le (Real.rpow_nonneg (norm_nonneg _) _)
  · rw [show w = c • (fun x => ‖f x‖ ^ (p - 1)) by rfl, lpNorm_const_smul, hnorm]
    change |c| * N ^ (p - 1) ≤ 1
    rw [abs_of_pos hc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hn _).ne']
  · calc
      _ = ∫ x, c * (|f x| ^ p) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hfn] with x hx
        change (c * ‖f x‖ ^ (p - 1)) * f x = c * (|f x| ^ p)
        rw [Real.norm_eq_abs, abs_of_nonneg hx, mul_assoc, hpow _ hx]
      _ = N := by
        rw [integral_const_mul, moment_eq_lpNorm_rpow hp0 hf]
        change c * N ^ p = N
        rw [← hpow N hn.le, ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hn _).ne',
          one_mul]


private theorem divergence_pair {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} {f u v : Ω → ℝ} (hp : 2 ≤ p) (hf : MemLp f (ENNReal.ofReal p) μ)
    (hu : MemLp u (ENNReal.ofReal p) μ) (hv : MemLp v (ENNReal.ofReal p) μ) :
    (∫ x, |f x| ^ (p - 2) * (u x * v x) ∂μ) ≤
      lpNorm f (ENNReal.ofReal p) μ ^ (p - 2) *
        (lpNorm u (ENNReal.ofReal p) μ * lpNorm v (ENNReal.ofReal p) μ) := by
  have hp0 : 0 < p := by linarith
  have hhalf : 0 < p / 2 := by linarith
  have hrecip : p⁻¹ + p⁻¹ = (p / 2)⁻¹ := by rw [inv_div, ← two_mul, div_eq_mul_inv]
  obtain ⟨hm, hb⟩ := memLp_mul_and_lpNorm_le hhalf hp0 hp0 hrecip hu hv
  by_cases h2 : p = 2
  · subst p
    norm_num at hm hb ⊢
    exact (integral_le_lpNorm_one hm).trans hb
  have ht : 0 < p - 2 := sub_pos.mpr (lt_of_le_of_ne hp (Ne.symm h2))
  let q := p / (p - 2)
  have hq : 0 < q := div_pos hp0 ht
  have hqrecip : q⁻¹ + (p / 2)⁻¹ = 1 := by
    dsimp [q]
    rw [inv_div, inv_div, ← add_div, sub_add_cancel, div_self hp0.ne']
  obtain ⟨hw, hn⟩ := lpNorm_power hq ht (div_mul_cancel₀ _ ht.ne') hf
  have hi := (integral_mul_le hq hhalf hqrecip hw hm).2
  rw [hn] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg lpNorm_nonneg _))


private theorem divergence_error {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} {f e : Ω → ℝ} (hp : 2 ≤ p) (hf : MemLp f (ENNReal.ofReal p) μ)
    (he : MemLp e (ENNReal.ofReal p) μ) :
    (∫ x, (f x * |f x| ^ (p - 2)) * e x ∂μ) ≤
      lpNorm f (ENNReal.ofReal p) μ ^ (p - 1) * lpNorm e (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have ht : 0 < p - 1 := by linarith
  let q := p / (p - 1)
  have hq : 0 < q := div_pos hp0 ht
  have hqrecip : q⁻¹ + p⁻¹ = 1 := by
    dsimp [q]
    rw [inv_div, ← one_div p, ← add_div, sub_add_cancel, div_self hp0.ne']
  let w := fun x => f x * ‖f x‖ ^ (p - 2)
  let v := fun x => ‖f x‖ ^ (p - 1)
  have hw : AEStronglyMeasurable w μ :=
    hf.aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hnorm (x : Ω) : ‖w x‖ = ‖v x‖ := by
    have hx : 0 ≤ ‖f x‖ := norm_nonneg _
    change ‖f x * ‖f x‖ ^ (p - 2)‖ = ‖‖f x‖ ^ (p - 1)‖
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx _)]
    calc
      ‖f x‖ * ‖f x‖ ^ (p - 2) = ‖f x‖ ^ (1 : ℝ) * ‖f x‖ ^ (p - 2) := by
        rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add_of_nonneg hx zero_le_one (sub_nonneg.mpr hp)]
        congr 1
        ring
  obtain ⟨hv, hn⟩ := lpNorm_power hq ht (div_mul_cancel₀ _ ht.ne') hf
  have hnorm' : eLpNorm w (ENNReal.ofReal q) μ = eLpNorm v (ENNReal.ofReal q) μ :=
    eLpNorm_congr_norm_ae hw hv.aestronglyMeasurable (Filter.Eventually.of_forall hnorm)
  have hm : MemLp w (ENNReal.ofReal q) μ := hnorm'.trans_lt hv.eLpNorm_lt_top
  have hnorm'' : lpNorm w (ENNReal.ofReal q) μ = lpNorm v (ENNReal.ofReal q) μ := by
    simp only [← toReal_eLpNorm, hnorm']
  have h := (integral_mul_le hq hp0 hqrecip hm he).2
  rw [hnorm'', show lpNorm v (ENNReal.ofReal q) μ = _ from hn] at h
  exact h


private theorem testedDivergence : TestedDivergence := by
  intro Ω ι _ _ μ p f e u df hp hf he hu hdf hident
  let X := lpNorm f (ENNReal.ofReal p) μ
  let A := (p - 1) * ∑ i, lpNorm (u i) (ENNReal.ofReal p) μ *
    lpNorm (df i) (ENNReal.ofReal p) μ
  let B := lpNorm e (ENNReal.ofReal p) μ
  have hA : 0 ≤ A := mul_nonneg (by linarith)
    (Finset.sum_nonneg fun _ _ => mul_nonneg lpNorm_nonneg lpNorm_nonneg)
  change X ≤ √A + B
  by_contra! hbad
  have hX : 0 < X := lt_of_le_of_lt (add_nonneg (Real.sqrt_nonneg A) lpNorm_nonneg) hbad
  have hS : X ^ p ≤ X ^ (p - 2) * A + X ^ (p - 1) * B := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      divergence_pair hp hf (hu i) (hdf i)
    rw [← Finset.mul_sum] at hsum
    calc
      X ^ p = ∫ x, |f x| ^ p ∂μ := (moment_eq_lpNorm_rpow (by linarith) hf).symm
      _ = _ := hident
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hsum (by linarith))
        (divergence_error hp hf he)
      _ = _ := by dsimp [A, B, X]; ring
  have hsplit (t : ℝ) (ht : 0 ≤ t) : X ^ (p - 2 + t) = X ^ (p - 2) * X ^ t :=
    Real.rpow_add_of_nonneg hX.le (sub_nonneg.mpr hp) ht
  have hS₂ : X ^ p = X ^ (p - 2) * X ^ 2 := by
    simpa only [show p - 2 + 2 = p by ring, Real.rpow_two] using hsplit 2 zero_le_two
  have hS' : X ^ (p - 1) = X ^ (p - 2) * X := by
    simpa only [show p - 2 + 1 = p - 1 by ring, Real.rpow_one] using hsplit 1 zero_le_one
  rw [hS₂, hS', mul_assoc, ← mul_add] at hS
  have hquad := le_of_mul_le_mul_left hS (Real.rpow_pos_of_pos hX _)
  have hleft : √A < X - B := by linarith
  have hB : 0 ≤ B := lpNorm_nonneg
  have hright : √A ≤ X := by linarith
  have hlt : A < (X - B) * X := by
    calc
      A = √A * √A := (Real.mul_self_sqrt hA).symm
      _ ≤ √A * X := mul_le_mul_of_nonneg_left hright (Real.sqrt_nonneg A)
      _ < (X - B) * X := mul_lt_mul_of_pos_right hleft hX
  nlinarith only [hquad, hlt]

end SigmaModel.Bg.LpTools

namespace SigmaModel.Bg

/-- The interpolation, duality, divergence, kernel and finite-family estimates. -/
theorem LpTools.proof : LpTools.Stmt :=
  ⟨LpTools.interpolation, LpTools.squareMinkowski, LpTools.positiveDuality,
    LpTools.testedDivergence, LpTools.kernelJensen, LpTools.holderProduct⟩

end SigmaModel.Bg
