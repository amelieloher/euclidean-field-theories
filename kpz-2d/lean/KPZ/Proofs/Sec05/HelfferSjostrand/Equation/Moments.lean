module

public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Moment limits for (2.4)

An integrand converging to zero almost surely has vanishing mean when its second
moments stay bounded. The same estimate applies along subsequences of a process.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.HelfferSjostrand.Equation

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Uniform second moments control the contribution above a truncation level. -/
private theorem lintegral_le_truncate {F : Ω → ℝ≥0∞}
    (hF : Measurable F) {R : ℝ≥0∞} (hR : R ≠ 0) (hR' : R ≠ ⊤) :
    (∫⁻ ω, F ω ∂P) ≤ (∫⁻ ω, min (F ω) R ∂P) + (∫⁻ ω, F ω ^ 2 ∂P) * R⁻¹ := by
  rw [← lintegral_mul_const _ (hF.pow_const 2), ← lintegral_add_left (hF.min measurable_const)]
  apply lintegral_mono
  intro ω
  change F ω ≤ min (F ω) R + F ω ^ 2 * R⁻¹
  by_cases h : F ω ≤ R
  · rw [min_eq_left h]
    exact le_self_add
  · rw [pow_two]
    have h' : R ≤ F ω := (lt_of_not_ge h).le
    have H : F ω * (R * R⁻¹) ≤ F ω * (F ω * R⁻¹) := by gcongr
    rw [ENNReal.mul_inv_cancel hR hR', mul_one, ← mul_assoc] at H
    exact H.trans le_add_self

/-- Bounded second moments and almost-sure convergence imply convergence of the means. -/
private theorem lintegral_tendsto_zero_of_ae [IsProbabilityMeasure P]
    {f : Filter ι} [f.IsCountablyGenerated]
    {F : ι → Ω → ℝ≥0∞} (hF : ∀ i, Measurable (F i)) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hb : ∀ᶠ i in f, ∫⁻ ω, F i ω ^ 2 ∂P ≤ M)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun i => F i ω) f (𝓝 0)) :
    Tendsto (fun i => ∫⁻ ω, F i ω ∂P) f (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  by_cases hε' : ε = ⊤
  · exact Eventually.of_forall fun _ => hε' ▸ le_top
  let R : ℝ≥0∞ := 1 + M / (ε / 2)
  have hhalf : ε / 2 ≠ 0 := (ENNReal.div_pos hε.ne' (by norm_num)).ne'
  have hhalf' : ε / 2 ≠ ⊤ := ENNReal.div_ne_top hε' (by norm_num)
  have hR : R ≠ 0 := by positivity
  have hR' : R ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨by norm_num, ENNReal.div_ne_top hM hhalf⟩
  have htail : M * R⁻¹ ≤ ε / 2 := by
    rw [← div_eq_mul_inv, ENNReal.div_le_iff hR hR']
    calc
      M = (ε / 2) * (M / (ε / 2)) := by
        rw [mul_comm, ENNReal.div_mul_cancel hhalf hhalf']
      _ ≤ (ε / 2) * R := by gcongr; exact le_add_self
  have ht : Tendsto (fun i => ∫⁻ ω, min (F i ω) R ∂P) f (𝓝 0) := by
    have h := tendsto_lintegral_filter_of_dominated_convergence
      (μ := P) (F := fun i ω => min (F i ω) R) (f := fun _ => 0)
      (fun _ => R) (Eventually.of_forall fun i => (hF i).min measurable_const)
      (Eventually.of_forall fun _ => ae_of_all _ fun _ => min_le_right _ _)
      (by simpa only [lintegral_const, measure_univ, mul_one] using hR')
      (hlim.mono fun ω hw => by
        have hmin := hw.min (tendsto_const_nhds (x := R) (f := f))
        rwa [min_eq_left (show 0 ≤ R from zero_le)] at hmin)
    simpa only [lintegral_zero] using h
  filter_upwards [hb, ENNReal.tendsto_nhds_zero.mp ht (ε / 2)
    (pos_iff_ne_zero.mpr hhalf)] with i hi htr
  calc
    (∫⁻ ω, F i ω ∂P) ≤ (∫⁻ ω, min (F i ω) R ∂P) + (∫⁻ ω, F i ω ^ 2 ∂P) * R⁻¹ :=
      lintegral_le_truncate (hF i) hR hR'
    _ ≤ ε / 2 + ε / 2 := add_le_add htr ((by gcongr : _ ≤ M * R⁻¹).trans htail)
    _ = ε := ENNReal.add_halves _

/-- Convergence in mean square implies convergence in measure. -/
public theorem tendstoInMeasure_of_square {E : Type*} [NormedAddCommGroup E]
    {f : Filter ι} {U : ι → Ω → E} {V : Ω → E}
    (hU : ∀ q, AEStronglyMeasurable (U q) P) (hV : AEStronglyMeasurable V P)
    (h : Tendsto (fun q => ∫⁻ ω, ‖U q ω - V ω‖ₑ ^ 2 ∂P) f (𝓝 0)) :
    TendstoInMeasure P U f V := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
  have hf (q : ι) :
      eLpNorm (U q - V) 2 P = (∫⁻ ω, ‖U q ω - V ω‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) ((hU q).sub hV)]
    simp only [Pi.sub_apply, ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_natCast,
      Nat.cast_ofNat]
  simp_rw [hf]
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 / 2 : ℝ))]
    using ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto (0 : ℝ≥0∞)).comp h

/-- Polynomially bounded observations preserve finite moments. -/
public theorem lintegral_polynomial_bound [IsProbabilityMeasure P]
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [MeasurableSpace E]
    [OpensMeasurableSpace E] {X : Ω → E} {C : ℝ} (hC : 0 ≤ C) (N p : ℕ)
    (hX : Measurable X) {Z : Ω → F}
    (hZ : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ C * (1 + ‖X ω‖) ^ N) :
    (∫⁻ ω, ‖Z ω‖ₑ ^ p ∂P) ≤
      ENNReal.ofReal ((C * 2 ^ N) ^ p) * (1 + ∫⁻ ω, ‖X ω‖ₑ ^ (N * p) ∂P) := by
  let k := ENNReal.ofReal ((C * 2 ^ N) ^ p)
  have hm : Measurable (fun ω => ‖X ω‖ₑ ^ (N * p)) := hX.enorm.pow_const _
  calc
    (∫⁻ ω, ‖Z ω‖ₑ ^ p ∂P) ≤ ∫⁻ ω, k * (1 + ‖X ω‖ₑ ^ (N * p)) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hZ] with ω hw
      have hb : 1 + ‖X ω‖ ≤ 2 * max 1 ‖X ω‖ := by
        linarith only [le_max_left 1 ‖X ω‖, le_max_right 1 ‖X ω‖]
      have hmax : max 1 ‖X ω‖ ^ (N * p) ≤ 1 + ‖X ω‖ ^ (N * p) := by
        rcases le_total 1 ‖X ω‖ with h | h
        · rw [max_eq_right h]
          exact le_add_of_nonneg_left (by norm_num)
        · rw [max_eq_left h, one_pow]
          exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _)
      have hp : ‖Z ω‖ ^ p ≤ ((C * 2 ^ N) ^ p) * (1 + ‖X ω‖ ^ (N * p)) := calc
        ‖Z ω‖ ^ p ≤ (C * (2 * max 1 ‖X ω‖) ^ N) ^ p := by
          exact pow_le_pow_left₀ (norm_nonneg _) (hw.trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) hC)) _
        _ = ((C * 2 ^ N) ^ p) * max 1 ‖X ω‖ ^ (N * p) := by
          rw [mul_pow 2, ← mul_assoc, mul_pow, pow_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hmax (by positivity)
      have := ENNReal.ofReal_le_ofReal hp
      simpa only [k, ENNReal.ofReal_mul (show 0 ≤ (C * 2 ^ N) ^ p by positivity),
        ENNReal.ofReal_add zero_le_one (pow_nonneg (norm_nonneg _) _), ENNReal.ofReal_one,
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using this
    _ = _ := by
      have hmb : Measurable (fun ω => 1 + ‖X ω‖ₑ ^ (N * p)) := measurable_const.add hm
      rw [lintegral_const_mul _ hmb,
        lintegral_add_left (f := fun _ => 1) measurable_const, lintegral_one, measure_univ]

/-- Almost sure convergence with eventually bounded fourth moments of the difference implies
convergence in mean square. -/
public theorem square_tendsto_of_ae [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {f : Filter ι} [f.IsCountablyGenerated]
    {Z : ι → Ω → E} {V : Ω → E}
    (hZ : ∀ q, Measurable (Z q)) (hV : Measurable V) {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (hb : ∀ᶠ q in f, ∫⁻ ω, ‖Z q ω - V ω‖ₑ ^ 4 ∂P ≤ M)
    (ht : ∀ᵐ ω ∂P, Tendsto (fun q => Z q ω) f (𝓝 (V ω))) :
    Tendsto (fun q => ∫⁻ ω, ‖Z q ω - V ω‖ₑ ^ 2 ∂P) f (𝓝 0) := by
  refine lintegral_tendsto_zero_of_ae (fun q => ((hZ q).sub hV).enorm.pow_const 2) hM
    (by simpa only [← pow_mul] using hb) ?_
  filter_upwards [ht] with ω hw
  have he : Continuous (fun x : E => ENNReal.ofReal (‖x‖ ^ 2)) :=
    ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)
  simpa only [Function.comp_def, ENNReal.ofReal_pow (norm_nonneg _) _, ofReal_norm,
    sub_self, norm_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero] using
    (he.tendsto (V ω - V ω)).comp (hw.sub (tendsto_const_nhds (x := V ω)))

/-- The fourth-moment estimate also applies when the convergence of the underlying
process is in probability. -/
public theorem square_tendsto_of_probability [IsProbabilityMeasure P]
    {E F : Type*} [PseudoMetricSpace E] [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {f : Filter ι} [f.IsCountablyGenerated]
    {X : ι → Ω → E} {V : Ω → E} (hX : TendstoInMeasure P X f V)
    {g : E → F} (hg : Continuous g) (hm : ∀ q, Measurable (fun ω => g (X q ω)))
    (hVm : Measurable (fun ω => g (V ω))) {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (hb : ∀ᶠ q in f, ∫⁻ ω, ‖g (X q ω) - g (V ω)‖ₑ ^ 4 ∂P ≤ M) :
    Tendsto (fun q => ∫⁻ ω, ‖g (X q ω) - g (V ω)‖ₑ ^ 2 ∂P) f (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro q hq
  obtain ⟨k, hk, ha⟩ := (hX.comp hq).exists_seq_tendsto_ae
  refine ⟨k, square_tendsto_of_ae (fun n => hm (q (k n))) hVm hM
    ((hq.comp hk.tendsto_atTop).eventually hb) ?_⟩
  exact ha.mono fun ω hw => (hg.tendsto (V ω)).comp hw

end KPZ.HelfferSjostrand.Equation
