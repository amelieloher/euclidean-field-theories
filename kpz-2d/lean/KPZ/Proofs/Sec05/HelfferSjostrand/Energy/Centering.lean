module

import KPZ.Proofs.Sec07.Measurements.MomentError
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Conditional centering in the variance increment

If `X, Y ∈ L²` and `E[Y | 𝓕] = X`, then `E[Y²] - E[X²] = E[(Y - X)²]`. Also `‖X - E[X |
𝓕]‖_{L²} ≤ 2‖X‖_{L²}`, so a remainder that tends to zero in `L²` still does so after
conditional centering.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace KPZ.HelfferSjostrand.Energy

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
variable [IsProbabilityMeasure P] {m : MeasurableSpace Ω}
variable {X Y : Ω → ℝ}

/-- The cross term vanishes when the first factor is measurable for the conditioning
σ-algebra and the second has zero conditional mean. -/
private theorem integral_mul_eq_zero_of_condExp (hm : m ≤ mΩ)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hXm : AEStronglyMeasurable[m] X P)
    (hce : P[Y | m] =ᵐ[P] 0) : ∫ ω, X ω * Y ω ∂P = 0 := by
  rw [← integral_condExp hm]
  have h := condExp_mul_of_aestronglyMeasurable_left hXm
    (hX.integrable_mul hY) (hY.integrable one_le_two)
  refine (integral_congr_ae (h.trans ?_)).trans (integral_zero Ω ℝ)
  filter_upwards [hce] with ω hω
  simp only [Pi.mul_apply, hω, Pi.zero_apply, mul_zero]

/-- If `E[Y | 𝓕] = X` with `X, Y ∈ L²`, then `E[Y²] - E[X²] = E[(Y - X)²]`. -/
public theorem integral_sq_sub_of_condExp (hm : m ≤ mΩ) (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hce : P[Y | m] =ᵐ[P] X) :
    (∫ ω, Y ω ^ 2 ∂P) - (∫ ω, X ω ^ 2 ∂P) = ∫ ω, (Y ω - X ω) ^ 2 ∂P := by
  have hXm : AEStronglyMeasurable[m] X P :=
    stronglyMeasurable_condExp.aestronglyMeasurable.congr hce
  have hsub : P[Y - X | m] =ᵐ[P] 0 := by
    refine (condExp_sub (hY.integrable one_le_two) (hX.integrable one_le_two) m).trans ?_
    filter_upwards [hce, condExp_of_aestronglyMeasurable' hm hXm (hX.integrable one_le_two)]
      with ω hy hx
    simp only [Pi.sub_apply, hy, hx, sub_self, Pi.zero_apply]
  let : MeasurableSpace Ω := mΩ
  have hcross := integral_mul_eq_zero_of_condExp (m := m) hm hX (hY.sub hX) hXm hsub
  have hE (ω : Ω) : (Y ω - X ω) ^ 2 = Y ω ^ 2 - X ω ^ 2 - 2 * (X ω * (Y ω - X ω)) := by
    ring
  simp_rw [hE]
  change _ = ∫ ω, (((fun x => Y x ^ 2) - fun x => X x ^ 2) -
    (fun x => 2 * (X * (Y - X)) x)) ω ∂P
  have hh : Integrable (fun ω => 2 * (X * (Y - X)) ω) P :=
    (hX.integrable_mul (hY.sub hX)).const_mul 2
  have hsubInt := integral_sub (hY.integrable_sq.sub hX.integrable_sq) hh
  calc
    _ = (∫ ω, ((fun x => Y x ^ 2) - fun x => X x ^ 2) ω ∂P) -
        ∫ ω, 2 * (X * (Y - X)) ω ∂P := by
      have hs : (∫ ω, ((fun x => Y x ^ 2) - fun x => X x ^ 2) ω ∂P) =
          (∫ ω, Y ω ^ 2 ∂P) - ∫ ω, X ω ^ 2 ∂P :=
        integral_sub hY.integrable_sq hX.integrable_sq
      rw [hs, integral_const_mul]
      simp only [Pi.mul_apply, hcross, mul_zero, sub_zero]
    _ = _ := hsubInt.symm

omit [IsProbabilityMeasure P] in
/-- Conditional centering increases the second-moment norm by at most a factor of two. -/
public theorem lpNorm_centered_le (hX : MemLp X 2 P) :
    lpNorm (X - P[X | m]) 2 P ≤ 2 * lpNorm X 2 P := by
  refine (lpNorm_sub_le hX (by norm_num)).trans ?_
  rw [two_mul]
  exact add_le_add le_rfl (hX.lpNorm_condExp_le_lpNorm (m := m) (by norm_num))

omit [IsProbabilityMeasure P] in
/-- A vanishing squared error in the extended integral gives a vanishing second-moment norm. -/
public theorem tendsto_lpNorm_two_zero {ι F : Type*} [NormedAddCommGroup F]
    {b : Filter ι} {R : ι → Ω → F}
    (hR : ∀ᶠ i in b, MemLp (R i) 2 P)
    (hLim : Tendsto (fun i => ∫⁻ ω, ‖R i ω‖ₑ ^ 2 ∂P) b (𝓝 0)) :
    Tendsto (fun i => lpNorm (R i) 2 P) b (𝓝 0) := by
  have he (i : ι) (hi : MemLp (R i) 2 P) :
      lpNorm (R i) 2 P = ((∫⁻ ω, ‖R i ω‖ₑ ^ 2 ∂P) ^ (2⁻¹ : ℝ)).toReal := by
    rw [← toReal_eLpNorm,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hi.aestronglyMeasurable]
    norm_num
  have hp : Tendsto (fun i => (∫⁻ ω, ‖R i ω‖ₑ ^ 2 ∂P) ^ (2⁻¹ : ℝ)) b (𝓝 0) := by
    simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] using
      hLim.ennrpow_const (2⁻¹ : ℝ)
  have ht := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp hp
  apply (show Tendsto (fun i => ((∫⁻ ω, ‖R i ω‖ₑ ^ 2 ∂P) ^ (2⁻¹ : ℝ)).toReal) b (𝓝 0)
    by simpa only [Function.comp_def, ENNReal.toReal_zero] using ht).congr'
  exact hR.mono fun i hi => (he i hi).symm

omit [IsProbabilityMeasure P] in
/-- Squaring the second-moment norm recovers the integral of the square. -/
public theorem lpNorm_two_sq (hX : MemLp X 2 P) :
    lpNorm X 2 P ^ 2 = ∫ ω, X ω ^ 2 ∂P := by
  rw [Measurements.lpNorm_two_real hX, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

omit [IsProbabilityMeasure P] in
/-- Second moments agree in the limit when the difference tends to zero in second-moment norm. -/
public theorem tendsto_integral_sq_of_lpNorm_sub {ι : Type*} {b : Filter ι}
    {F G : ι → Ω → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hF : ∀ᶠ i in b, MemLp (F i) 2 P) (hG : ∀ᶠ i in b, MemLp (G i) 2 P)
    (hSq : ∀ᶠ i in b, (∫ ω, G i ω ^ 2 ∂P) = a)
    (hLim : Tendsto (fun i => lpNorm (F i - G i) 2 P) b (𝓝 0)) :
    Tendsto (fun i => ∫ ω, F i ω ^ 2 ∂P) b (𝓝 a) := by
  have he : ∀ᶠ i in b, lpNorm (G i) 2 P = Real.sqrt a := by
    filter_upwards [hG, hSq] with i hi hs
    have hh := lpNorm_two_sq hi
    rw [hs] at hh
    have hp : 0 ≤ lpNorm (G i) 2 P := lpNorm_nonneg
    have hq : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
    have hq₂ := Real.sq_sqrt ha
    nlinarith only [hh, hq₂, hp, hq]
  have hnorm : Tendsto (fun i => lpNorm (F i) 2 P) b (𝓝 (Real.sqrt a)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hLim
    filter_upwards [hF, hG, he] with i hf hg hi
    rw [← hi, Real.norm_eq_abs, abs_le]
    constructor
    · have h := lpNorm_le_lpNorm_add_lpNorm_sub' (f := G i) hf (by norm_num)
      rw [lpNorm_sub_comm (G i) (F i)] at h
      linarith only [h]
    · have h := lpNorm_le_lpNorm_add_lpNorm_sub' (f := F i) hg (by norm_num)
      linarith only [h]
  rw [← Real.sq_sqrt ha]
  exact (hnorm.pow 2).congr' (hF.mono fun _ hi => lpNorm_two_sq hi)

omit [IsProbabilityMeasure P] in
/-- The second-moment norm is bounded by the square root of an extended-integral bound. -/
public theorem lpNorm_two_le_sqrt {F : Type*} [NormedAddCommGroup F]
    {f : Ω → F} (hf : MemLp f 2 P) {C : ℝ≥0∞} (hC : C < ⊤)
    (h : ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P ≤ C) :
    lpNorm f 2 P ≤ Real.sqrt C.toReal := by
  rw [← toReal_eLpNorm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  have hh : ((∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P) ^ ((1 : ℝ) / 2)).toReal ≤ Real.sqrt C.toReal := by
    rw [← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hC.ne h)
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using hh

end KPZ.HelfferSjostrand.Energy
