module

public import KPZ.Proofs.Sec07.Skew.PastIntegral
public import KPZ.Proofs.Sec07.Skew.TestPairing
import KPZ.Proofs.Foundations.HeatDuhamel
import KPZ.Proofs.Foundations.HeatDuhamel.Differentiate
import KPZ.Proofs.Foundations.LinearField.Convolution
import KPZ.Proofs.Foundations.LinearField.SmoothSeries
import KPZ.Proofs.Sec07.Linear.Norms
import KPZ.Proofs.Foundations.LinearField.FourierModes
import KPZ.Proofs.Foundations.HeatDuhamel.Gap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.Holder

/-! The tested quadratic Duhamel term paired with two individual outside
modes. This integrates the Wick calculation over both space and the past. -/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace KPZ.Skew

open Foundations Foundations.HeatDuhamel Foundations.LinearField
open Covariance (angularTransform)

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}

@[expose] public noncomputable def heatCorrection (η : Mollifier) (d : ℝ)
    (ξ : NoiseSpace l → Ω → ℝ) (t : ℝ) (ω : Ω) (x : Plane) : ℝ :=
  centeredHeatDuhamel l (fun s => stationaryHeatHeight η d 1 ξ s ω)
    (fun s => stationaryHeatHeight η d 1 ξ s ω) t x

private theorem heatCorrection_data (η : Mollifier) {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1)
    (hl : 1 ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (t : ℝ) :
    let Q := heatCorrection η d ξ t
    StronglyMeasurable (Function.uncurry Q) ∧
      ∃ V : Ω → ℝ, MemLp V 2 P ∧ ∀ᵐ ω ∂P, ∀ x, ‖Q ω x‖ ≤ V ω := by
  let L := stationaryHeatHeight η d 1 ξ
  let Q := heatCorrection η d ξ t
  obtain ⟨U, hU, h⟩ := stationaryHeatConvolution η d l hd.1 hd.2 hl hlt 1 one_pos 1 (2 * 2)
    (by norm_num)
  obtain ⟨hLm, hL, _⟩ := h Ω P ξ hξ
  obtain ⟨_, C, _, _, _, hD⟩ := centeredHeatDuhamelMemLp l hl hlt 0 2 (by norm_num)
  have hreg (s : ℝ) : ∀ᵐ ω ∂P, IsPeriodic l (L s ω) ∧ IsPeriodic l (L s ω) ∧
      ContDiff ℝ ((0+1 : ℕ) : ℕ∞) (L s ω : Plane → ℝ) ∧
      ContDiff ℝ ((0+1 : ℕ) : ℕ∞) (L s ω : Plane → ℝ) :=
    (hL s).1.mono fun _ hω => ⟨hω.1, hω.1, hω.2.2.of_le (by simp), hω.2.2.of_le (by simp)⟩
  obtain ⟨_, hQ, hregQ, hNorm, hBound⟩ := hD Ω P L L hLm hLm hreg U U hU.le hU.le
    (fun s => (hL s).2.2) (fun s => (hL s).2.2) t
  change AEMeasurable (fun ω => spatialCnNorm 0 (Q ω)) P at hNorm
  change eLpNorm (fun ω => spatialCnNorm 0 (Q ω)) (ENNReal.ofReal 2) P ≤ _ at hBound
  rw [ENNReal.ofReal_ofNat] at hBound
  let V := fun ω => (spatialCnNorm 0 (Q ω)).toReal
  refine ⟨hQ, V, ((LinearExpansion.real_moment_of_enorm hNorm).trans hBound).trans_lt
    ENNReal.ofReal_lt_top, ?_⟩
  filter_upwards [hregQ] with ω hω x
  have hfin : spatialCnNorm 0 (Q ω) < ⊤ := spatialCnNorm_lt_top (zero_lt_one.trans_le hl) hlt hω.1 hω.2.1
  simpa only [V, Q, norm_iteratedFDeriv_zero] using
    norm_iterated_le_toReal (i := 0) le_rfl hfin x

public theorem heatCorrection_test_memLp (η : Mollifier) {d : ℝ}
    (hd : d ∈ Ioc (0 : ℝ) 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (t : ℝ) {h : Plane → ℝ} (hh : Continuous h) :
    MemLp (fun ω => ((∫ x in cell l, h x * heatCorrection η d ξ t ω x : ℝ) : ℂ)) 2 P := by
  let Q := heatCorrection η d ξ t
  let ν := (volume : Measure Plane).restrict (cell l)
  obtain ⟨hQ, V, hV, hQV⟩ := heatCorrection_data η hd hl hlt hξ t
  have hhI : Integrable h ν := integrable_cell_continuous (zero_lt_one.trans_le hl) hlt hh
  have hF : Measurable (fun z : Ω × Plane => h z.2 * Q z.1 z.2) :=
    (hh.measurable.comp measurable_snd).mul hQ.measurable
  have hm := Complex.continuous_ofReal.measurable.comp
    (hF.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  refine (hV.const_mul (∫ x, ‖h x‖ ∂ν)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hQV] with ω hω
  rw [Complex.norm_real]
  refine (norm_integral_le_of_norm_le (hhI.norm.mul_const (V ω)) ?_).trans_eq
    (integral_mul_const (V ω) _)
  exact Filter.Eventually.of_forall fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hω x) (norm_nonneg _)

/-- An absolutely integrable pairing of the heat correction against a spatial
test and a square-integrable random weight. -/
private theorem integral_heatCorrection_test_mul (η : Mollifier) {d : ℝ}
    (hd : d ∈ Ioc (0 : ℝ) 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (t : ℝ) {h : Plane → ℝ} (hh : Continuous h)
    {Z : Ω → ℂ} (hZm : Measurable Z) (hZ : MemLp Z 2 P) :
    let Q := heatCorrection η d ξ t
    (∫ ω, ((∫ x in cell l, h x * Q ω x : ℝ) : ℂ) * Z ω ∂P) =
      ∫ x in cell l, (h x : ℂ) *
        ((1/2 : ℂ) * ∫ s in Iio t, ∫ ω, (pastSource η d ξ s t ω x : ℂ) * Z ω ∂P) := by
  let Q := heatCorrection η d ξ t
  obtain ⟨hQ, V, hV, hQV⟩ := heatCorrection_data η hd hl hlt hξ t
  let ν := (volume : Measure Plane).restrict (cell l)
  have hhI : Integrable h ν := integrable_cell_continuous (zero_lt_one.trans_le hl) hlt hh
  let F (z : Ω × Plane) := (h z.2 : ℂ) * (Q z.1 z.2 : ℂ) * Z z.1
  have hF : Measurable F := ((Complex.continuous_ofReal.measurable.comp
    (hh.measurable.comp measurable_snd)).mul (Complex.continuous_ofReal.measurable.comp
      hQ.measurable)).mul (hZm.comp measurable_fst)
  have hG : Integrable (fun ω => |V ω| * ‖Z ω‖) P := hV.abs.integrable_mul hZ.norm
  have hI : Integrable F (P.prod ν) := by
    refine (hG.mul_prod hhI.norm).mono' hF.aestronglyMeasurable ?_
    have hm : MeasurableSet {z : Ω × Plane | ‖Q z.1 z.2‖ ≤ (hV.aemeasurable.mk V) z.1} :=
      measurableSet_le hQ.measurable.norm (hV.aemeasurable.measurable_mk.comp measurable_fst)
    have hbound := (Measure.ae_prod_iff_ae_ae (μ := P) (ν := ν) hm).2 <| by
      filter_upwards [hQV, hV.aemeasurable.ae_eq_mk] with ω hω he
      exact Filter.Eventually.of_forall fun x => (hω x).trans_eq he
    have hVeq : (fun z : Ω × Plane => V z.1) =ᵐ[P.prod ν]
        (fun z => (hV.aemeasurable.mk V) z.1) := Measure.quasiMeasurePreserving_fst.ae_eq_comp
      hV.aemeasurable.ae_eq_mk
    filter_upwards [hbound, hVeq] with z hz he
    have hz' : ‖Q z.1 z.2‖ ≤ |V z.1| := hz.trans (he.symm.trans_le (le_abs_self _))
    simp only [F, norm_mul, Complex.norm_real]
    calc
      _ ≤ ‖h z.2‖ * |V z.1| * ‖Z z.1‖ := by gcongr
      _ = _ := by ring
  dsimp only
  simp_rw [← integral_complex_ofReal, Complex.ofReal_mul, ← integral_mul_const]
  rw [integral_integral_swap (f := fun ω x => F (ω,x)) hI]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [F, mul_assoc]
  have he : (∫ ω, (Q ω x : ℂ) * Z ω ∂P) =
      (1/2 : ℂ) * ∫ s in Iio t, ∫ ω, (pastSource η d ξ s t ω x : ℂ) * Z ω ∂P :=
    integral_duhamel_mul η hd hl hlt hξ t x hZm hZ
  rw [integral_const_mul, he]

private theorem pastFactor_split (l : ℝ≥0∞) (m n : Fin 2 → ℤ) (a : ℝ) (x : Plane) :
    pastFactor l m n a x = pastFactor l m n a 0 * character (angularFrequency l (m+n)) x := by
  simp only [pastFactor]
  split_ifs
  · rw [zero_mul]
  · simp only [character, inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]

private theorem heightCoefficient_memLp_four (η : Mollifier) {d : ℝ}
    (hd : d ∈ Ioc (0 : ℝ) 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) :
    ∀ t m, MemLp (heightCoefficient η d ξ 1 m t) 4 P := by
  intro t m
  have he := heightCoefficient_ae hξ.toIsWhiteNoise η hd.1 hd.2 hl hlt one_pos t m
  exact (memLp_modeNoise hξ.toIsWhiteNoise η d (zero_lt_one.trans_le hl) hlt
    one_pos (q := 4) (by norm_num) (by norm_num) m t).ae_eq he.symm

/-- The Fourier expression for a single ordered pair of outside modes and a
tested quadratic correction, with the time integral still displayed. -/
public theorem integral_correction_test_modes (η : Mollifier) {d : ℝ}
    (hd : d ∈ Ioc (0 : ℝ) 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (t : ℝ) {f : Plane → ℝ}
    (hf : Function.support f ⊆ Metric.closedBall 0 (5/16))
    (hfper : Continuous (periodize l f)) (p q : Fin 2 → ℤ) (r₁ r₂ : ℝ) :
    let Q := heatCorrection η d ξ t
    let X := heightCoefficient η d ξ 1
    (∫ ω, ((∫ x in cell l, periodize l f x * Q ω x : ℝ) : ℂ) *
      (X p r₁ ω * X q r₂ ω) ∂P) =
      angularTransform f (angularFrequency l (p+q)) *
        (∫ s in Iio t, pastFactor l (-p) (-q) (t-s) 0 *
          (modeCovariance η d l (-p) p s r₁ * modeCovariance η d l (-q) q s r₂)) := by
  let X := heightCoefficient η d ξ 1
  let Z := fun ω => X p r₁ ω * X q r₂ ω
  have hMeas (m : Fin 2 → ℤ) (r : ℝ) : Measurable (X m r) := by
    change Measurable ((Function.uncurry (heightCoefficient η d ξ 1 m)) ∘ (fun ω : Ω => (r,ω)))
    exact (heightCoefficient_measurable η hd hl hlt hξ m).comp
      (measurable_const.prodMk measurable_id)
  have hLp := heightCoefficient_memLp_four η hd hl hlt hξ
  let : ENNReal.HolderTriple 4 4 2 := by
    have hh : Real.HolderTriple 4 4 2 := ⟨by norm_num, by norm_num, by norm_num⟩
    simpa only [ENNReal.ofReal_ofNat] using hh.ennrealOfReal
  have hZ : MemLp Z 2 P := (hLp r₁ p).fun_mul (hLp r₂ q)
  have hZm : Measurable Z := (hMeas p r₁).mul (hMeas q r₂)
  change (∫ ω, ((∫ x in cell l, periodize l f x * heatCorrection η d ξ t ω x : ℝ) : ℂ) *
    Z ω ∂P) = _
  rw [integral_heatCorrection_test_mul η hd hl hlt hξ t hfper hZm hZ]
  let W (s : ℝ) := pastFactor l (-p) (-q) (t-s) 0 *
    (modeCovariance η d l (-p) p s r₁ * modeCovariance η d l (-q) q s r₂)
  let χ := character (angularFrequency l (-p + -q))
  have hi (x : Plane) : (∫ s in Iio t, ∫ ω, (pastSource η d ξ s t ω x : ℂ) * Z ω ∂P) =
      2 * χ x * (∫ s in Iio t, W s) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with s hs
    change (∫ ω, (pastSource η d ξ s t ω x : ℂ) * (X p r₁ ω * X q r₂ ω) ∂P) = _
    rw [integral_pastSource_two_modes η hd hl hlt hξ hs x p q r₁ r₂, pastFactor_split]
    unfold W χ
    ring
  change (∫ x in cell l, (periodize l f x : ℂ) *
    ((1/2 : ℂ) * ∫ s in Iio t, ∫ ω, (pastSource η d ξ s t ω x : ℂ) * Z ω ∂P)) = _
  simp_rw [hi]
  have he (x : Plane) : (periodize l f x : ℂ) * ((1/2 : ℂ) * (2 * χ x * ∫ s in Iio t, W s)) =
      ((periodize l f x : ℂ) * χ x) * ∫ s in Iio t, W s := by ring
  simp_rw [he, integral_mul_const]
  unfold χ
  rw [test_character_integral hl hlt hf, ← neg_add, frequency_neg, neg_neg]

end KPZ.Skew
