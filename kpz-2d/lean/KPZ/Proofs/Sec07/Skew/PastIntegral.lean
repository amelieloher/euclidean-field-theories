module

public import KPZ.Proofs.Sec07.Skew.SpatialModes
import KPZ.Proofs.Foundations.HeatDuhamel.Source
import KPZ.Proofs.Sec07.Linear.Norms
import KPZ.Proofs.Foundations.LinearField.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.Holder

/-! Absolute integrability for interchanging the probability integral and the
past heat integral of Step 2 of the proof of Lemma 7.4. -/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace KPZ.Skew

open Foundations Foundations.HeatDuhamel

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}

private theorem pastSource_measurable (η : Mollifier) {d : ℝ}
    (hd : d ∈ Ioc (0 : ℝ) 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (t : ℝ) :
    Measurable (fun z : (ℝ × Ω) × Plane => pastSource η d ξ z.1.1 t z.1.2 z.2) := by
  obtain ⟨_, _, h⟩ := stationaryHeatConvolution η d l hd.1 hd.2 hl hlt 1 one_pos 0 1 le_rfl
  exact measurable_source (h Ω P ξ hξ).1 (h Ω P ξ hξ).1
    (measurable_const.sub measurable_fst) l

private theorem pastSourceLp (η : Mollifier) {d : ℝ}
    (hd : d ∈ Ioc (0 : ℝ) 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) :
    ∃ c A : ℝ, 0 < c ∧ 0 ≤ A ∧ ∀ s t : ℝ, s < t → ∀ x : Plane,
      MemLp (fun ω => (pastSource η d ξ s t ω x : ℂ)) 2 P ∧
        eLpNorm (fun ω => (pastSource η d ξ s t ω x : ℂ)) 2 P ≤
          ENNReal.ofReal (A * Real.exp (-c * (t-s))) := by
  let L := stationaryHeatHeight η d 1 ξ
  have hl₀ := zero_lt_one.trans_le hl
  obtain ⟨c, D, hc, hD, hgap⟩ := heat_gap hl₀ hlt
  obtain ⟨U, hU, hconv⟩ := stationaryHeatConvolution η d l hd.1 hd.2 hl hlt 1 one_pos 1 4 (by norm_num)
  let A := D * (2 * 2 ^ (0 : ℕ)) * (U * U)
  refine ⟨c, A, hc, by dsimp only [A]; positivity [hD.trans' zero_le_one], ?_⟩
  intro s t hst x
  obtain ⟨hreg, hN, hNBound⟩ := (hconv Ω P ξ hξ).2.1 s
  rw [ENNReal.ofReal_ofNat] at hNBound
  let N := fun ω => (spatialCnNorm 1 (L s ω)).toReal
  let K := D * (2 * 2 ^ (0 : ℕ)) * Real.exp (-c * (t-s))
  have hK : 0 ≤ K := by dsimp only [K]; positivity [hD.trans' zero_le_one]
  have hNm : AEStronglyMeasurable N P := hN.ennreal_toReal.aestronglyMeasurable
  have hNb : eLpNorm N 4 P ≤ ENNReal.ofReal U :=
    (LinearExpansion.real_moment_of_enorm hN).trans hNBound
  let : ENNReal.HolderTriple 4 4 2 := by
    have hh : Real.HolderTriple 4 4 2 := ⟨by norm_num, by norm_num, by norm_num⟩
    simpa only [ENNReal.ofReal_ofNat] using hh.ennrealOfReal
  have hNN : eLpNorm (fun ω => N ω * N ω) 2 P ≤ ENNReal.ofReal (U * U) := by
    rw [ENNReal.ofReal_mul hU.le]
    exact (eLpNorm_smul_le_mul_eLpNorm hNm hNm).trans (mul_le_mul' hNb hNb)
  have hM : Measurable (fun ω => (pastSource η d ξ s t ω x : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((pastSource_measurable η hd hl hlt hξ t).comp
        ((measurable_const.prodMk measurable_id).prodMk measurable_const))
  have hBound : eLpNorm (fun ω => (pastSource η d ξ s t ω x : ℂ)) 2 P ≤
      ENNReal.ofReal (A * Real.exp (-c * (t-s))) := by
    have hcomp : eLpNorm (fun ω => (pastSource η d ξ s t ω x : ℂ)) 2 P ≤
        eLpNorm (K • (fun ω => N ω * N ω)) 2 P := by
      refine eLpNorm_mono_enorm_ae hM.aestronglyMeasurable ?_
      filter_upwards [hreg] with ω hω
      have hsm : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) (L s ω : Plane → ℝ) :=
        hω.2.2.of_le (by simp)
      have hb := (source_bound hl₀ hlt hD hgap hsm hsm hω.1 hω.1 (sub_pos.mpr hst)).2.2.2
        0 (Nat.zero_le _) x
      simp only [norm_iteratedFDeriv_zero] at hb
      rw [← ofReal_norm, Complex.norm_real, ← ofReal_norm]
      change ENNReal.ofReal ‖pastSource η d ξ s t ω x‖ ≤ ENNReal.ofReal ‖K * (N ω * N ω)‖
      rw [Real.norm_of_nonneg (mul_nonneg hK (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))]
      exact ENNReal.ofReal_le_ofReal (hb.trans_eq (by change K * N ω * N ω = _; ring))
    refine hcomp.trans ?_
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hK]
    refine (mul_le_mul_right hNN _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hK]
    congr 1
    unfold K A
    ring
  exact ⟨hBound.trans_lt ENNReal.ofReal_lt_top, hBound⟩

/-- Integrability on the product of past time and the noise space, with any
square-integrable measurable weight on the noise space. -/
private theorem integrable_pastSource_mul (η : Mollifier) {d : ℝ}
    (hd : d ∈ Ioc (0 : ℝ) 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (t : ℝ) (x : Plane)
    {Z : Ω → ℂ} (hZm : Measurable Z) (hZ : MemLp Z 2 P) :
    Integrable (fun z : ℝ × Ω => (pastSource η d ξ z.1 t z.2 x : ℂ) * Z z.2)
      ((volume.restrict (Iio t)).prod P) := by
  obtain ⟨c, A, hc, hA, hLp⟩ := pastSourceLp η hd hl hlt hξ
  let F (z : ℝ × Ω) := (pastSource η d ξ z.1 t z.2 x : ℂ) * Z z.2
  have hFm : Measurable F :=
    (Complex.continuous_ofReal.measurable.comp ((pastSource_measurable η hd hl hlt hξ t).comp
      (measurable_id.prodMk measurable_const))).mul (hZm.comp measurable_snd)
  let ν := (volume : Measure ℝ).restrict (Iio t)
  have hK : Integrable (fun s => Real.exp (-c * (t-s)) *
      (A * (eLpNorm Z 2 P).toReal)) ν := by
    simp_rw [show ∀ s : ℝ, -c * (t-s) = -c * t + c * s from fun s => by ring,
      Real.exp_add, mul_right_comm (Real.exp (-c*t))]
    exact ((integrableOn_exp_mul_Iic hc t).mono_set Iio_subset_Iic_self).const_mul _
  refine (integrable_prod_iff hFm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Iio] with s hs
    exact (hLp s t hs x).1.integrable_mul hZ
  · refine hK.mono' hFm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with s hs
    have h := hLp s t hs x
    have hi : Integrable (fun ω => F (s,ω)) P := h.1.integrable_mul hZ
    have hle : (∫⁻ ω, ‖F (s,ω)‖ₑ ∂P) ≤
        ENNReal.ofReal (A * Real.exp (-c * (t-s))) * eLpNorm Z 2 P := by
      rw [← eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable]
      exact (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) h.1.aestronglyMeasurable hZ.aestronglyMeasurable).trans
        (mul_le_mul_left h.2 _)
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),
      integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ.eLpNorm_ne_top) hle).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    ring

/-- The probability integral of the Duhamel correction can pass through the
past time integral. -/
public theorem integral_duhamel_mul (η : Mollifier) {d : ℝ}
    (hd : d ∈ Ioc (0 : ℝ) 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (t : ℝ) (x : Plane)
    {Z : Ω → ℂ} (hZm : Measurable Z) (hZ : MemLp Z 2 P) :
    let L := stationaryHeatHeight η d 1 ξ
    (∫ ω, (centeredHeatDuhamel l (fun s => L s ω) (fun s => L s ω) t x : ℂ) * Z ω ∂P) =
      (1/2 : ℂ) * ∫ s in Iio t, ∫ ω, (pastSource η d ξ s t ω x : ℂ) * Z ω ∂P := by
  have hI := integrable_pastSource_mul η hd hl hlt hξ t x hZm hZ
  have he (ω : Ω) : centeredHeatDuhamel l (fun s => stationaryHeatHeight η d 1 ξ s ω)
      (fun s => stationaryHeatHeight η d 1 ξ s ω) t x =
      (1/2 : ℝ) * ∫ s in Iio t, pastSource η d ξ s t ω x := rfl
  dsimp only
  simp_rw [he, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, mul_assoc, ← integral_complex_ofReal, ← integral_mul_const]
  rw [integral_const_mul]
  congr 1
  exact (integral_integral_swap
    (f := fun s ω => (pastSource η d ξ s t ω x : ℂ) * Z ω) hI).symm

end KPZ.Skew
