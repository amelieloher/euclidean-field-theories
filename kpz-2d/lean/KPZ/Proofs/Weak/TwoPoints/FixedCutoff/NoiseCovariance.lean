module

public import KPZ.Proofs.Weak.TwoPoints.FixedCutoff.CellCovariance
public import KPZ.Defs.Noise
import KPZ.Proofs.Common.Noise
import KPZ.Proofs.Foundations.Maps.Torus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Paper 1, Remark 6.7, step 1: the covariance of the stationary linear field

The noise test of the stationary linear field at time `0` and rate one is
`f_x(s, y) = 1_{s < 0} (G_{-s}(x - y) - l⁻²)` (`stationaryHeatProfile`), so by the cell
covariance its `L²(ℝ × 𝕋_l)` inner products are
`⟨f_x, f_{x'}⟩ = ∫_0^∞ (k_{2r}(x - x') - l⁻²) dr = c(x - x')`, and by the white-noise isometry
`E[L(x) L(x')] = c(x - x')`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace KPZ.Weak.TwoPoints.FixedCutoff

open Foundations.HeightHeat

variable (η : Mollifier) (d : ℝ) (l : ℝ≥0∞)

/-- The covariance `c(X) = ∫_0^∞ (k_{2r}(X) - l⁻²) dr` of the stationary linear field. -/
def covL (X : Plane) : ℝ := ∫ r in Ioi (0 : ℝ), (kt η d l (2 * r) X - zeroMode l)

variable {η d l}

theorem profile_apply (x : Plane) (p : ℝ × Plane) :
    stationaryHeatProfile η d l 1 0 x p = Set.indicator (Iio 0)
      (fun s => heatAverage (-s) (periodize l (rescale d η)) (x - p.2) - zeroMode l) p.1 := by
  unfold stationaryHeatProfile
  by_cases hp : p.1 < 0
  · rw [ite_eq_left hp, Set.indicator_of_mem (show p.1 ∈ Iio 0 from hp), one_mul, zero_sub,
      heatFlow_eq_heatAverage (neg_pos.2 hp)]
    rfl
  · rw [ite_eq_right hp, Set.indicator_of_notMem (show p.1 ∉ Iio 0 from hp)]

/-- **The inner product of two profiles.** -/
theorem inner_profile (hd : 0 < d) (hd1 : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤) (x x' : Plane)
    (hf : MemLp (stationaryHeatProfile η d l 1 0 x) 2 (spaceTimeMeasure l))
    (hf' : MemLp (stationaryHeatProfile η d l 1 0 x') 2 (spaceTimeMeasure l)) :
    ⟪hf.toLp _, hf'.toLp _⟫ = covL η d l (x - x') := by
  set F := stationaryHeatProfile η d l 1 0 x
  set F' := stationaryHeatProfile η d l 1 0 x'
  rw [L2.inner_def]
  have h1 : ∫ p, ⟪hf.toLp F p, hf'.toLp F' p⟫ ∂spaceTimeMeasure l =
      ∫ p, F p * F' p ∂spaceTimeMeasure l := by
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hf'.coeFn_toLp] with p hp hp'
    rw [hp, hp', real_inner_eq_re_inner, RCLike.inner_apply, RCLike.conj_to_real]
    simp only [RCLike.re_to_real]
    ring
  have hint : Integrable (fun p => F p * F' p) (spaceTimeMeasure l) := hf.integrable_mul hf'
  rw [h1, KPZ.spaceTimeMeasure_eq] at *
  rw [integral_prod _ hint]
  have hin (s : ℝ) : ∫ y in cell l, F (s, y) * F' (s, y) =
      Set.indicator (Iio 0) (fun s => kt η d l (2 * -s) (x - x') - zeroMode l) s := by
    simp only [F, F', profile_apply]
    by_cases hs : s < 0
    · simp only [Set.indicator_of_mem (show s ∈ Iio 0 from hs)]
      exact integral_cell_centred_mul hd hd1 hl hlt (neg_pos.2 hs) x x'
    · simp only [Set.indicator_of_notMem (show s ∉ Iio 0 from hs), zero_mul, integral_zero]
  simp_rw [hin]
  rw [integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio, covL,
    ← neg_zero, ← integral_comp_neg_Ioi]
  simp only [neg_neg, neg_zero]

/-- **The covariance of the stationary linear field.** If `L(x) = ξ(f_x)` almost surely for
`x = x₁, x₂`, then `E[L(x₁) L(x₂)] = c(x₁ - x₂)`. -/
theorem integral_noise_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hd1 : d ≤ 1) (hl : 1 ≤ l)
    (hlt : l < ⊤) {L : Ω → Plane → ℝ} (x x' : Plane)
    (hf : MemLp (stationaryHeatProfile η d l 1 0 x) 2 (spaceTimeMeasure l))
    (hf' : MemLp (stationaryHeatProfile η d l 1 0 x') 2 (spaceTimeMeasure l))
    (hx : (fun ω => L ω x) =ᵐ[P] ξ (hf.toLp _))
    (hx' : (fun ω => L ω x') =ᵐ[P] ξ (hf'.toLp _)) :
    ∫ ω, L ω x * L ω x' ∂P = covL η d l (x - x') := by
  rw [← inner_profile hd hd1 hl hlt x x' hf hf', ← hξ.integral_mul]
  refine integral_congr_ae ?_
  filter_upwards [hx, hx'] with ω h1 h2
  rw [h1, h2]

end KPZ.Weak.TwoPoints.FixedCutoff
