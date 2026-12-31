module

public import KPZ.Proofs.Sec07.Skew.DuhamelPairing
import KPZ.Proofs.Foundations.LinearField.FourierModes
import KPZ.Proofs.Sec07.Covariance.RandomSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Function.Holder

/-! The two tested linear factors can be expanded into their absolutely
summable Fourier series before taking the expectation with a quadratic correction. -/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace KPZ.Skew

open Foundations Foundations.LinearField
open Covariance (angularTransform)

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}

@[expose] public noncomputable def linearPairing (η : Mollifier) (d : ℝ)
    (ξ : NoiseSpace l → Ω → ℝ) (f : Plane → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∫ x in cell l, periodize l f x * stationaryHeatHeight η d 1 ξ t ω x

@[expose] public noncomputable def correctionPairing (η : Mollifier) (d : ℝ)
    (ξ : NoiseSpace l → Ω → ℝ) (f : Plane → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∫ x in cell l, periodize l f x * heatCorrection η d ξ t ω x

private theorem angularTransform_norm_bound {f : Plane → ℝ} (hf : Integrable f) (k : Plane) :
    ‖angularTransform f k‖ ≤ ∫ x, ‖f x‖ := by
  rw [Covariance.angularTransform_eq]
  refine norm_integral_le_of_norm_le hf.norm (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real, Covariance.phase_norm, mul_one]

private theorem linearPairing_series_data (η : Mollifier) {d : ℝ}
    (hd : d ∈ Ioc (0 : ℝ) 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {f : Plane → ℝ} (hfi : Integrable f)
    (hf : Function.support f ⊆ Metric.closedBall 0 (5/16))
    (hfper : Continuous (periodize l f)) (t : ℝ) :
    let a := fun m => angularTransform f (-angularFrequency l m)
    let X := fun m => heightCoefficient η d ξ 1 m t
    let V := fun m => fun ω => a m * X m ω
    (∀ m, MemLp (V m) 4 P) ∧ (∑' m, eLpNorm (V m) 4 P) < ⊤ ∧
      ∀ᵐ ω ∂P, HasSum (fun m => V m ω) (linearPairing η d ξ f t ω : ℂ) := by
  let a := fun m => angularTransform f (-angularFrequency l m)
  let X := fun m => heightCoefficient η d ξ 1 m t
  let V := fun m => fun ω => a m * X m ω
  have h := stationaryHeatFourierModes η Ω P l ξ hξ hl hlt d hd 1 one_pos
  obtain ⟨hLp, hsum, htime⟩ := h.2.2.2.2.1 4 (by norm_num) 0
  have he (m : Fin 2 → ℤ) (y : Plane) :
      Complex.exp (-(⟪angularFrequency l m, y⟫_ℝ : ℂ) * Complex.I) =
      character (-angularFrequency l m) y := by
    rw [character, inner_neg_left, Complex.ofReal_neg]
  simp only [he, ENNReal.ofReal_ofNat, pow_zero, ENNReal.ofReal_one, one_mul] at hLp hsum htime
  change (∀ r m, MemLp (heightCoefficient η d ξ 1 m r) 4 P) at hLp
  change (∑' m, eLpNorm (heightCoefficient η d ξ 1 m 0) 4 P) < ⊤ at hsum
  change (∀ m r, eLpNorm (heightCoefficient η d ξ 1 m r) 4 P =
    eLpNorm (heightCoefficient η d ξ 1 m 0) 4 P) at htime
  refine ⟨fun m => (hLp t m).const_mul _, ?_, ?_⟩
  · have hb (m : Fin 2 → ℤ) : eLpNorm (V m) 4 P ≤
        ENNReal.ofReal (∫ x, ‖f x‖) * eLpNorm (X m) 4 P := by
      have hsmul : eLpNorm (V m) 4 P ≤ ‖a m‖ₑ * eLpNorm (X m) 4 P := by
        change eLpNorm (a m • X m) 4 P ≤ _
        exact eLpNorm_const_smul_le
      refine hsmul.trans (mul_le_mul_left ?_ _)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (angularTransform_norm_bound hfi _)
    change (∑' m, eLpNorm (V m) 4 P) < ⊤
    refine (ENNReal.tsum_le_tsum hb).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simpa only [X, htime] using hsum)
  · filter_upwards [heightCoefficient_series_ae η hd hl hlt hξ t] with ω hω
    have hs := test_series_hasSum hl hlt hfper hf (fun m => X m ω) (angularFrequency l)
      (by simpa only [X, pow_zero, one_mul] using hω.1 0) hω.2
    exact hs.congr_fun fun m => mul_comm _ _

omit [IsProbabilityMeasure P] in
private theorem product_series_data {ι κ : Type*} [Countable ι] [Countable κ]
    {A : ι → Ω → ℂ} {B : κ → Ω → ℂ} {a b : Ω → ℂ}
    (hA : ∀ i, MemLp (A i) 4 P) (hB : ∀ j, MemLp (B j) 4 P)
    (hAs : (∑' i, eLpNorm (A i) 4 P) < ⊤) (hBs : (∑' j, eLpNorm (B j) 4 P) < ⊤)
    (ha : ∀ᵐ ω ∂P, HasSum (fun i => A i ω) (a ω))
    (hb : ∀ᵐ ω ∂P, HasSum (fun j => B j ω) (b ω)) :
    let U := fun u : ι × κ => fun ω => A u.1 ω * B u.2 ω
    (∀ u, MemLp (U u) 2 P) ∧ (∑' u, eLpNorm (U u) 2 P) < ⊤ ∧
      ∀ᵐ ω ∂P, HasSum (fun u => U u ω) (a ω * b ω) := by
  let : ENNReal.HolderTriple 4 4 2 := by
    have hh : Real.HolderTriple 4 4 2 := ⟨by norm_num, by norm_num, by norm_num⟩
    simpa only [ENNReal.ofReal_ofNat] using hh.ennrealOfReal
  let U := fun u : ι × κ => fun ω => A u.1 ω * B u.2 ω
  refine ⟨fun u => (hA u.1).fun_mul (hB u.2), ?_, ?_⟩
  · have h (u : ι × κ) : eLpNorm (U u) 2 P ≤ eLpNorm (A u.1) 4 P * eLpNorm (B u.2) 4 P :=
      eLpNorm_smul_le_mul_eLpNorm (hA u.1).aestronglyMeasurable (hB u.2).aestronglyMeasurable
    refine (ENNReal.tsum_le_tsum h).trans_lt ?_
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top hAs hBs
  · change ∀ᵐ ω ∂P, HasSum (fun u : ι × κ => A u.1 ω * B u.2 ω) (a ω * b ω)
    filter_upwards [ha, hb, summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 4)
      hAs.ne, summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 4) hBs.ne] with
      ω haω hbω hAsω hBsω
    exact HasSum.mul (f := fun i => A i ω) (g := fun j => B j ω) haω hbω
      (summable_mul_of_summable_norm (f := fun i => A i ω) (g := fun j => B j ω) hAsω hBsω)

/-- The Fourier expression for the expectation of the three tested factors
with the quadratic correction in the first factor. -/
public theorem tested_correction_mixed_moment (η : Mollifier) {d : ℝ}
    (hd : d ∈ Ioc (0 : ℝ) 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {f g h : Plane → ℝ}
    (hf : Function.support f ⊆ Metric.closedBall 0 (5/16))
    (hg : Function.support g ⊆ Metric.closedBall 0 (5/16))
    (hh : Function.support h ⊆ Metric.closedBall 0 (5/16))
    (hfp : Continuous (periodize l f)) (hgp : Continuous (periodize l g))
    (hhp : Continuous (periodize l h)) (hgi : Integrable g) (hhi : Integrable h)
    (t r₁ r₂ : ℝ) :
    let k := angularFrequency l
    HasSum (fun u : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
      (angularTransform f (k (u.1+u.2)) * angularTransform g (-k u.1) *
        angularTransform h (-k u.2)) *
      (∫ s in Iio t, pastFactor l (-u.1) (-u.2) (t-s) 0 *
        (modeCovariance η d l (-u.1) u.1 s r₁ * modeCovariance η d l (-u.2) u.2 s r₂)))
      ((∫ ω, correctionPairing η d ξ f t ω *
        (linearPairing η d ξ g r₁ ω * linearPairing η d ξ h r₂ ω) ∂P : ℝ) : ℂ) := by
  let k := angularFrequency l
  let A (m : Fin 2 → ℤ) := fun ω => angularTransform g (-k m) * heightCoefficient η d ξ 1 m r₁ ω
  let B (m : Fin 2 → ℤ) := fun ω => angularTransform h (-k m) * heightCoefficient η d ξ 1 m r₂ ω
  let Z := fun ω => (correctionPairing η d ξ f t ω : ℂ)
  have hZ : MemLp Z 2 P := heatCorrection_test_memLp η hd hl hlt hξ t hfp
  obtain ⟨hA, hAs, ha⟩ := linearPairing_series_data η hd hl hlt hξ hgi hg hgp r₁
  obtain ⟨hB, hBs, hb⟩ := linearPairing_series_data η hd hl hlt hξ hhi hh hhp r₂
  have ha' : ∀ᵐ ω ∂P, HasSum (fun m => A m ω) (linearPairing η d ξ g r₁ ω : ℂ) := ha
  have hb' : ∀ᵐ ω ∂P, HasSum (fun m => B m ω) (linearPairing η d ξ h r₂ ω : ℂ) := hb
  obtain ⟨hU, hUs, hu⟩ := product_series_data hA hB hAs hBs ha' hb'
  dsimp only
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_mul]
  have hie : (∫ ω, Z ω * ((linearPairing η d ξ g r₁ ω : ℂ) *
      (linearPairing η d ξ h r₂ ω : ℂ)) ∂P) =
      ∑' u : (Fin 2 → ℤ) × (Fin 2 → ℤ), ∫ ω, (A u.1 ω * B u.2 ω) * Z ω ∂P := by
    simp_rw [mul_comm (Z _)]
    exact Covariance.integral_mul_hasSum_two hU hUs hu hZ
  let F (u : (Fin 2 → ℤ) × (Fin 2 → ℤ)) := fun ω => (A u.1 ω * B u.2 ω) * Z ω
  have hFin (u : (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
      ‖∫ ω, F u ω ∂P‖ₑ ≤ eLpNorm (fun ω => A u.1 ω * B u.2 ω) 2 P * eLpNorm Z 2 P := by
    have hu₂ : MemLp (fun ω => A u.1 ω * B u.2 ω) 2 P := hU u
    have hi : Integrable (F u) P := hu₂.integrable_mul hZ
    have hL : (∫⁻ ω, ‖F u ω‖ₑ ∂P) ≤
        eLpNorm (fun ω => A u.1 ω * B u.2 ω) 2 P * eLpNorm Z 2 P := by
      rw [← eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable]
      exact eLpNorm_smul_le_mul_eLpNorm hu₂.aestronglyMeasurable hZ.aestronglyMeasurable
    exact (enorm_integral_le_lintegral_enorm _).trans hL
  have hsum : Summable (fun u => ∫ ω, F u ω ∂P) := by
    apply Summable.of_enorm
    apply ne_of_lt
    refine (ENNReal.tsum_le_tsum hFin).trans_lt ?_
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top hUs hZ.eLpNorm_lt_top
  change HasSum _ (∫ ω, Z ω * ((linearPairing η d ξ g r₁ ω : ℂ) *
    (linearPairing η d ξ h r₂ ω : ℂ)) ∂P)
  rw [hie]
  refine hsum.hasSum.congr_fun fun u => ?_
  let X := heightCoefficient η d ξ 1
  have he (ω : Ω) : (A u.1 ω * B u.2 ω) * Z ω =
      (angularTransform g (-k u.1) * angularTransform h (-k u.2)) *
        (Z ω * (X u.1 r₁ ω * X u.2 r₂ ω)) := by unfold A B X; ring
  simp_rw [F, he, integral_const_mul]
  have hq := integral_correction_test_modes η hd hl hlt hξ t hf hfp u.1 u.2 r₁ r₂
  change (∫ ω, Z ω * (X u.1 r₁ ω * X u.2 r₂ ω) ∂P) = _ at hq
  rw [hq]
  ring

end KPZ.Skew
