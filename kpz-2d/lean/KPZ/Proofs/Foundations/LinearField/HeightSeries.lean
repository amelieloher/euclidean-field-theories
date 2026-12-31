module

public import KPZ.Proofs.Foundations.LinearField.NoiseSeries
import KPZ.Proofs.Foundations.LinearField.SmoothSeries
import KPZ.Proofs.Foundations.Flow.Basic.Reconstruction
import KPZ.Proofs.Foundations.Noise.WhiteNoiseL2
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! Reconstruction of the stationary height from its random Fourier series. -/

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal

namespace KPZ.Foundations.LinearField

variable {l : ℝ≥0∞} {N : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : NoiseSpace l → Ω → ℝ}

public theorem modeNoise_zero_ae (hξ : IsWhiteNoise l ξ P) (η : Mollifier) (d : ℝ)
    (hl : 0 < l) (hlt : l < ⊤) (hN : 0 < N) (t : ℝ) :
    modeNoise η d hl hlt hN ξ 0 t =ᵐ[P] 0 := by
  have ht (b : Bool) : modeTest η d hl hlt hN 0 t b = 0 := by
    apply Lp.ext
    filter_upwards [modeTest_ae η d hl hlt hN 0 t b, Lp.coeFn_zero ℝ 2 (spaceTimeMeasure l)]
      with p hp hz
    rw [hz, hp]
    cases b <;> simp [modeProfile]
  have h0 : ∀ᵐ ω ∂P, ξ 0 ω = 0 := by
    filter_upwards [Noise.whiteNoiseToL2_ae_eval hξ 0, Lp.coeFn_zero ℝ 2 P] with ω hω hz
    rw [map_zero] at hω
    exact hω.symm.trans hz
  filter_upwards [h0] with ω hω
  apply Complex.ext <;> simp [modeNoise, ht, hω]

public theorem ae_weighted_modeNoise_summable [IsProbabilityMeasure P]
    (hξ : IsWhiteNoise l ξ P) (η : Mollifier)
    {d : ℝ} (hd : 0 < d) (hl : 0 < l) (hlt : l < ⊤) (hN : 0 < N) (t : ℝ) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, Summable (fun m =>
      (1 + ‖angularFrequency l m‖) ^ j * ‖modeNoise η d hl hlt hN ξ m t ω‖) := by
  apply ae_all_iff.2
  intro j
  let Z (m : Fin 2 → ℤ) := modeNoise η d hl hlt hN ξ m t
  let w (m : Fin 2 → ℤ) := (1 + ‖angularFrequency l m‖) ^ j
  have hw (m : Fin 2 → ℤ) : 0 ≤ w m := by dsimp only [w]; positivity
  have h := (weighted_modeNoise_norm hξ η hd hl hlt hN (q := 1) le_rfl ENNReal.one_ne_top j t).2
  have h' : (∑' m, eLpNorm (w m • Z m) 1 P) ≠ ⊤ := by
    simp only [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (hw _), w, Z]
    exact h.ne
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl h'] with ω hω
  simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (hw _), w, Z] using hω

/-- At each time the defined height agrees almost surely with the whole spatial series. -/
public theorem height_series_ae [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P)
    (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hN : 0 < N) (t : ℝ) :
    let hl₀ : 0 < l := lt_of_lt_of_le zero_lt_one hl
    ∀ᵐ ω ∂P, ∀ x, stationaryHeatHeight η d N ξ t ω x =
      ∑' m, (modeNoise η d hl₀ hlt hN ξ m t ω * character (angularFrequency l m) x).re := by
  classical
  dsimp only
  let hl₀ : 0 < l := lt_of_lt_of_le zero_lt_one hl
  have he (n : ℕ) := noise_profile_hasSum hξ η hd hd₁ hl hlt hN t (denseSeq Plane n)
  filter_upwards [ae_all_iff.2 he, ae_weighted_modeNoise_summable hξ η hd hl₀ hlt hN t]
    with ω hω hs
  let Z (m : Fin 2 → ℤ) := modeNoise η d hl₀ hlt hN ξ m t ω
  let f (x : Plane) := ∑' m, (Z m * character (angularFrequency l m) x).re
  have hf : Continuous f := (real_series_smooth hl₀ hlt Z hs).1.continuous
  rw [stationaryHeatHeight]
  have hheight : toHeight (fun x =>
      if h : MemLp (stationaryHeatProfile η d l N t x) 2 (spaceTimeMeasure l) then
        ξ (h.toLp _) ω else 0) = toHeight f := by
    apply FlowProof.toHeight_congr_dense
    intro n
    rw [dite_eq_left (profile_memLp η hd hd₁ hl hlt hN t _)]
    exact (hω n).tsum_eq.symm
  rw [hheight, toHeight_of_continuous hf]
  exact fun _ => rfl

public theorem height_regular_ae [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P)
    (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hN : 0 < N) (t : ℝ) :
    ∀ᵐ ω ∂P, IsPeriodic l (stationaryHeatHeight η d N ξ t ω) ∧
      cellMean l (stationaryHeatHeight η d N ξ t ω) = 0 ∧
      ContDiff ℝ (⊤ : ℕ∞) (stationaryHeatHeight η d N ξ t ω : Plane → ℝ) := by
  let hl₀ : 0 < l := lt_of_lt_of_le zero_lt_one hl
  filter_upwards [height_series_ae hξ η hd hd₁ hl hlt hN t,
    ae_weighted_modeNoise_summable hξ η hd hl₀ hlt hN t, modeNoise_zero_ae hξ η d hl₀ hlt hN t]
    with ω hω hs hz
  rw [funext hω]
  refine ⟨(real_series_smooth hl₀ hlt _ hs).2.1, ?_, (real_series_smooth hl₀ hlt _ hs).1⟩
  apply real_series_mean hl₀ hlt _ _ hz
  simpa only [pow_zero, one_mul] using hs 0

public theorem height_eval_ae [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P)
    (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hN : 0 < N) (t : ℝ) (x : Plane) :
    (fun ω => stationaryHeatHeight η d N ξ t ω x) =ᵐ[P]
      ξ ((profile_memLp η hd hd₁ hl hlt hN t x).toLp _) := by
  filter_upwards [height_series_ae hξ η hd hd₁ hl hlt hN t,
    noise_profile_hasSum hξ η hd hd₁ hl hlt hN t x] with ω hω hs
  exact (hω x).trans hs.tsum_eq

end KPZ.Foundations.LinearField
