module

public import Phi44.Proofs.P1.OU.SpectralHeatWeightedEnergy
public import Phi44.Proofs.P1.OU.LinearGaussianLaw
import Phi44.Proofs.S1011.Cov.MomentumGeometry
import Phi44.Proofs.P1.OU.MovingNoiseLimit

/-!
# The two parts of the continuum mild variance

The positive-time spectral energy is the space-time white noise
variance. The negative-time energy equals the initial free-field
variance after the fluctuation-dissipation factor is included.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped FourierTransform

namespace Phi44.Proofs

/-- The standard Fourier transform of a real Schwartz test. -/
@[expose] public noncomputable def ouRealSchwartzFourier : SchwartzTestFn →L[ℝ] SchwartzMap Space ℂ :=
  (FourierTransform.fourierCLM ℝ (SchwartzMap Space ℂ)).comp
    (SchwartzMap.postcompCLM Complex.ofRealCLM)

/-- Plancherel for real Schwartz tests in the standard Fourier convention. -/
public theorem ou_real_schwartz_plancherel (h : SchwartzTestFn) :
    (∫ x, h x ^ 2) = ∫ p, ‖ouRealSchwartzFourier h p‖ ^ 2 := by
  symm
  change (∫ p, ‖(𝓕 (h.postcompCLM Complex.ofRealCLM)) p‖ ^ 2) = _
  simpa only [SchwartzMap.postcompCLM_apply,
    Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      SchwartzMap.integral_norm_sq_fourier (h.postcompCLM Complex.ofRealCLM)

/-- The angular Fourier norm of momentum equals the standard symbol
evaluated at the associated frequency. -/
public theorem ou_real_fourier_frequency (h : SchwartzTestFn) (p : Space) :
    let q : Fin 4 → ℝ := (2 * Real.pi) • WithLp.ofLp p
    ouRealSchwartzFourier h p = ouAngularFourier h q ∧ euclidNorm q ^ 2 = ouHeatSymbol4 p := by
  intro q
  have he : (2 * Real.pi)⁻¹ • (WithLp.toLp 2 q : Space) = p := by
    change (2 * Real.pi)⁻¹ • ((2 * Real.pi) • p) = p
    rw [smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
  have hn : ‖p‖ = euclidNorm (WithLp.ofLp p) := by
    rw [EuclideanSpace.norm_eq]
    simp only [euclidNorm, Real.norm_eq_abs, sq_abs]
  constructor
  · rw [ouAngularFourier, he]
    rfl
  · rw [show q = (2 * Real.pi) • WithLp.ofLp p from rfl, covariance_euclidNorm_smul,
      abs_of_pos Real.two_pi_pos, ← hn, mul_pow, ouHeatSymbol4]

/-- At positive times, the frequency-space energy is the energy of
the summed moving noise tests. -/
public theorem ou_spectral_positive_mild_energy {ι : Type*} (J : Finset ι)
    (κ : ℝ) (t : ι → ℝ) (f : ι → SchwartzTestFn) (v : ι → ℝ → SchwartzTestFn)
    (hvC : ∀ j ∈ J, Continuous (v j))
    (hv : ∀ j ∈ J, ∀ u q, ouAngularFourier (v j u) q =
      (Real.exp (-u * euclidNorm q ^ 2) : ℂ) * ouAngularFourier (f j) q) :
    let W := ∑ j ∈ J, ouMovingNoise 0 (t j) (fun s => v j (κ * (t j - s)))
    let U := ouSpectralHeat J κ t (fun j => ouRealSchwartzFourier (f j))
    (∫ z, W z ^ 2 ∂continuumNoiseIntensity) = ∫ s in Ioi 0, ∫ p, ‖U s p‖ ^ 2 := by
  classical
  intro W U
  have hW : MemLp W 2 continuumNoiseIntensity := by
    rw [show W = (fun z => ∑ j ∈ J,
      ouMovingNoise 0 (t j) (fun s => v j (κ * (t j - s))) z) from by
      funext z
      simp only [W, Finset.sum_apply]]
    apply memLp_finsetSum
    intro j hj
    exact ou_moving_noise_memLp ((hvC j hj).comp
      ((continuous_const.sub continuous_id).const_mul κ)).continuousOn
  have hWi : Integrable (fun z => W z ^ 2) continuumNoiseIntensity :=
    (memLp_two_iff_integrable_sq hW.aestronglyMeasurable).mp hW
  rw [continuumNoiseIntensity, integral_prod _ hWi, ← setIntegral_congr_set Ioi_ae_eq_Ici]
  have he : ∀ᵐ s ∂(volume : Measure ℝ), ∀ j ∈ J, s ≠ t j :=
    (eventually_all_finset J).mpr fun j _ => volume.ae_ne (t j)
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae he, ae_restrict_mem measurableSet_Ioi] with s hs hpos
  let w : SchwartzTestFn := ∑ j ∈ J.filter (fun j => s < t j), v j (κ * (t j - s))
  have hW' (x : Space) : W (s, x) = w x := by
    simp only [W, w, Finset.sum_apply, sum_apply, Finset.sum_filter, ouMovingNoise]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hs' : s ≤ t j ↔ s < t j := (le_iff_lt_or_eq).trans (or_iff_left (hs j hj))
    have hpos' : 0 < s := hpos
    by_cases hsj : s < t j
    · have hmem : (s, x) ∈ Ioc 0 (t j) ×ˢ (univ : Set Space) :=
        ⟨⟨hpos', hsj.le⟩, mem_univ _⟩
      rw [indicator_of_mem hmem, ite_eq_left hsj]
    · have hmem : (s, x) ∉ Ioc 0 (t j) ×ˢ (univ : Set Space) := fun h => hsj (hs'.mp h.1.2)
      rw [indicator_of_notMem hmem, ite_eq_right hsj, zero_apply]
  have hU (p : Space) : U s p = ouRealSchwartzFourier w p := by
    simp only [U, ouSpectralHeat, w, map_sum, sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    by_cases hsj : s < t j
    · simp only [ouBackwardHeatCoeff, ite_eq_left hsj]
      have hh := ou_heat_orbit_spectral (f j) (v j (κ * (t j - s))) _
        (hv j hj _) p
      change (Real.exp (-(κ * ouHeatSymbol4 p) * (t j - s)) : ℂ) *
        (𝓕 ((f j).postcompCLM Complex.ofRealCLM)) p =
          (𝓕 ((v j (κ * (t j - s))).postcompCLM Complex.ofRealCLM)) p
      rw [hh]
      congr 3
      ring
    · simp only [ite_eq_right hsj, ouBackwardHeatCoeff, Complex.ofReal_zero, zero_mul, map_zero, zero_apply]
  simp_rw [hW', hU]
  exact ou_real_schwartz_plancherel w

/-- Integrating the heat profile before time zero yields the inverse
Laplacian weight of the initial test. -/
public theorem ou_spectral_negative_mild_energy {ι : Type*} (J : Finset ι)
    {κ : ℝ} (hκ : 0 < κ) (t : ι → ℝ) (f : ι → SchwartzTestFn) (v : ι → ℝ → SchwartzTestFn)
    (ht : ∀ j ∈ J, 0 ≤ t j)
    (hv : ∀ j ∈ J, ∀ u q, ouAngularFourier (v j u) q =
      (Real.exp (-u * euclidNorm q ^ 2) : ℂ) * ouAngularFourier (f j) q)
    :
    let a := ∑ j ∈ J, v j (κ * t j)
    let U := ouSpectralHeat J κ t (fun j => ouRealSchwartzFourier (f j))
    (∫ s in Iio 0, ∫ p, ‖U s p‖ ^ 2) =
      (2 * κ)⁻¹ * ∫ p, ‖ouRealSchwartzFourier a p‖ ^ 2 / ouHeatSymbol4 p := by
  intro a U
  have hNeg (s : ℝ) (hs : s < 0) (p : Space) :
      U s p = (Real.exp (κ * ouHeatSymbol4 p * s) : ℂ) * ouRealSchwartzFourier a p := by
    simp only [U, ouSpectralHeat, a, map_sum, sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have he := ou_heat_orbit_spectral (f j) (v j (κ * t j)) _ (hv j hj _) p
    change (ouBackwardHeatCoeff (κ * ouHeatSymbol4 p) (t j) s : ℂ) *
      (𝓕 ((f j).postcompCLM Complex.ofRealCLM)) p =
        (Real.exp (κ * ouHeatSymbol4 p * s) : ℂ) *
          (𝓕 ((v j (κ * t j)).postcompCLM Complex.ofRealCLM)) p
    rw [he, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, ouBackwardHeatCoeff,
      ite_eq_left (hs.trans_le (ht j hj))]
    congr 3
    ring
  have hTime : ∀ᵐ p : Space ∂volume, (∫ s in Iio 0, ‖U s p‖ ^ 2) =
      (2 * κ)⁻¹ * (‖ouRealSchwartzFourier a p‖ ^ 2 / ouHeatSymbol4 p) := by
    filter_upwards [volume.ae_ne (0 : Space)] with p hp
    have hz : (∫ s in Iio 0, ‖U s p‖ ^ 2) =
        ∫ s in Iio 0, Real.exp ((2 * (κ * ouHeatSymbol4 p)) * s) * ‖ouRealSchwartzFourier a p‖ ^ 2 := by
      apply setIntegral_congr_fun measurableSet_Iio
      intro s hs
      change ‖U s p‖ ^ 2 = Real.exp ((2 * (κ * ouHeatSymbol4 p)) * s) * ‖ouRealSchwartzFourier a p‖ ^ 2
      rw [hNeg s hs, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
        ← Real.exp_nat_mul]
      congr 2
      ring
    rw [hz, integral_mul_const, setIntegral_congr_set Iio_ae_eq_Iic]
    have hSym : 0 < ouHeatSymbol4 p := by unfold ouHeatSymbol4; positivity
    rw [integral_exp_mul_Iic (by positivity), mul_zero, Real.exp_zero]
    ring
  let I := (volume : Measure ℝ).restrict (Iio (0 : ℝ))
  have hI : Integrable (fun z : ℝ × Space => ‖U z.1 z.2‖ ^ 2) (I.prod volume) :=
    (ou_spectral_heat_energy_integrable_all J hκ t _).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  rw [integral_integral_swap hI, ← integral_const_mul]
  exact integral_congr_ae hTime

end Phi44.Proofs
