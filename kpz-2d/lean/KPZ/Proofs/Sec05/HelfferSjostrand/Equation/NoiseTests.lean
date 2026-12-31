module

public import KPZ.Proofs.Sec05.HelfferSjostrand.Equation.Cylinder
public import KPZ.Proofs.Sec05.HelfferSjostrand.Energy.Noise
import KPZ.Proofs.Sec05.HelfferSjostrand.Equation.JetMoments
import KPZ.Proofs.Foundations.Flow.Weak.WeightedNoise
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import KPZ.Proofs.Foundations.Noise.WhiteNoiseL2

/-!
# The noise after spatial testing

The increment in the tested height coordinates is centered. Its covariance is
linear in the elapsed time and its moments scale with the square root of that time.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal KPZ.Foundations.SemigroupDerivative

namespace KPZ.HelfferSjostrand.Equation

open Foundations Energy

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {m : ℕ}

/-- Each tested coordinate of a unit noise increment is a white-noise evaluation. -/
public theorem cylinder_unit_noise_test (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (e : Fin m → Plane → ℝ)
    (hc : ∀ i, Continuous (e i)) (hp : ∀ i, IsPeriodic l (e i)) (i : Fin m) :
    let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
    ∃ k : NoiseSpace l, (fun ω => cylinderReadout hl hlt e hc
      (stripNoise η d v ξ hl hlt 0 1 ω) i) =ᵐ[P] ξ k := by
  let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let Q : Measure Plane := volume.restrict (cell l)
  have hQ : IsFiniteMeasure Q := ⟨by
    rw [Measure.restrict_apply_univ, Tools.volume_cell_eq hl hlt]
    exact ENNReal.ofReal_lt_top⟩
  let f : Height := ⟨e i, hc i⟩
  obtain ⟨C, hC⟩ := Tools.bounded_of_periodic hl hlt (h := f) (hp i)
  have hC0 := (abs_nonneg (e i 0)).trans (hC 0)
  obtain ⟨k, _, hk, _, _⟩ := flowWeak_weighted_noise (Q := Q) hξ.toIsWhiteNoise η hd hv
    hdl hlt zero_le_one (q := fun _ => 1) measurable_const
    (ae_of_all _ fun _ => ⟨zero_le_one, le_rfl⟩) (x := id) measurable_id
    (hc i).measurable hC0 (ae_of_all _ hC)
  refine ⟨k, ?_⟩
  filter_upwards [hk, ae_stripNoise_apply (η := η) hd hv hdl hlt hξ zero_le_one] with ω hw hn
  rw [cylinderReadout_apply, hw]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change (stripNoise η d v ξ hl hlt 0 1 ω).1 x * e i x =
      e i x * noiseField η d v ξ 0 1 x ω
    rw [hn, mul_comm]

/-- The law of a noise increment of length `t - s` is the unit increment law scaled by
`√(t - s)`. -/
private theorem strip_map_scale (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) {s t : ℝ} (hst : s < t) :
    let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
    P.map (stripNoise η d v ξ hl hlt s t) =
      P.map (fun ω => Real.sqrt (t - s) • stripNoise η d v ξ hl hlt 0 1 ω) := by
  let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let Z := stripNoise η d v ξ hl hlt
  let b := Real.sqrt (t - s)
  let N (ω : Ω) := b⁻¹ • Z s t ω
  let S (u : PeriodicHeight l) := b • u
  have hm (r q : ℝ) : Measurable (Z r q) :=
    measurable_stripNoise_ambient hd hv hl hlt hξ.toIsWhiteNoise r q
  have hN : Measurable N := by
    change Measurable (b⁻¹ • Z s t)
    exact (hm s t).const_smul _
  have hS : Measurable S := (continuous_const_smul b).measurable
  have he : b ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hst)).ne'
  have hcomp : S ∘ N = Z s t := by
    funext ω
    change b • (b⁻¹ • Z s t ω) = _
    rw [smul_smul, mul_inv_cancel₀ he, one_smul]
  change P.map (Z s t) = P.map (S ∘ Z 0 1)
  rw [← hcomp, ← Measure.map_map hS hN, ← Measure.map_map hS (hm 0 1)]
  exact congrArg (Measure.map S) (normalized_stripNoise_law hd hv hdl hlt hξ hst)

/-- Expectations of measurable functions of the increment follow from its scaled law. -/
private theorem strip_integral_scale (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) {s t : ℝ} (hst : s < t)
    {f : PeriodicHeight l → ℝ} (hf : Measurable f) :
    let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
    ∫ ω, f (stripNoise η d v ξ hl hlt s t ω) ∂P =
      ∫ ω, f (Real.sqrt (t - s) • stripNoise η d v ξ hl hlt 0 1 ω) ∂P := by
  let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hm (r q : ℝ) : Measurable (stripNoise η d v ξ hl hlt r q) :=
    measurable_stripNoise_ambient hd hv hl hlt hξ.toIsWhiteNoise r q
  have hscaled : Measurable (fun ω => Real.sqrt (t - s) • stripNoise η d v ξ hl hlt 0 1 ω) :=
    (hm 0 1).const_smul (Real.sqrt (t - s))
  change (∫ ω, f (stripNoise η d v ξ hl hlt s t ω) ∂P) =
    ∫ ω, f (Real.sqrt (t - s) • stripNoise η d v ξ hl hlt 0 1 ω) ∂P
  rw [← integral_map (hm s t).aemeasurable hf.aestronglyMeasurable,
    ← integral_map hscaled.aemeasurable hf.aestronglyMeasurable,
    strip_map_scale hd hv hdl hlt hξ hst]

/-- Extended integrals of measurable functions of the increment follow from its scaled law. -/
private theorem strip_lintegral_scale (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) {s t : ℝ} (hst : s < t)
    {f : PeriodicHeight l → ℝ≥0∞} (hf : Measurable f) :
    let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
    ∫⁻ ω, f (stripNoise η d v ξ hl hlt s t ω) ∂P =
      ∫⁻ ω, f (Real.sqrt (t - s) • stripNoise η d v ξ hl hlt 0 1 ω) ∂P := by
  let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hm (r q : ℝ) : Measurable (stripNoise η d v ξ hl hlt r q) :=
    measurable_stripNoise_ambient hd hv hl hlt hξ.toIsWhiteNoise r q
  have hscaled : Measurable (fun ω => Real.sqrt (t - s) • stripNoise η d v ξ hl hlt 0 1 ω) :=
    (hm 0 1).const_smul (Real.sqrt (t - s))
  change (∫⁻ ω, f (stripNoise η d v ξ hl hlt s t ω) ∂P) =
    ∫⁻ ω, f (Real.sqrt (t - s) • stripNoise η d v ξ hl hlt 0 1 ω) ∂P
  rw [← lintegral_map hf (hm s t), ← lintegral_map hf hscaled,
    strip_map_scale hd hv hdl hlt hξ hst]

/-- Moment scaling for the finite linear observation of a noise increment. -/
public theorem lintegral_strip_observation_pow (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    {s t : ℝ} (hst : s < t) (p : ℕ) {n : ℕ} (L : PeriodicHeight l →L[ℝ] (Fin n → ℝ)) :
    let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
    ∫⁻ ω, ‖L (stripNoise η d v ξ hl hlt s t ω)‖ₑ ^ (2 * p) ∂P =
      ENNReal.ofReal ((t - s) ^ p) *
        ∫⁻ ω, ‖L (stripNoise η d v ξ hl hlt 0 1 ω)‖ₑ ^ (2 * p) ∂P := by
  let hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let Z (r t : ℝ) := stripNoise η d v ξ hl hlt r t
  have he : ‖Real.sqrt (t - s)‖ₑ ^ (2 * p) = ENNReal.ofReal ((t - s) ^ p) := by
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), pow_mul, Real.sq_sqrt (sub_nonneg.mpr hst.le)]
  change (∫⁻ ω, ‖L (Z s t ω)‖ₑ ^ (2 * p) ∂P) = _
  rw [strip_lintegral_scale (η := η) hd hv hdl hlt hξ hst
    (f := fun u => ‖L u‖ₑ ^ (2 * p)) (L.continuous.measurable.enorm.pow_const _)]
  simp only [map_smul, enorm_smul, mul_pow, he]
  exact lintegral_const_mul _ (((L.continuous.measurable.comp
    (measurable_stripNoise_ambient hd hv hl hlt hξ.toIsWhiteNoise 0 1)).enorm).pow_const _)

/-- A finite collection of white-noise evaluations has all moments. -/
public theorem lintegral_finite_whiteNoise (hξ : IsWhiteNoise l ξ P) {n : ℕ}
    (Z : Ω → Fin n → ℝ) (hZ : ∀ i, ∃ k : NoiseSpace l, (fun ω => Z ω i) =ᵐ[P] ξ k)
    (p : ℕ) : (∫⁻ ω, ‖Z ω‖ₑ ^ p ∂P) < ⊤ := by
  classical
  by_cases h0 : p = 0
  · simp [h0]
  rcases isEmpty_or_nonempty (Fin n) with ⟨hempty⟩ | ⟨hn⟩
  · have H (ω : Ω) : Z ω = 0 := Subsingleton.elim _ _
    simp only [H, enorm_zero, zero_pow h0, lintegral_zero, ENNReal.zero_lt_top]
  choose k hk using hZ
  let V (ω : Ω) (i : Fin n) := ξ (k i) ω
  have he : Z =ᵐ[P] V := (ae_all_iff.2 hk).mono fun _ hw => funext hw
  rw [lintegral_congr_ae (he.mono fun ω hω => by rw [hω])]
  have hI (i : Fin n) : ∫⁻ ω, ‖V ω i‖ₑ ^ p ∂P < ⊤ := by
    have H := ((hξ.isGaussianProcess.hasGaussianLaw_eval (k i)).memLp
      (p := (p : ℝ≥0∞)) (by simp)).integrable_norm_pow'
    have h := H.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm] at h
    simpa only [V, ← ofReal_norm, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
      ENNReal.ofReal_pow (norm_nonneg _) _] using h
  have hm (i : Fin n) : Measurable (fun ω => ‖V ω i‖ₑ ^ p) :=
    (Noise.measurable_eval hξ (k i)).enorm.pow_const _
  refine (lintegral_mono fun ω => enorm_pi_pow_le_sum (V ω) p).trans_lt ?_
  rw [lintegral_finsetSum _ (fun i _ => hm i)]
  exact ENNReal.sum_lt_top.mpr fun i _ => hI i

/-- The tested noise increment is centered and its covariance is `t - s` times the covariance of
the tested unit increment. -/
public theorem strip_observation_mean_cov (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) {s t : ℝ} (hst : s < t)
    {n : ℕ} (L : PeriodicHeight l →L[ℝ] (Fin n → ℝ))
    (hmean : let hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
      ∀ i, ∫ ω, L (stripNoise η d v ξ hl hlt 0 1 ω) i ∂P = 0) :
    let hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
    (∀ i, ∫ ω, L (stripNoise η d v ξ hl hlt s t ω) i ∂P = 0) ∧
    ∀ i j, ∫ ω, L (stripNoise η d v ξ hl hlt s t ω) i *
        L (stripNoise η d v ξ hl hlt s t ω) j ∂P =
      (t - s) * ∫ ω, L (stripNoise η d v ξ hl hlt 0 1 ω) i *
        L (stripNoise η d v ξ hl hlt 0 1 ω) j ∂P := by
  let hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let Z (r t : ℝ) := stripNoise η d v ξ hl hlt r t
  have hm (i : Fin n) : Measurable (fun u => L u i) :=
    (continuous_apply i).measurable.comp L.continuous.measurable
  constructor
  · intro i
    change (∫ ω, L (Z s t ω) i ∂P) = 0
    rw [strip_integral_scale (η := η) hd hv hdl hlt hξ hst (hm i)]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul, hmean, mul_zero]
  · intro i j
    change (∫ ω, L (Z s t ω) i * L (Z s t ω) j ∂P) = _
    rw [strip_integral_scale (η := η) hd hv hdl hlt hξ hst
      (f := fun u => L u i * L u j) ((hm i).mul (hm j))]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    have H (x y : ℝ) : Real.sqrt (t - s) * x * (Real.sqrt (t - s) * y) =
        (t - s) * (x * y) := by
      calc
        _ = Real.sqrt (t - s) ^ 2 * (x * y) := by ring
        _ = _ := by rw [Real.sq_sqrt (sub_nonneg.mpr hst.le)]
    simp_rw [H, integral_const_mul]

end KPZ.HelfferSjostrand.Equation
