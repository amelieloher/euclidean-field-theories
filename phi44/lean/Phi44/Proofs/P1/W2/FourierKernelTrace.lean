module

public import Phi44.Proofs.P1.W2.KernelTrace
public import Phi44.Proofs.P1.W2.FourierTrace
import Phi44.Proofs.P1.W2.PeriodicWindow

/-! Construction of the localized covariance factor from angular plane waves
and their weighted Fourier bounds (paper lines 3397–3403). -/

public noncomputable section

open MeasureTheory FourierTransform WithLp
open scoped ENNReal ComplexConjugate RealInnerProductSpace

namespace Phi44.Proofs.W2

open Phi44.Proofs.GFF

universe u

local notation "E" => E4
local notation "kappa" => (2 * Real.pi)

private theorem kappa_pos : 0 < kappa := by positivity

theorem measurable_fourier_family {F : E → E → ℂ}
    (hm : Measurable (Function.uncurry F)) :
    Measurable (fun z : E × E => (𝓕 (F z.1)) z.2) := by
  simp_rw [fourier_as_wave]
  let P := (E × E) × E
  have hp : Continuous (fun z : P => wave (-z.1.2) z.2) := by
    unfold wave
    have hc : Continuous (fun z : P => ⟪z.2, -z.1.2⟫) :=
      continuous_snd.inner (continuous_snd.comp continuous_fst).neg
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (hc.const_mul kappa)).const_mul _)
  have he : Measurable (fun z : P => F z.1.1 z.2 * wave (-z.1.2) z.2) :=
    (hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul hp.measurable
  exact (he.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure E))).measurable

private theorem fourier_rescaled_conj (F : E → ℂ) (ξ : E) :
    (𝓕 fun z => conj (F (kappa⁻¹ • z))) (-ξ) =
      (kappa ^ 4 : ℝ) • conj ((𝓕 F) (kappa • ξ)) := by
  rw [fourier_as_wave, fourier_as_wave, ← integral_conj]
  have hw (z : E) : conj (wave (-(kappa • ξ)) z) = wave ξ (kappa • z) := by
    rw [wave, wave, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      inner_neg_right, inner_smul_right, inner_smul_left, RCLike.conj_to_real]
    congr 1
    push_cast
    ring
  have he (z : E) : conj (F z * wave (-(kappa • ξ)) z) =
      conj (F z) * wave ξ (kappa • z) := by rw [map_mul, hw]
  simp_rw [he, neg_neg]
  have hh (z : E) : wave ξ (kappa • (kappa⁻¹ • z)) = wave ξ z := by
    rw [smul_smul, mul_inv_cancel₀ kappa_pos.ne', one_smul]
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E)
    (fun z => conj (F z) * wave ξ (kappa • z)) kappa_pos.le
  simpa only [hh, finrank_euclideanSpace_fin] using h

private def angularKernel (s : ℝ) (F : E → E → ℂ) (p ξ : E) : ℂ :=
  ((kappa ^ 4 * traceWeight (-s) ξ : ℝ) : ℂ) * conj ((𝓕 (F (kappa • p))) (kappa • ξ))

private theorem measurable_angularKernel (s : ℝ) {F : E → E → ℂ}
    (hm : Measurable (Function.uncurry F)) : Measurable (Function.uncurry (angularKernel s F)) := by
  let d (z : E × E) := (kappa • z.1, kappa • z.2)
  have hd : Measurable d := (measurable_fst.const_smul kappa).prodMk (measurable_snd.const_smul kappa)
  let a (z : E × E) := ((kappa ^ 4 * traceWeight (-s) z.2 : ℝ) : ℂ)
  have ha : Measurable a := by unfold a traceWeight; fun_prop
  let b (z : E × E) := (𝓕 (F z.1)) z.2
  have hb : Measurable b := measurable_fourier_family hm
  have hc : Measurable (fun z => conj (b (d z))) :=
    Complex.conjCLE.continuous.measurable.comp (hb.comp hd)
  change Measurable (fun z => a z * conj (b (d z)))
  exact ha.mul hc

private theorem memLp_two_of_kernelIntegral {f : E → ℂ} (hm : Measurable f)
    (h : (∫⁻ ξ, ‖f ξ‖ₑ ^ 2) < ⊤) : MemLp f 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  refine ⟨hm.aestronglyMeasurable.norm.pow _, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have he (z : ℂ) : ‖‖z‖ ^ 2‖ₑ = ‖z‖ₑ ^ 2 := by
    rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simpa only [he] using h

private theorem measurable_kernelRow {F : E → E → ℂ} (hm : Measurable (Function.uncurry F)) (p : E) :
    Measurable (F p) :=
  hm.comp (measurable_const.prodMk measurable_id)

private theorem angularKernel_bounds {F : E → E → ℂ}
    (hm : Measurable (Function.uncurry F)) {s B : ℝ}
    (hrow : ∀ q, (∫⁻ ξ, windowWeight (-s) ξ * ‖(𝓕 (F q)) ξ‖ₑ ^ 2) < ⊤)
    (henergy : (∫⁻ q, ∫⁻ ξ, windowWeight (-s) ξ * ‖(𝓕 (F q)) ξ‖ₑ ^ 2) ≤ ENNReal.ofReal B) :
    Measurable (Function.uncurry (angularKernel s F)) ∧
      (∀ p, MemLp (angularKernel s F p) 2 volume) ∧
      (∫⁻ p, ∫⁻ ξ, ‖angularKernel s F p ξ‖ₑ ^ 2) ≤ ENNReal.ofReal B := by
  let c := kappa ^ 4
  have hc : 0 < c := pow_pos kappa_pos _
  let K := angularKernel s F
  have hs₀ (s' : ℝ) (ξ : E) : 0 ≤ traceWeight s' ξ := by unfold traceWeight; positivity
  have hmK : Measurable (Function.uncurry K) := measurable_angularKernel s hm
  let J (q : E) := ∫⁻ ξ, windowWeight (-s) ξ * ‖(𝓕 (F q)) ξ‖ₑ ^ 2
  have he (p ξ : E) :
      ‖K p ξ‖ₑ ^ 2 = ENNReal.ofReal (c ^ 2) *
        (windowWeight (-s) (kappa • ξ) * ‖(𝓕 (F (kappa • p))) (kappa • ξ)‖ₑ ^ 2) := by
    change ‖((c * traceWeight (-s) ξ : ℝ) : ℂ) * conj ((𝓕 (F (kappa • p))) (kappa • ξ))‖ₑ ^ 2 = _
    rw [enorm_mul, mul_pow, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hc.le (hs₀ _ _)),
      ← ENNReal.ofReal_pow (mul_nonneg hc.le (hs₀ _ _)), mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
      mul_assoc, ← ofReal_norm (conj _), Complex.norm_conj, ofReal_norm]
    have hWsq : traceWeight (-s) ξ ^ 2 = (1 + ‖kappa • ξ‖ ^ 2) ^ (-s) := by
      rw [traceWeight, ← Real.rpow_mul_natCast (by positivity)]
      congr 1
      norm_num
    rw [hWsq, windowWeight]
  have hcInv : ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (kappa⁻¹ ^ 4) = ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    unfold c
    field_simp
  have hrowK (p : E) : (∫⁻ ξ, ‖K p ξ‖ₑ ^ 2) = ENNReal.ofReal c * J (kappa • p) := by
    let V (x : E) := windowWeight (-s) x * ‖(𝓕 (F (kappa • p))) x‖ₑ ^ 2
    have hv (ξ : E) : ‖K p ξ‖ₑ ^ 2 = ENNReal.ofReal (c ^ 2) * V (kappa • ξ) := he p ξ
    have hwm : Measurable (windowWeight (-s) : E → ℝ≥0∞) := by unfold windowWeight; fun_prop
    have hVm : Measurable V := hwm.mul
      ((((measurable_fourier_family hm).comp (measurable_const.prodMk measurable_id)).enorm).pow_const 2)
    simp_rw [hv]
    have hh : Measurable (fun ξ : E => V (kappa • ξ)) := hVm.comp (measurable_id.const_smul kappa)
    rw [lintegral_const_mul _ hh, lintegral_angular_scale V,
      ← mul_assoc, hcInv]
  have hrowLp (p : E) : MemLp (K p) 2 volume :=
    memLp_two_of_kernelIntegral (measurable_kernelRow hmK p)
      ((hrowK p).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hrow (kappa • p))))
  have henergyK : (∫⁻ p, ∫⁻ ξ, ‖K p ξ‖ₑ ^ 2) ≤ ENNReal.ofReal B := by
    have hmJ : Measurable J := by
      have hw : Measurable (windowWeight (-s) : E → ℝ≥0∞) := by unfold windowWeight; fun_prop
      exact ((hw.comp measurable_snd).mul ((measurable_fourier_family hm).enorm.pow_const 2)).lintegral_prod_right
    have hh : ENNReal.ofReal c * ENNReal.ofReal (kappa⁻¹ ^ 4) = 1 := by
      rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_one]
      congr 1
      unfold c
      field_simp
    simp_rw [hrowK]
    have hJ' : Measurable (fun p : E => J (kappa • p)) := hmJ.comp (measurable_id.const_smul kappa)
    rw [lintegral_const_mul _ hJ', lintegral_angular_scale J,
      ← mul_assoc, hh, one_mul]
    exact henergy
  exact ⟨hmK, hrowLp, henergyK⟩

private theorem angularKernel_test {F : E → E → ℂ} (hi : ∀ q, Integrable (F q))
    (s : ℝ) (p : E) {Q : Set (Fin 4 → ℝ)} (u : TestFn Q) :
    (∫ ξ, angularKernel s F p ξ * traceTestFrequency s Q u ξ) =
      ∫ x : E, conj (F (kappa • p) (kappa⁻¹ • x)) * (u (ofLp x) : ℂ) := by
  have hU : Integrable (fun x => conj (F (kappa • p) (kappa⁻¹ • x))) :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hi _)).comp_smul (inv_ne_zero kappa_pos.ne')
  have hp' := paired_testFourier u hU
  refine (integral_congr_ae ?_).trans hp'.symm
  filter_upwards [traceTestFrequency_ae s u] with ξ hξ
  rw [hξ, fourier_rescaled_conj, Complex.real_smul]
  have hw : traceWeight (-s) ξ * traceWeight s ξ = 1 := by
    unfold traceWeight
    rw [← Real.rpow_add (by positivity), show -s / 2 + s / 2 = 0 by ring, Real.rpow_zero]
  dsimp only [angularKernel]
  push_cast
  have hw' : (traceWeight (-s) ξ : ℂ) * (traceWeight s ξ : ℂ) = 1 := by exact_mod_cast hw
  have hk : (↑(traceWeight (-s) ξ) : ℂ) * ↑(traceWeight s ξ) = 1 := hw'
  generalize ((2 * (Real.pi : ℂ)) ^ 4) = c
  generalize conj ((𝓕 (F (kappa • p))) (kappa • ξ)) = z
  generalize fourierR4 u (ofLp (kappa • ξ)) = w
  calc
    _ = c * z * w * ((traceWeight (-s) ξ : ℂ) * (traceWeight s ξ : ℂ)) := by ring
    _ = _ := by rw [hk, mul_one]


/-- The windowed waves define a covariance factor with the expected
kernel-trace bound and the exact Fourier pairing against a test function. -/
theorem exists_fourierKernelTrace {F : E → E → ℂ}
    (hm : Measurable (Function.uncurry F)) (hi : ∀ q, Integrable (F q))
    {s B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ q, (∫⁻ ξ, windowWeight (-s) ξ * ‖(𝓕 (F q)) ξ‖ₑ ^ 2) < ⊤)
    (henergy : (∫⁻ q, ∫⁻ ξ, windowWeight (-s) ξ * ‖(𝓕 (F q)) ξ‖ₑ ^ 2) ≤ ENNReal.ofReal B) :
    ∃ A : Frequency →L[ℝ] Frequency,
      (∀ {Q : Set (Fin 4 → ℝ)} (u : TestFn Q),
        ⇑(A (traceTestFrequency s Q u)) =ᵐ[(volume : Measure E)]
          fun p : E => ∫ x : E, conj (F (kappa • p) (kappa⁻¹ • x)) * (u (ofLp x) : ℂ)) ∧
      ∀ {ι : Type u} [Countable ι] (e : HilbertBasis ι ℝ Frequency),
        Summable (fun i => ‖A.adjoint (e i)‖ ^ 2) ∧
        ∑' i, ‖A.adjoint (e i)‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * B) := by
  obtain ⟨hmK, hrowLp, henergyK⟩ := angularKernel_bounds (F := F) (s := s) (B := B) hm hrow henergy
  have hk := @exists_kernelTrace.{u} (angularKernel s F) hmK hrowLp B hB henergyK
  rcases hk with ⟨A, hA, hsA⟩
  refine ⟨A, ?_, ?_⟩
  · intro Q u
    exact (hA (traceTestFrequency s Q u)).mono fun p hp =>
      Eq.trans hp (angularKernel_test (F := F) hi s p (Q := Q) u)
  · intro ι hι e
    exact hsA e

end Phi44.Proofs.W2
