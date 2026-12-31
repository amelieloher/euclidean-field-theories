module

public import Phi44.Defs.P1.Continuum
public import Phi44.Defs.P1.GaussianCoupling
public import Phi44.Statements.Foundations.P1.ContinuumGFF
import Phi44.Proofs.P1.W2.CommonNoiseTests
import Phi44.Proofs.P1.W2.GaussianTraceCost
import Phi44.Proofs.P1.W2.CubeWindow
import Phi44.Proofs.P1.W2.CellIntegral
import Phi44.Defs.P1.Sanity
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Quadratic cost of the lattice-to-continuum coupling of the two free
fields on one white noise (paper lines 3395–3405). -/

public noncomputable section

open MeasureTheory FourierTransform WithLp
open scoped ENNReal ComplexConjugate RealInnerProductSpace SchwartzMap

namespace Phi44.Proofs.W2

open Phi44.Proofs.GFF

universe u

local notation "E" => E4
local notation "X" => Fin 4 → ℝ

local instance instContinuumCost1 : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

private theorem fourier_const_smul_real (a : ℝ) (F : E → ℂ) (ξ : E) :
    (𝓕 fun z => a • F z) ξ = a • (𝓕 F) ξ := by
  simp only [fourier_as_wave, smul_mul_assoc, integral_smul]

private theorem integrable_windowed (θ V : E → ℂ) (hθ : Continuous θ)
    (hc : HasCompactSupport θ) (hm : Measurable V) (hb : ∃ K : ℝ, ∀ z, ‖V z‖ ≤ K) :
    Integrable (fun z => θ z * V z) := by
  obtain ⟨K, hK⟩ := hb
  have hi : Integrable θ := hθ.integrable_of_hasCompactSupport hc
  simpa only [mul_comm] using hi.bdd_mul hm.aestronglyMeasurable
    (Filter.Eventually.of_forall hK)

private theorem exists_scaledTrace {θ : E → ℂ} (hθ : Continuous θ) (hc : HasCompactSupport θ)
    {V : E → E → ℂ} (hm : Measurable (Function.uncurry V))
    (hV : ∀ q, ∃ K : ℝ, ∀ z, ‖V q z‖ ≤ K)
    {ν s B : ℝ} (hν : 0 < ν) (hB : 0 ≤ B)
    (hrow : ∀ q, (∫⁻ ξ, windowWeight (-s) ξ * ‖(𝓕 fun z => θ z * V q z) ξ‖ₑ ^ 2) < ⊤)
    (hEnergy : (∫⁻ q, ∫⁻ ξ, windowWeight (-s) ξ *
      ‖(𝓕 fun z => θ z * V q z) ξ‖ₑ ^ 2) ≤ ENNReal.ofReal B) :
    ∃ A : Frequency →L[ℝ] Frequency,
      (∀ {Q : Set X} (u : TestFn Q), ⇑(A (traceTestFrequency s Q u)) =ᵐ[volume]
        fun p => ∫ x : E, conj ((Real.sqrt ν)⁻¹ • (θ ((2 * Real.pi)⁻¹ • x) *
          V ((2 * Real.pi) • p) ((2 * Real.pi)⁻¹ • x))) * (u (ofLp x) : ℂ)) ∧
      ∀ {ι : Type u} [Countable ι] (e : HilbertBasis ι ℝ Frequency),
        Summable (fun i => ‖A.adjoint (e i)‖ ^ 2) ∧
        ∑' i, ‖A.adjoint (e i)‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * (ν⁻¹ * B)) := by
  let a := (Real.sqrt ν)⁻¹
  let F (q z : E) := a • (θ z * V q z)
  have hmF : Measurable (Function.uncurry F) := ((hθ.measurable.comp measurable_snd).mul hm).const_smul a
  have hi (q : E) : Integrable (F q) :=
    (integrable_windowed θ (V q) hθ hc (hm.comp (measurable_const.prodMk measurable_id)) (hV q)).smul a
  have hα : 0 ≤ a := by dsimp [a]; positivity
  have he (q ξ : E) :
      windowWeight (-s) ξ * ‖(𝓕 (F q)) ξ‖ₑ ^ 2 =
        ENNReal.ofReal ν⁻¹ * (windowWeight (-s) ξ * ‖(𝓕 fun z => θ z * V q z) ξ‖ₑ ^ 2) := by
    dsimp only [F]
    rw [fourier_const_smul_real, enorm_smul, mul_pow, ← ofReal_norm, Real.norm_of_nonneg hα,
      ← ENNReal.ofReal_pow hα, show a ^ 2 = ν⁻¹ by dsimp only [a]; rw [inv_pow, Real.sq_sqrt hν.le],
      mul_left_comm]
  let J (p : E × E) := windowWeight (-s) p.2 * ‖(𝓕 fun z => θ z * V p.1 z) p.2‖ₑ ^ 2
  have hw : Measurable (windowWeight (-s) : E → ℝ≥0∞) := by unfold windowWeight; fun_prop
  have hmJ : Measurable J :=
    (hw.comp measurable_snd).mul
      ((measurable_fourier_family (F := fun q z => θ z * V q z)
        ((hθ.measurable.comp measurable_snd).mul hm)).enorm.pow_const 2)
  have hscale (q : E) :
      (∫⁻ ξ, windowWeight (-s) ξ * ‖(𝓕 (F q)) ξ‖ₑ ^ 2) =
        ENNReal.ofReal ν⁻¹ * ∫⁻ ξ, J (q, ξ) := by
    have hh : Measurable (J ∘ fun ξ : E => (q, ξ)) :=
      hmJ.comp (measurable_const.prodMk measurable_id)
    exact (lintegral_congr (he q)).trans
      (lintegral_const_mul (ENNReal.ofReal ν⁻¹) hh)
  have hEnergy' : (∫⁻ q, ∫⁻ ξ, windowWeight (-s) ξ * ‖(𝓕 (F q)) ξ‖ₑ ^ 2) ≤
      ENNReal.ofReal (ν⁻¹ * B) := by
    have hmarg : Measurable (fun q : E => ∫⁻ ξ : E, J (q, ξ)) := hmJ.lintegral_prod_right
    calc
      _ = ∫⁻ q, ENNReal.ofReal ν⁻¹ * ∫⁻ ξ, J (q, ξ) := lintegral_congr hscale
      _ = ENNReal.ofReal ν⁻¹ * ∫⁻ q, ∫⁻ ξ, J (q, ξ) :=
        lintegral_const_mul _ hmarg
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr hν.le)]
        exact mul_le_mul_right hEnergy _
  have hrow' (q : E) : (∫⁻ ξ, windowWeight (-s) ξ * ‖(𝓕 (F q)) ξ‖ₑ ^ 2) < ⊤ :=
    (hscale q).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hrow q))
  exact @exists_fourierKernelTrace.{u} F hmF hi s (ν⁻¹ * B) (by positivity) hrow' hEnergy'

/-- The rescaled lattice Gaussian field can be coupled to the continuum
Gaussian field with squared cost at most a constant times
`ν⁻¹ |Q| R^(2-2s)`. -/
theorem latticeContinuumCouplingCost (hRescale : RescaledFieldSobolevDual.Stmt)
    {s : ℝ} (hs : 1 < s) (hs' : s < 2) :
    ∃ C > (0 : ℝ), ∀ (ν R : ℝ), 0 < ν → 1 ≤ R →
      IntegrableOn (fun p => (latticeSymbol p)⁻¹) brillouinZone →
      ∀ (a : X) (L : ℝ) (O : Matrix.orthogonalGroup (Fin 4) ℝ), 1 ≤ L →
        let Q := cube a L O
        ∃ P : Measure (Field × SobolevDual s Q), IsProbabilityMeasure P ∧
          IsCenteredGaussianField (P.map Prod.fst) (fun x y => ν⁻¹ * latticeGreen (x - y)) ∧
          IsContinuumGFFLaw ν (P.map Prod.snd) ∧
          (∫⁻ z, sobolevDualDistSq (rescaledDual s R Q z.1) z.2 ∂P) ≤
            ENNReal.ofReal (C * ν⁻¹ * (volume Q).toReal * R ^ (2 - 2 * s)) := by
  obtain ⟨f, hf, hf₁⟩ := exists_cubeWindow
  obtain ⟨M, hM, hwin⟩ := continuumDifferenceWindow f hf hs hs'
  obtain ⟨H, hH, K, hK, hrow⟩ := continuumDifferenceWindow_pointwise f hf (zero_le_one.trans hs.le)
  obtain ⟨J, hJ, hmod⟩ := commonNoiseModulation_bound
  refine ⟨2 * M, by positivity, fun ν R hν hR hω a L O hL => ?_⟩
  let Q := cube a L O
  let I := LinearIsometryEquiv.refl ℝ E
  let θ (z : E) := f (L⁻¹ • I (z - physical a))
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hsub : Continuous (fun z : E => z - physical a) := continuous_id.sub continuous_const
  have hθ : Continuous θ := f.continuous.comp (hsub.const_smul L⁻¹)
  have hc : HasCompactSupport θ := by
    let e := (Homeomorph.addRight (-(physical a))).trans
      (Homeomorph.smulOfNeZero L⁻¹ (inv_ne_zero hL₀.ne'))
    exact hf.comp_homeomorph e
  have hθ₁ : ∀ x ∈ Q, θ ((2 * Real.pi)⁻¹ • (toLp 2 x : E)) = 1 := hf₁ a hL₀ O
  have hbare (q : E) : ∃ K, ∀ z, ‖continuumWave q z‖ ≤ K :=
    ⟨_, fun z => (continuumWave_norm q z).le⟩
  have hdiff (q : E) : ∃ K, ∀ z, ‖commonNoiseWave R q z‖ ≤ K := by
    refine ⟨J * min R⁻¹ ‖q‖⁻¹, fun z => ?_⟩
    rw [commonNoiseWave, angularModulatedWave, norm_mul]
    have he : ‖wave (R • scaledMomentum R q) z‖ = 1 := by
      rw [wave, mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [he, one_mul]
    exact hmod R hR q _
  obtain ⟨hnear, htot⟩ := continuumWindowEnergy f hs I (physical a) hL
  have htraceA := exists_scaledTrace (θ := θ) (V := continuumWave) (s := s) hθ hc measurable_continuumWave hbare hν
    (ENNReal.toReal_nonneg (a := ∫⁻ q, ∫⁻ ξ, windowWeight (-s) ξ *
      ‖(𝓕 fun z => θ z * continuumWave q z) ξ‖ₑ ^ 2)) hnear
    (le_of_eq (ENNReal.ofReal_toReal htot.ne).symm)
  rcases htraceA with ⟨A, hA, hsA⟩
  have hdrow (q : E) : (∫⁻ ξ, windowWeight (-s) ξ *
      ‖(𝓕 fun z => θ z * commonNoiseWave R q z) ξ‖ₑ ^ 2) < ⊤ := by
    have hh := hrow I (physical a) L R hL hR q
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at hh
    exact hh.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
  have hdEnergy : (∫⁻ q, ∫⁻ ξ, windowWeight (-s) ξ *
      ‖(𝓕 fun z => θ z * commonNoiseWave R q z) ξ‖ₑ ^ 2) ≤
        ENNReal.ofReal (M * L ^ 4 * R ^ (2 - 2 * s)) := by
    have hh := hwin I (physical a) L R hL hR
    simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, θ] using hh
  have htraceD := exists_scaledTrace (θ := θ) (V := commonNoiseWave R) (s := s)
    hθ hc (measurable_commonNoiseWave R) hdiff hν
    (by positivity : 0 ≤ M * L ^ 4 * R ^ (2 - 2 * s)) hdrow hdEnergy
  rcases htraceD with ⟨D, hD, hsD⟩
  obtain ⟨ι, hι, ⟨e⟩⟩ := exists_countable_hilbertBasis Frequency
  have : Countable ι := hι.to_subtype
  obtain ⟨hi, hDual, hm⟩ := hRescale s (zero_le_one.trans hs.le) R hR₀ a L O
  let k := latticeNoiseKernel hν hR₀ hω
  have hvar (u : TestFn Q) := continuumFactor_variance hν hθ₁ hA u
  have ht (u : TestFn Q) : ∃ v : Site →₀ ℝ,
      (∀ φ : Field, evalDual (rescaledDual s R Q φ) u = finsuppPairing v φ) ∧
      v.sum (fun x c => c • k x) = A (traceTestFrequency s Q u) + D (traceTestFrequency s Q u) := by
    have hui : Integrable (⇑u : X → ℝ) := u.continuous.integrable_of_hasCompactSupport u.hasCompactSupport
    obtain ⟨v, hv, _⟩ := exists_realCellWeights hR₀ hui u.hasCompactSupport
    exact ⟨v, fun φ => (congrFun (rescaledDual_of_isSobolevDualElement (hDual φ)) u).trans (hv φ).2,
      commonNoiseFactors_test hν hR₀ hω hθ₁ u (hA u) (hD u) v hv⟩
  obtain ⟨P, hP, hP₁, hP₂, hcP⟩ := gaussianTraceCoupling e (traceTestFrequency s Q)
    (traceTestFrequency_norm s) k A D (hsA e).1 (hsD e).1 hvar hm ht
  have hk (x y : Site) : ⟪k x, k y⟫ = ν⁻¹ * latticeGreen (x - y) :=
    latticeNoiseKernel_inner hν hR₀ hω x y
  refine ⟨P, hP, by simpa only [hk] using hP₁, hP₂, hcP.trans ((hsD e).2.trans_eq ?_)⟩
  rw [cube_volume_toReal a hL₀ O]
  congr 1
  ring

end Phi44.Proofs.W2
