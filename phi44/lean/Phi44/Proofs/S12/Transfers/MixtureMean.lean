module

public import Phi44.Proofs.S12.Transfers.Mixture
public import Phi44.Defs.S7b.HelfferSjostrand

/-!
# Pointwise identification of the Gaussian mixture mean

The adjoint conditional expectations identify the tilted mean at every
field by continuity. This connects the Gaussian mixture in (e.liftlaw)
with the derivative in the first step of Proposition 12.3.
-/

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ContDiff

namespace Phi44.Proofs.Transfers

variable {X Y : Type*} [MeasurableSpace X] [Fintype Y]

/-- Compactly supported continuous tests are square integrable for
every probability measure on the terminal field. -/
public theorem compact_memLp {μ : Measure (Y → ℝ)} [IsFiniteMeasure μ]
    {ψ : (Y → ℝ) → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    MemLp (fun y => (ψ y : ℂ)) 2 μ := by
  obtain ⟨K, hK⟩ := (hc.isCompact.image hψ.norm).bddAbove
  refine MemLp.of_bound (hψ.measurable.complex_ofReal.aestronglyMeasurable) (max 0 K) ?_
  apply ae_of_all
  intro y
  rw [Complex.norm_real]
  by_cases hy : y ∈ tsupport ψ
  · exact (hK ⟨y, hy, rfl⟩).trans (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
    exact le_max_left _ _

/-- Identify a continuous conditional mean from its pairing with the
forward likelihood and the observed Gibbs density. -/
public theorem identify_mean (μ : Measure X) [IsProbabilityMeasure μ]
    (H : (Y → ℝ) → ℝ) (hH : Continuous H) (hG : HasGibbsDensity H)
    (k : X → (Y → ℝ) → ℝ) (hk : Measurable (Function.uncurry k))
    (hkc : ∀ x, Continuous (k x)) {c : ℝ} (hkb : ∀ x y, 0 ≤ k x y ∧ k x y ≤ c)
    (P : X → Measure (Y → ℝ))
    (hP : ∀ x, P x = volume.withDensity (fun y => ENNReal.ofReal (k x y)))
    {f : X → ℂ} (hf : Integrable f μ) {U : (Y → ℝ) → ℂ} (hU : Continuous U)
    (hpair : ∀ ψ : (Y → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, f x * (∫ y, (ψ y : ℂ) ∂P x) ∂μ) = ∫ y, U y * (ψ y : ℂ) ∂gibbsLaw H) :
    ∀ y, U y * (Real.exp (-H y) / (∫ z, Real.exp (-H z)) : ℝ) =
      ∫ x, (k x y : ℂ) * f x ∂μ := by
  let p (y : Y → ℝ) := Real.exp (-H y) / ∫ z, Real.exp (-H z)
  have hp : Continuous p := hH.neg.rexp.div_const _
  have hn (y : Y → ℝ) : 0 ≤ p y := div_nonneg (Real.exp_pos _).le hG.2.le
  have he : gibbsLaw H = volume.withDensity (fun y => ENNReal.ofReal (p y)) := rfl
  suffices (fun y => U y * (p y : ℂ)) = fun y => ∫ x, (k x y : ℂ) * f x ∂μ from congrFun this
  refine eq_of_compact_pairing (hU.mul (Complex.continuous_ofReal.comp hp))
    (continuous_likelihoodMean μ hf k hk hkc (fun x y => by
      rw [Real.norm_of_nonneg (hkb x y).1]; exact (hkb x y).2)) ?_
  intro ψ hψ hψc
  have hi : Integrable (fun y => (ψ y : ℂ)) volume :=
    (Complex.continuous_ofReal.comp hψ.continuous).integrable_of_hasCompactSupport
    (μ := volume) (hψc.comp_left Complex.ofReal_zero)
  rw [← likelihood_pairing μ k hk P hP hkb hf hi, hpair ψ hψ hψc, he,
    integral_withDensity_eq_integral_toReal_smul]
  · simp only [ENNReal.toReal_ofReal (hn _), Complex.real_smul]
    exact integral_congr_ae (ae_of_all _ fun _ => by ring)
  · exact hp.measurable.ennreal_ofReal
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

/-- The conditioned center of a Gaussian mixture with Gibbs marginal is
the observation minus covariance times the Gibbs score. -/
public theorem gibbs_tweedie [DecidableEq Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (S : Matrix Y Y ℝ) (hS : S.PosDef) (A : X → Y → ℝ) (hA : Measurable A)
    (H : (Y → ℝ) → ℝ) (hH : Differentiable ℝ H) (hG : HasGibbsDensity H)
    (P : X → Measure (Y → ℝ))
    (hP : ∀ x, P x = (multivariateGaussian 0 S).map (fun ξ => A x + WithLp.ofLp ξ))
    (hMarg : ∀ ψ : (Y → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, ∫ y, (ψ y : ℂ) ∂P x ∂μ) = ∫ y, (ψ y : ℂ) ∂gibbsLaw H)
    (i : Y) (hi : Integrable (fun x => A x i) μ)
    (U : (Y → ℝ) → ℂ) (hU : Continuous U)
    (hpair : ∀ ψ : (Y → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, (A x i : ℂ) * (∫ y, (ψ y : ℂ) ∂P x) ∂μ) = ∫ y, U y * (ψ y : ℂ) ∂gibbsLaw H) :
    ∀ z, U z = ((z i - (S *ᵥ fun j => fderiv ℝ H z (Pi.single j 1)) i : ℝ) : ℂ) := by
  obtain ⟨c, hc, hGauss⟩ := shiftedGaussian_density hS
  let k (x : X) (y : Y → ℝ) := c * Real.exp (gaussianLogLikelihood S⁻¹ y (A x))
  have hk : Measurable (Function.uncurry k) := by
    unfold Function.uncurry k gaussianLogLikelihood dotProduct mulVec
    fun_prop
  have hkc (x : X) : Continuous (k x) := by
    unfold k gaussianLogLikelihood dotProduct mulVec
    fun_prop
  have hkb (x : X) (y : Y → ℝ) : 0 ≤ k x y ∧ k x y ≤ c := by
    have hq : 0 ≤ (y - A x) ⬝ᵥ (S⁻¹ *ᵥ (y - A x)) := by
      simpa only [star_trivial] using hS.inv.posSemidef.dotProduct_mulVec_nonneg (y - A x)
    refine ⟨mul_nonneg hc.le (Real.exp_nonneg _), mul_le_of_le_one_right hc.le ?_⟩
    rw [Real.exp_le_one_iff, gaussianLogLikelihood, neg_dotProduct]
    linarith
  have hK (x : X) : P x = volume.withDensity (fun y => ENNReal.ofReal (k x y)) :=
    (hP x).trans (hGauss (A x))
  let Z := ∫ z, Real.exp (-H z)
  let p (z : Y → ℝ) := Real.exp (-H z) / Z
  have hp (z : Y → ℝ) : 0 < p z := div_pos (Real.exp_pos _) hG.2
  have hpdf₀ := identify_mean μ H hH.continuous hG k hk hkc hkb P hK
    (integrable_const (1 : ℂ)) (U := fun _ => 1) continuous_const (fun ψ hψ hψc => by
      simpa only [one_mul] using hMarg ψ hψ hψc)
  have hpInt (z : Y → ℝ) : p z = c * ∫ x, Real.exp (gaussianLogLikelihood S⁻¹ z (A x)) ∂μ := by
    have hz := congrArg Complex.re (hpdf₀ z)
    simp only [one_mul, mul_one, integral_complex_ofReal, Complex.ofReal_re] at hz
    change p z = ∫ x, c * Real.exp (gaussianLogLikelihood S⁻¹ z (A x)) ∂μ at hz
    simpa only [integral_const_mul] using hz
  have hpdf (z : Y → ℝ) : (∫ x, Real.exp (gaussianLogLikelihood S⁻¹ z (A x)) ∂μ) =
      (c * Z)⁻¹ * Real.exp (-H z) := by
    have hz := hpInt z
    dsimp only [p] at hz
    field_simp [hc.ne', hG.2.ne'] at hz ⊢
    linarith only [hz]
  have hmean := identify_mean μ H hH.continuous hG k hk hkc hkb P hK hi.ofReal hU hpair
  intro z
  let a (x : X) := gaussianLogLikelihood S⁻¹ z (A x)
  let ν := μ.tilted a
  have hea : Integrable (fun x => Real.exp (a x)) μ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun x => ?_)
    · exact ((hk.comp measurable_prodMk_right).aestronglyMeasurable.const_smul c⁻¹).congr
        (ae_of_all _ fun x => by change c⁻¹ * k x z = Real.exp (a x); simp [k, a, hc.ne'])
    · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact le_of_mul_le_mul_left ((hkb x z).2.trans_eq (mul_one c).symm) hc
  let : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hea
  have hTw := (tweedie μ S hS A hA H hH (inv_pos.mpr (mul_pos hc hG.2)) hpdf z i)
  change Integrable (fun x => z i - A x i) ν ∧ _ at hTw
  have hi' : Integrable (fun x => A x i) ν := by
    convert (integrable_const (z i)).sub hTw.1 using 1
    funext x
    simp
  have hReal : (∫ x, A x i ∂ν) = z i - (S *ᵥ fun j => fderiv ℝ H z (Pi.single j 1)) i := by
    have h := hTw.2
    change (∫ x, z i - A x i ∂ν) = _ at h
    rw [integral_sub (integrable_const _) hi', integral_const, probReal_univ, one_smul] at h
    linarith only [h]
  apply mul_right_cancel₀ (show (p z : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr (hp z).ne')
  calc
    U z * (p z : ℂ) = ∫ x, (k x z : ℂ) * (A x i : ℂ) ∂μ := hmean z
    _ = Complex.ofReal (∫ x, A x i ∂ν) * (p z : ℂ) := by
      simp only [← Complex.ofReal_mul, integral_complex_ofReal]
      apply congrArg Complex.ofReal
      change (∫ x, k x z * A x i ∂μ) = (∫ x, A x i ∂μ.tilted a) * p z
      rw [integral_tilted]
      simp only [smul_eq_mul]
      rw [← integral_mul_const]
      apply integral_congr_ae
      apply ae_of_all
      intro x
      have hz := hpInt z
      change p z = c * ∫ x, Real.exp (a x) ∂μ at hz
      rw [hz]
      simp only [k, a]
      have hne := (integral_exp_pos hea).ne'
      dsimp only [a] at hne
      field_simp [hne]
    _ = _ := by rw [hReal]

end Phi44.Proofs.Transfers
