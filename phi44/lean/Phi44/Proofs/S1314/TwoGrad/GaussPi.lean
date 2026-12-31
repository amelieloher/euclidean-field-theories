module

public import Phi44.Proofs.S1314.TwoGrad.GaussCov
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Complex.Basic

/-!
# The Gaussian Poincaré inequality on `ι → ℝ`

`gauss_poincare_cov` (on `EuclideanSpace`) is transported to fields `ι → ℝ`, with the gradient written as the
vector of the partial derivatives `fderiv f x (Pi.single i 1)`, as in `partialAt` (paper, line 5313: "the
Gaussian Poincaré inequality for `φ_i` given `φ`", whose law is `N(Aφ, S)`, `forwardLaw`).
-/

open MeasureTheory ProbabilityTheory WithLp
open scoped RealInnerProductSpace Matrix MatrixOrder

namespace Phi44.Proofs.TwoGrad

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The squared norm of a functional on the Euclidean space is the sum of squares of its values on the basis. -/
theorem dual_norm_sq_eq (L : EuclideanSpace ℝ ι →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = ∑ i, (L (EuclideanSpace.single i 1)) ^ 2 := by
  set v : EuclideanSpace ℝ ι := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm L with hv
  have h1 : ‖L‖ = ‖v‖ := by
    rw [hv, LinearIsometryEquiv.norm_map]
  have h2 : ∀ x, L x = ⟪v, x⟫ := fun x => by
    rw [hv, InnerProductSpace.toDual_symm_apply]
  rw [h1, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h2]
  simp [PiLp.inner_apply]

/-- The law of `φ0 + ξ` with `ξ ~ N(0, S)`, on fields `ι → ℝ`. -/
public noncomputable abbrev gaussAt (φ0 : ι → ℝ) (S : Matrix ι ι ℝ) : Measure (ι → ℝ) :=
  (multivariateGaussian 0 S).map fun ξ => φ0 + ofLp ξ

/-- **Gaussian Poincaré on `ι → ℝ`** for a real `C¹` function with bounded values and partial derivatives:
`Var g ≤ (π²/8) c 𝔼 ∑ᵢ (∂ᵢ g)²` in the law `N(φ0, S)`, `S ≤ c`. -/
public theorem gauss_poincare_pi (φ0 : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {c : ℝ}
    (h0 : 0 ≤ c) (hc : ∀ x : ι → ℝ, x ⬝ᵥ (S *ᵥ x) ≤ c * (x ⬝ᵥ x))
    {g : (ι → ℝ) → ℝ} (hg : ContDiff ℝ 1 g) {K : ℝ} (hK : 0 ≤ K)
    (hg0 : ∀ x, ‖g x‖ ≤ K) (hg1 : ∀ x, ∑ i, (fderiv ℝ g x (Pi.single i 1)) ^ 2 ≤ K ^ 2) :
    ∫ y, (g y - ∫ z, g z ∂gaussAt φ0 S) ^ 2 ∂gaussAt φ0 S ≤
      Real.pi ^ 2 / 8 * c * ∫ y, ∑ i, (fderiv ℝ g y (Pi.single i 1)) ^ 2 ∂gaussAt φ0 S := by
  set e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := EuclideanSpace.equiv ι ℝ with he
  set sh : EuclideanSpace ℝ ι → (ι → ℝ) := fun x => φ0 + e x with hsh
  have hshc : Continuous sh := by simp only [hsh]; fun_prop
  have hshd : ∀ x, HasFDerivAt sh (e : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ)) x := fun x =>
    (e.hasFDerivAt (x := x)).const_add φ0
  set f : EuclideanSpace ℝ ι → ℝ := g ∘ sh with hfdef
  have hfd : ∀ x, fderiv ℝ f x = (fderiv ℝ g (sh x)).comp (e : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ)) :=
    fun x => (((hg.differentiable one_ne_zero (sh x)).hasFDerivAt).comp x (hshd x)).fderiv
  have hfc : ContDiff ℝ 1 f := hg.comp (contDiff_const.add e.contDiff)
  have hnorm : ∀ x, ‖fderiv ℝ f x‖ ^ 2 = ∑ i, (fderiv ℝ g (sh x) (Pi.single i 1)) ^ 2 := fun x => by
    rw [hfd, dual_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : e (EuclideanSpace.single i 1) = Pi.single i 1 := by
      rw [he]
      ext j
      simp [EuclideanSpace.equiv, Pi.single_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, this]
  have hf0 : ∀ x, ‖f x‖ ≤ K := fun x => hg0 _
  have hf1 : ∀ x, ‖fderiv ℝ f x‖ ≤ K := fun x => by
    have h := hg1 (sh x)
    rw [← hnorm] at h
    exact abs_le_of_sq_le_sq' (by simpa using h) hK |>.2 |> fun h' => by
      simpa [abs_of_nonneg (norm_nonneg _)] using (abs_le.mpr ⟨by linarith [norm_nonneg (fderiv ℝ f x)], h'⟩)
  have hP := gauss_poincare_cov (0 : EuclideanSpace ℝ ι) hS h0 hc hfc hK hf0 hf1
  have hmeas : Measurable sh := hshc.measurable
  have hgm : AEMeasurable g ((multivariateGaussian 0 S).map sh) := hg.continuous.aemeasurable
  have hmap : gaussAt φ0 S = (multivariateGaussian 0 S).map sh := rfl
  rw [hmap]
  have hvar : Var[g; (multivariateGaussian 0 S).map sh] =
      ∫ y, (g y - ∫ z, g z ∂(multivariateGaussian 0 S).map sh) ^ 2 ∂(multivariateGaussian 0 S).map sh :=
    variance_eq_integral hgm
  rw [← hvar, variance_map hgm hmeas.aemeasurable]
  have hcont : Continuous fun y => ∑ i, (fderiv ℝ g y (Pi.single i 1)) ^ 2 := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)).pow 2
  rw [integral_map hmeas.aemeasurable hcont.aestronglyMeasurable]
  convert hP using 3
  funext x
  exact (hnorm x).symm

/-- **Gaussian Poincaré on `ι → ℝ`, complex valued**: for a `C¹` function `G : (ι → ℝ) → ℂ` with `‖G‖ ≤ K` and
`∑ᵢ ‖∂ᵢG‖² ≤ K²`, in the law `N(φ0, S)` with `S ≤ c`: `𝔼‖G − 𝔼G‖² ≤ (π²/8) c 𝔼 ∑ᵢ ‖∂ᵢ G‖²`. -/
public theorem gauss_poincare_pi_complex (φ0 : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {c : ℝ}
    (h0 : 0 ≤ c) (hc : ∀ x : ι → ℝ, x ⬝ᵥ (S *ᵥ x) ≤ c * (x ⬝ᵥ x))
    {G : (ι → ℝ) → ℂ} (hG : ContDiff ℝ 1 G) {K : ℝ} (hK : 0 ≤ K)
    (hG0 : ∀ x, ‖G x‖ ≤ K) (hG1 : ∀ x, ∑ i, ‖fderiv ℝ G x (Pi.single i 1)‖ ^ 2 ≤ K ^ 2) :
    ∫ y, ‖G y - ∫ z, G z ∂gaussAt φ0 S‖ ^ 2 ∂gaussAt φ0 S ≤
      Real.pi ^ 2 / 8 * c * ∫ y, ∑ i, ‖fderiv ℝ G y (Pi.single i 1)‖ ^ 2 ∂gaussAt φ0 S := by
  set ν := gaussAt φ0 S with hν
  have : IsProbabilityMeasure ν := by
    simp only [hν, gaussAt]
    infer_instance
  have hre : ContDiff ℝ 1 fun x => (G x).re := Complex.reCLM.contDiff.comp hG
  have him : ContDiff ℝ 1 fun x => (G x).im := Complex.imCLM.contDiff.comp hG
  have hd : ∀ (L : ℂ →L[ℝ] ℝ) x v, fderiv ℝ (fun y => L (G y)) x v = L (fderiv ℝ G x v) := fun L x v => by
    have := (L.hasFDerivAt.comp x ((hG.differentiable one_ne_zero x).hasFDerivAt)).fderiv
    rw [show (fun y => L (G y)) = L ∘ G from rfl, this]
    rfl
  have hbd : ∀ (L : ℂ →L[ℝ] ℝ), (∀ z, ‖L z‖ ≤ ‖z‖) → ∀ x, ∑ i, (fderiv ℝ (fun y => L (G y)) x (Pi.single i 1)) ^ 2 ≤
      ∑ i, ‖fderiv ℝ G x (Pi.single i 1)‖ ^ 2 := fun L hL x =>
    Finset.sum_le_sum fun i _ => by
      rw [hd]
      calc _ = ‖L (fderiv ℝ G x (Pi.single i 1))‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
        _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (hL _) 2
  have hrebd : ∀ z : ℂ, ‖Complex.reCLM z‖ ≤ ‖z‖ := fun z => by
    simpa using Complex.abs_re_le_norm z
  have himbd : ∀ z : ℂ, ‖Complex.imCLM z‖ ≤ ‖z‖ := fun z => by
    simpa using Complex.abs_im_le_norm z
  have h1 := gauss_poincare_pi φ0 hS h0 hc hre hK (fun x => (hrebd _).trans (hG0 x))
    (fun x => (hbd Complex.reCLM hrebd x).trans (hG1 x))
  have h2 := gauss_poincare_pi φ0 hS h0 hc him hK (fun x => (himbd _).trans (hG0 x))
    (fun x => (hbd Complex.imCLM himbd x).trans (hG1 x))
  have hGi : Integrable G ν := by
    refine Integrable.of_bound (C := K) hG.continuous.aestronglyMeasurable ?_
    exact ae_of_all _ hG0
  have hint : ∀ (u : (ι → ℝ) → ℝ), Continuous u → (∀ x, ‖u x‖ ≤ K) → Integrable u ν := fun u hu hb =>
    Integrable.of_bound (C := K) hu.aestronglyMeasurable (ae_of_all _ hb)
  have hreI : ∫ z, (G z).re ∂ν = (∫ z, G z ∂ν).re := integral_re hGi
  have himI : ∫ z, (G z).im ∂ν = (∫ z, G z ∂ν).im := integral_im hGi
  have hmem : ∀ (u : (ι → ℝ) → ℝ), Continuous u → (∀ x, ‖u x‖ ≤ K) → ∀ a : ℝ,
      Integrable (fun y => (u y - a) ^ 2) ν := fun u hu hb a => by
    have h1 : MemLp u 2 ν := memLp_of_bounded (a := -K) (b := K) (ae_of_all _ fun x =>
      abs_le.mp (by simpa only [Real.norm_eq_abs] using hb x)) hu.aestronglyMeasurable 2
    exact (h1.sub (memLp_const a)).integrable_sq
  have hcr : Continuous fun x => (G x).re := Complex.continuous_re.comp hG.continuous
  have hci : Continuous fun x => (G x).im := Complex.continuous_im.comp hG.continuous
  have hbr : ∀ x, ‖(G x).re‖ ≤ K := fun x => (hrebd _).trans (hG0 x)
  have hbi : ∀ x, ‖(G x).im‖ ≤ K := fun x => (himbd _).trans (hG0 x)
  have hL : ∫ y, ‖G y - ∫ z, G z ∂ν‖ ^ 2 ∂ν =
      ∫ y, ((G y).re - ∫ z, (G z).re ∂ν) ^ 2 ∂ν + ∫ y, ((G y).im - ∫ z, (G z).im ∂ν) ^ 2 ∂ν := by
    rw [← integral_add (hmem _ hcr hbr _) (hmem _ hci hbi _)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only []
    rw [Complex.sq_norm, Complex.normSq_apply, hreI, himI]
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  have hpt : ∀ y, ∑ i, ‖fderiv ℝ G y (Pi.single i 1)‖ ^ 2 =
      ∑ i, (fderiv ℝ (fun x => (G x).re) y (Pi.single i 1)) ^ 2 +
        ∑ i, (fderiv ℝ (fun x => (G x).im) y (Pi.single i 1)) ^ 2 := fun y => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 := hd Complex.reCLM y (Pi.single i 1)
    have e2 := hd Complex.imCLM y (Pi.single i 1)
    simp only [Complex.reCLM_apply, Complex.imCLM_apply] at e1 e2
    rw [e1, e2, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hcre : ∀ (u : (ι → ℝ) → ℝ), ContDiff ℝ 1 u → (∀ x, ∑ i, (fderiv ℝ u x (Pi.single i 1)) ^ 2 ≤ K ^ 2) →
      Integrable (fun y => ∑ i, (fderiv ℝ u y (Pi.single i 1)) ^ 2) ν := fun u hu hb => by
    refine Integrable.of_bound (C := K ^ 2) ?_ (ae_of_all _ fun y => ?_)
    · refine (continuous_finsetSum _ fun i _ => ?_).aestronglyMeasurable
      exact ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
    · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      exact hb y
  have hsum : ∫ y, ∑ i, ‖fderiv ℝ G y (Pi.single i 1)‖ ^ 2 ∂ν =
      ∫ y, ∑ i, (fderiv ℝ (fun x => (G x).re) y (Pi.single i 1)) ^ 2 ∂ν +
        ∫ y, ∑ i, (fderiv ℝ (fun x => (G x).im) y (Pi.single i 1)) ^ 2 ∂ν := by
    rw [← integral_add (hcre _ hre fun x => (hbd Complex.reCLM hrebd x).trans (hG1 x))
      (hcre _ him fun x => (hbd Complex.imCLM himbd x).trans (hG1 x))]
    exact integral_congr_ae (ae_of_all _ hpt)
  rw [hL, hsum]
  nlinarith [h1, h2]

end Phi44.Proofs.TwoGrad
