module

public import SigmaModel.Statements.Bg.Gauss2.GaussInverse
import SigmaModel.Proofs.Bg.Gauss.Measure.IBP
import SigmaModel.Proofs.Bg.Gauss.Measure.Density
import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Scalar
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Identifying a weak divergence in a positive coordinate density

L3356 and L3364. On a finite real coordinate space a continuously
differentiable field has the usual density-weighted divergence.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal Matrix

namespace SigmaModel.Bg

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem compact_test {φ : (I → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) : IsGaussianWeakTest φ := by
  obtain ⟨A, hA⟩ := hs.exists_bound_of_continuous hφ.continuous
  obtain ⟨B, hB⟩ := (hs.fderiv ℝ).exists_bound_of_continuous
    (hφ.continuous_fderiv one_ne_zero)
  exact ⟨hφ, A, B, fun z => ⟨hA z, hB z⟩⟩

private theorem compact_coord_ibp (u φ : (I → ℝ) → ℝ)
    (hu : ContDiff ℝ 1 u) (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (i : I) :
    (∫ z, u z * coordDeriv i φ z) = -(∫ z, coordDeriv i u z * φ z) := by
  have hs' := hs.fderiv_apply ℝ (Pi.single i (1 : ℝ))
  have hu' := (hu.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const : Continuous (fun _ : I → ℝ => Pi.single i (1 : ℝ)))
  have hφ' := (hφ.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const : Continuous (fun _ : I → ℝ => Pi.single i (1 : ℝ)))
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hu'.mul hφ.continuous).integrable_of_hasCompactSupport hs.mul_left)
    ((hu.continuous.mul hφ').integrable_of_hasCompactSupport hs'.mul_left)
    ((hu.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hs.mul_left)
    (fun z _ => hu.differentiable one_ne_zero z) (fun z _ => hφ.differentiable one_ne_zero z)

/-- The weak identity against compactly supported tests identifies the ordinary
divergence of the density times a continuously differentiable field. -/
theorem coord_divergence_of_weak (ρ : (I → ℝ) → ℝ) (u : (I → ℝ) → I → ℝ)
    (r : (I → ℝ) → ℝ) (hρ : ContDiff ℝ 1 ρ) (hρ₀ : ∀ z, 0 ≤ ρ z)
    (hu : ∀ i, ContDiff ℝ 1 (fun z => u z i)) (hr : Continuous r)
    (hweak : ∀ φ, IsGaussianWeakTest φ →
      (∫ z, (∑ i, coordDeriv i φ z * u z i) ∂volume.withDensity
        (fun z => ENNReal.ofReal (ρ z))) =
      ∫ z, r z * φ z ∂volume.withDensity (fun z => ENNReal.ofReal (ρ z))) :
    ∀ z, -(∑ i, coordDeriv i (fun x => ρ x * u x i) z) = ρ z * r z := by
  let d := fun z => -(∑ i, coordDeriv i (fun x => ρ x * u x i) z) - ρ z * r z
  have hd : Continuous d :=
    (continuous_finsetSum _ fun i _ =>
      ((hρ.mul (hu i)).continuous_fderiv one_ne_zero).clm_apply continuous_const).neg.sub
        (hρ.continuous.mul hr)
  have hμ := hρ.continuous.measurable.ennreal_ofReal
  have ht : ∀ᵐ z ∂volume, ENNReal.ofReal (ρ z) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hzero : ∀ᵐ z ∂volume, d z = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hd.locallyIntegrable
    intro φ hφ hs
    have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have he := hweak φ (compact_test hφ₁ hs)
    rw [integral_withDensity_eq_integral_toReal_smul hμ ht,
      integral_withDensity_eq_integral_toReal_smul hμ ht] at he
    simp only [ENNReal.toReal_ofReal (hρ₀ _), smul_eq_mul, Finset.mul_sum] at he
    have hleft (i : I) :
        Integrable (fun z => (ρ z * u z i) * coordDeriv i φ z) := by
      exact ((hρ.continuous.mul (hu i).continuous).mul
        ((hφ₁.continuous_fderiv one_ne_zero).clm_apply
          continuous_const)).integrable_of_hasCompactSupport
        ((hs.fderiv_apply ℝ (Pi.single i 1)).mul_left)
    have hright (i : I) :
        Integrable (fun z => coordDeriv i (fun x => ρ x * u x i) z * φ z) := by
      exact (((hρ.mul (hu i)).continuous_fderiv one_ne_zero).clm_apply
        continuous_const |>.mul hφ.continuous).integrable_of_hasCompactSupport hs.mul_left
    have he' : (∫ z, ∑ i, (ρ z * u z i) * coordDeriv i φ z) =
        ∫ z, ρ z * r z * φ z := by
      convert he using 1
      · apply integral_congr_ae
        exact ae_of_all _ fun z => Finset.sum_congr rfl fun i _ => by ring
      · apply integral_congr_ae
        exact ae_of_all _ fun z => by ring
    rw [integral_finsetSum _ (fun i _ => hleft i)] at he'
    simp_rw [compact_coord_ibp (fun z => ρ z * u z _) φ (hρ.mul (hu _)) hφ₁ hs] at he'
    have hρr : Integrable (fun z => ρ z * r z * φ z) :=
      ((hρ.continuous.mul hr).mul hφ.continuous).integrable_of_hasCompactSupport hs.mul_left
    have hneg : Integrable (fun z => -(∑ i, coordDeriv i (fun x => ρ x * u x i) z * φ z)) :=
      (integrable_finsetSum _ fun i _ => hright i).neg
    simp only [smul_eq_mul, d]
    have eq : (fun z => φ z * (-(∑ i, coordDeriv i (fun x => ρ x * u x i) z) -
        ρ z * r z)) =
        fun z => -(∑ i, coordDeriv i (fun x => ρ x * u x i) z * φ z) -
          ρ z * r z * φ z := by
      funext z
      rw [← Finset.sum_mul]
      ring
    rw [eq, integral_sub hneg hρr, integral_neg,
      integral_finsetSum _ (fun i _ => hright i), ← Finset.sum_neg_distrib, he', sub_self]
  have h := (hd.ae_eq_iff_eq volume continuous_const).mp hzero
  intro z
  exact sub_eq_zero.mp (congrFun h z)

/-- A quadratic potential with a symmetric matrix has the matrix-vector gradient. -/
theorem quadratic_coordDeriv (H : Matrix I I ℝ) (hH : Hᵀ = H)
    (m z : I → ℝ) (i : I) :
    coordDeriv i (fun x => ((x - m) ⬝ᵥ (H *ᵥ (x - m))) / 2) z =
      (H *ᵥ (z - m)) i := by
  let L : (I → ℝ) →L[ℝ] (I → ℝ) := H.mulVecLin.toContinuousLinearMap
  let B : (I → ℝ) →L[ℝ] (I → ℝ) →L[ℝ] ℝ :=
    ∑ j, (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (ContinuousLinearMap.proj j) ((ContinuousLinearMap.proj j).comp L)
  have he (x y : I → ℝ) : B x y = x ⬝ᵥ (H *ᵥ y) := by
    simp only [B, _root_.sum_apply, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply']
    rfl
  have hd := (B.hasFDerivAt_of_bilinear ((hasFDerivAt_id z).sub_const m)
    ((hasFDerivAt_id z).sub_const m)).const_mul (1 / 2 : ℝ)
  have hfun : (fun x => (1 / 2 : ℝ) * B (x - m) (x - m)) =
      fun x => (x - m) ⬝ᵥ (H *ᵥ (x - m)) / 2 := by
    funext x
    rw [he]
    ring
  change HasFDerivAt (fun x => (1 / 2 : ℝ) * B (x - m) (x - m)) _ z at hd
  rw [hfun] at hd
  rw [coordDeriv, hd.fderiv]
  simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul, id_eq, he]
  rw [← dotProduct_transpose_mulVec H (z - m) (Pi.single i 1), hH]
  simp [dotProduct]
  ring_nf
  change (∑ x, (z x * H x i - m x * H x i)) = ∑ x, H i x * (z x - m x)
  exact Finset.sum_congr rfl fun x _ => by
    rw [show H x i = H i x from congrFun (congrFun hH i) x]
    ring

/-- The chart tilt has a positive Gaussian density with its common normalizer. -/
theorem tilted_gaussian_density (P : Matrix I I ℝ) (m : I → ℝ) (hP : P.PosDef)
    (W : (I → ℝ) → ℝ) (hW : Continuous W) :
    let Z := ∫ z, Real.exp (-W z) ∂gaussianCoords m P
    let c := (Real.sqrt P.det * (2 * Real.pi) ^ ((Fintype.card I : ℝ) / 2))⁻¹ / Z
    let ρ := fun z => c * Real.exp (-((z - m) ⬝ᵥ (P⁻¹ *ᵥ (z - m))) / 2 - W z)
    (gaussianCoords m P).tilted (fun z => -W z) =
      volume.withDensity (fun z => ENNReal.ofReal (ρ z)) := by
  intro Z c ρ
  let p := fun z => (Real.sqrt P.det * (2 * Real.pi) ^ ((Fintype.card I : ℝ) / 2))⁻¹ *
    Real.exp (-((z - m) ⬝ᵥ (P⁻¹ *ᵥ (z - m))) / 2)
  let e := fun z => Real.exp (-W z) / Z
  have he : Measurable (fun z => ENNReal.ofReal (e z)) :=
    ((Real.continuous_exp.comp hW.neg).div_const _).measurable.ennreal_ofReal
  have hp : Measurable (fun z => ENNReal.ofReal (p z)) := by
    unfold p
    fun_prop
  change (gaussianCoords m P).withDensity (fun z => ENNReal.ofReal (e z)) = _
  rw [GaussianDensity.proof m P hP]
  change (volume.withDensity (fun z => ENNReal.ofReal (p z))).withDensity
    (fun z => ENNReal.ofReal (e z)) = _
  rw [← withDensity_mul _ hp he]
  congr 1
  funext z
  have hp₀ : 0 ≤ p z := by unfold p; positivity
  change ENNReal.ofReal (p z) * ENNReal.ofReal (e z) = ENNReal.ofReal (ρ z)
  rw [← ENNReal.ofReal_mul hp₀]
  congr 1
  dsimp only [p, e, ρ, c]
  rw [Real.exp_sub, Real.exp_neg]
  ring

/-- The ordinary score divergence agrees pointwise with the weak tilted Gaussian
divergence for continuously differentiable coordinate fields. -/
theorem tilted_divergence_of_weak (P : Matrix I I ℝ) (m : I → ℝ) (hP : P.PosDef)
    (W : (I → ℝ) → ℝ) (hW : ContDiff ℝ 1 W)
    (u : (I → ℝ) → I → ℝ) (hu : ∀ i, ContDiff ℝ 1 (fun z => u z i))
    (r : (I → ℝ) → ℝ) (hr : Continuous r)
    (hZ : 0 < ∫ z, Real.exp (-W z) ∂gaussianCoords m P)
    (hweak : ∀ φ, IsGaussianWeakTest φ →
      (∫ z, (∑ i, coordDeriv i φ z * u z i) ∂(gaussianCoords m P).tilted (fun z => -W z)) =
      ∫ z, r z * φ z ∂(gaussianCoords m P).tilted (fun z => -W z)) :
    ∀ z, coordDiv (fun z i => gaussianScore m P z i + coordDeriv i W z) u z = r z := by
  let Z := ∫ z, Real.exp (-W z) ∂gaussianCoords m P
  let c := (Real.sqrt P.det * (2 * Real.pi) ^ ((Fintype.card I : ℝ) / 2))⁻¹ / Z
  let Q := fun z => ((z - m) ⬝ᵥ (P⁻¹ *ᵥ (z - m))) / 2
  let ρ := fun z => c * Real.exp (-Q z - W z)
  have hQ : ContDiff ℝ 1 Q := by
    unfold Q mulVec dotProduct
    fun_prop
  have hρ : ContDiff ℝ 1 ρ := contDiff_const.mul ((hQ.neg.sub hW).exp)
  have hc : 0 < c := by
    dsimp only [c]
    exact div_pos (inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr hP.det_pos)
      (Real.rpow_pos_of_pos (by positivity) _))) hZ
  have hp (z : I → ℝ) : 0 < ρ z := mul_pos hc (Real.exp_pos _)
  have hμ : (gaussianCoords m P).tilted (fun z => -W z) =
      volume.withDensity (fun z => ENNReal.ofReal (ρ z)) := by
    simpa only [ρ, Q, c, Z, neg_div] using tilted_gaussian_density P m hP W hW.continuous
  have h := coord_divergence_of_weak ρ u r hρ (fun z => (hp z).le) hu hr (by
    intro φ hφ
    rw [← hμ]
    exact hweak φ hφ)
  have hsym : P⁻¹ᵀ = P⁻¹ := by rw [transpose_nonsing_inv, hP.isHermitian.isSymm.eq]
  have hd (z : I → ℝ) (i : I) : coordDeriv i ρ z =
      -ρ z * (gaussianScore m P z i + coordDeriv i W z) := by
    have hq := quadratic_coordDeriv P⁻¹ hsym m z i
    change coordDeriv i Q z = gaussianScore m P z i at hq
    have h' := (((hQ.differentiable one_ne_zero z).hasFDerivAt.neg.sub
      (hW.differentiable one_ne_zero z).hasFDerivAt).exp).const_mul c
    change HasFDerivAt ρ _ z at h'
    rw [coordDeriv, h'.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, _root_.sub_apply,
      _root_.neg_apply, smul_eq_mul]
    change c * (Real.exp (-Q z - W z) * (-coordDeriv i Q z - coordDeriv i W z)) = _
    rw [hq]
    dsimp only [ρ]
    ring
  intro z
  have hprod (i : I) : coordDeriv i (fun x => ρ x * u x i) z =
      ρ z * coordDeriv i (fun x => u x i) z + u z i * coordDeriv i ρ z := by
    rw [coordDeriv, fderiv_fun_mul (hρ.differentiable one_ne_zero z)
      ((hu i).differentiable one_ne_zero z)]
    simp only [_root_.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      coordDeriv]
  have hz := h z
  simp_rw [hprod, hd] at hz
  have he : -(∑ i, (ρ z * coordDeriv i (fun x => u x i) z +
      u z i * (-ρ z * (gaussianScore m P z i + coordDeriv i W z)))) =
      ρ z * coordDiv (fun z i => gaussianScore m P z i + coordDeriv i W z) u z := by
    unfold coordDiv
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he] at hz
  exact mul_left_cancel₀ (hp z).ne' hz

end SigmaModel.Bg
