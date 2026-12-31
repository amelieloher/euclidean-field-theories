module

public import SigmaModel.Proofs.Spin.Covariance.Leading
public import SigmaModel.Proofs.Spin.Source.LeadingPolynomials

/-!
# Degree-one Taylor coefficient

L3688–L3691. After the degree-one tensor readout the linear coefficient
is the projected Gaussian row.
-/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg SpinSource MeasureTheory
open scoped RealInnerProductSpace

private theorem symTraceless_one (n : ℕ) : symTraceless n 1 = ⊤ := by
  apply top_unique
  intro T _
  constructor
  · intro σ I
    have h : I ∘ σ = I := by
      funext a
      exact congrArg I (Subsingleton.elim (σ a) a)
    rw [h]
  · intro a b hab
    exact (hab (Subsingleton.elim _ _)).elim

/-- Normalization of the ambient degree-one harmonic under the coordinate isometry. -/
theorem harmonic_one_normalized {n : ℕ} (v : Amb n) :
    spinRankOne (harmonic 1 v) = ‖v‖⁻¹ • v := by
  let I : Tensor n 1 ≃ₗᵢ[ℝ] Amb n :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.funUnique (Fin 1) (Fin n))
  have hp : tensorPow 1 v = I.symm v := by
    ext j
    simp [tensorPow, I]
  have hP : (symTraceless n 1).starProjection (tensorPow 1 v) = tensorPow 1 v :=
    Submodule.starProjection_eq_self_iff.mpr (by rw [symTraceless_one]; trivial)
  rw [harmonic, hP, hp, I.symm.norm_map, rankOne_eq]
  change I (‖v‖⁻¹ • I.symm v) = _
  rw [map_smul, I.apply_symm_apply]

/-- The derivative of the degree-one harmonic is the identity on tangent velocities,
after the canonical tensor identification. -/
theorem harmonic_one_tangent_derivative {n : ℕ} (e : Sph n) (v : Amb n)
    (hv : inner ℝ (e : Amb n) v = 0) :
    spinRankOne (fderiv ℝ (harmonic 1) (e : Amb n) v) = v := by
  let I : Tensor n 1 ≃ₗᵢ[ℝ] Amb n :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.funUnique (Fin 1) (Fin n))
  let q := fun t : ℝ => (e : Amb n) + t • v
  have hq : HasDerivAt q v 0 := by
    simpa [q] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (e : Amb n)
  have h0 : q 0 = e := by simp [q]
  have hnorm : ‖q 0‖ = 1 := by simp [h0]
  have hd : HasDerivAt (fun t => ‖q t‖) 0 0 := by
    have h := hq.norm_sq
    rw [h0, hv, mul_zero] at h
    have H := h.sqrt (by rw [hnorm]; norm_num)
    simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), zero_div, hnorm] using H
  have hN := (hd.inv (by simp [hnorm])).smul hq
  have hEq : harmonic 1 = fun w : Amb n => I.symm (‖w‖⁻¹ • w) := by
    funext w
    apply I.injective
    rw [I.apply_symm_apply, ← harmonic_one_normalized, rankOne_eq]
    rfl
  have hN' : HasDerivAt (fun t : ℝ => ‖q t‖⁻¹ • q t) v 0 := by
    change HasDerivAt ((fun t => ‖q t‖)⁻¹ • q) v 0
    simpa [hnorm] using hN
  have hH : HasDerivAt (fun t => harmonic 1 (q t)) (I.symm v) 0 := by
    rw [hEq]
    exact I.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hN'
  have hdiff : DifferentiableAt ℝ (harmonic 1) (e : Amb n) := by
    have he : ‖(e : Amb n)‖ ≠ 0 := by simp
    have hN : DifferentiableAt ℝ (fun w : Amb n => ‖w‖⁻¹ • w) (e : Amb n) :=
      ((differentiableAt_id.norm ℝ (norm_ne_zero_iff.mp he)).inv he).smul differentiableAt_id
    rw [hEq]
    exact I.symm.toContinuousLinearEquiv.differentiableAt.comp _ hN
  have hD := hdiff.hasFDerivAt
  rw [← h0] at hD
  have hD' := hD.comp_hasDerivAt 0 hq
  rw [h0] at hD'
  have h := hD'.unique hH
  rw [h, rankOne_eq]
  exact I.apply_symm_apply v

/-- The globally defined homogeneous polynomial representative of the first
coefficient agrees with the same projected row at every Gaussian argument. -/
theorem polynomial_first_rankOne {X : Type} [Fintype X] {n : ℕ}
    (hn : 2 ≤ n) (e : Sph n) (σ : ℝ) (hσ : 0 < σ)
    (p : X → ℝ) (hp : ∑ x, p x = 1)
    (A₁ : (Fin 1 → Fin n) → (Fin 1 → X × Fin n) → ℝ)
    (A₂ : (Fin 1 → Fin n) → (Fin 2 → X × Fin n) → ℝ)
    (h₁ : ∀ j z, (∀ x, ‖(WithLp.toLp 2 fun k : Fin n => z (x,k) : Amb n)‖ < σ ^ 20) →
      spinWickEval (A₁ j) z = spinHarmonicJet e σ p 1 z j)
    (h₂ : ∀ j z, (∀ x, ‖(WithLp.toLp 2 fun k : Fin n => z (x,k) : Amb n)‖ < σ ^ 20) →
      spinWickEval (A₂ j) z = spinHarmonicJet e σ p 2 z j) :
    ∀ z, spinRankOne (vectorWickEval A₁ z) = projectedRowCLM e p z := by
  intro z
  rw [(harmonic_polynomial_first_two hn (by norm_num : 1 ≤ 1) e σ hσ p hp A₁ A₂ h₁ h₂ z).1,
    projectedRowCLM_apply, harmonic_one_tangent_derivative]
  simp [spinProj, inner_sub_right, real_inner_smul_right]

/-- Exact covariance of the leading harmonic polynomials once their
rank-one coordinate representatives are identified. -/
theorem leading_polynomial_covariance {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (e : Sph n) (C : X → X → ℝ) (hP : (spinCovCoords n C).PosSemidef)
    (m : X × Fin n → ℝ) (p q : X → ℝ)
    (A B : (X × Fin n → ℝ) → Tensor n 1)
    (hA : ∀ z, spinRankOne (A z) = projectedRowCLM e p z)
    (hB : ∀ z, spinRankOne (B z) = projectedRowCLM e q z) :
    spinContractedCovariance (gaussianCoords m (spinCovCoords n C)) A B =
      ((n : ℝ) - 1) * ∑ x, ∑ y, p x * C x y * q y := by
  let I : Tensor n 1 ≃ₗᵢ[ℝ] Amb n :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.funUnique (Fin 1) (Fin n))
  let L := I.symm.toContinuousLinearMap.comp (projectedRowCLM e p)
  let R := I.symm.toContinuousLinearMap.comp (projectedRowCLM e q)
  have hL : A = L := by
    funext z
    apply I.injective
    rw [← show spinRankOne (A z) = I (A z) from rankOne_eq _]
    rw [hA]
    change _ = I (I.symm (projectedRowCLM e p z))
    rw [I.apply_symm_apply]
  have hR : B = R := by
    funext z
    apply I.injective
    rw [← show spinRankOne (B z) = I (B z) from rankOne_eq _]
    rw [hB]
    change _ = I (I.symm (projectedRowCLM e q z))
    rw [I.apply_symm_apply]
  rw [hL, hR]
  have h : spinContractedCovariance (gaussianCoords m (spinCovCoords n C)) L R =
      spinContractedCovariance (gaussianCoords m (spinCovCoords n C))
        (projectedRowCLM e p) (projectedRowCLM e q) := by
    unfold spinContractedCovariance
    rw [gaussian_linear_mean _ _ L, gaussian_linear_mean _ _ R,
      gaussian_linear_mean _ _ (projectedRowCLM e p),
      gaussian_linear_mean _ _ (projectedRowCLM e q)]
    apply integral_congr_ae
    filter_upwards [] with z
    change inner ℝ (I.symm (projectedRowCLM e p z) - I.symm (projectedRowCLM e p m))
      (I.symm (projectedRowCLM e q z) - I.symm (projectedRowCLM e q m)) = _
    simpa only [map_sub] using I.symm.inner_map_map
      (projectedRowCLM e p z - projectedRowCLM e p m)
      (projectedRowCLM e q z - projectedRowCLM e q m)
  rw [h, projected_row_covariance e C hP m p q]

end SigmaModel.SpinCovarianceProof
