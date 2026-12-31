module

public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Differential
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow
public import SigmaModel.Proofs.Compact.MinimumMatch.Smooth

/-!
# A common infinitesimal rotation of an equivariant tensor, P2:L4950
This bound depends on the dimension and rank, and is independent of the number of spins.
-/

public section

namespace SigmaModel.CalCancelContraction

open Bg Compact NormedSpace

noncomputable section

private abbrev End (n : ℕ) := Amb n →L[ℝ] Amb n

private def tensorAction {n l : ℕ} (p : End n × SpinTensor n l) : SpinTensor n l :=
  WithLp.toLp 2 fun i => ∑ j, p.2 j * ∏ a, p.1 (EuclideanSpace.single (j a) 1) (i a)

private theorem tensorAction_smooth (n l : ℕ) :
    ContDiff ℝ 1 (tensorAction (n := n) (l := l)) := by
  apply PiLp.contDiff_toLp.comp
  apply contDiff_pi.mpr
  intro i
  refine ContDiff.sum fun j _ => ?_
  apply ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd).mul
  apply contDiff_prod
  intro a _
  apply (EuclideanSpace.proj (𝕜 := ℝ) (i a)).contDiff.comp
  exact contDiff_fst.clm_apply contDiff_const

private theorem tensorAction_smul {n l : ℕ} (R : End n) (T : SpinTensor n l) (c : ℝ) :
    tensorAction (R, c • T) = c • tensorAction (R, T) := by
  ext i
  change (∑ j, (c * T j) * ∏ a, R (EuclideanSpace.single (j a) 1) (i a)) = _
  simp only [tensorAction, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

local instance {n l : ℕ} : NormedAddCommGroup ((Amb n →L[ℝ] Amb n) →L[ℝ] SpinTensor n l) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance {n l : ℕ} : NormedSpace ℝ ((Amb n →L[ℝ] Amb n) →L[ℝ] SpinTensor n l) :=
  ContinuousLinearMap.toNormedSpace

private theorem tensorAction_derivative (n l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : End n) (T : SpinTensor n l),
    ‖fderiv ℝ tensorAction (1, T) (A, 0)‖ ≤ C * ‖A‖ * ‖T‖ := by
  let J := ContinuousLinearMap.inl ℝ (End n) (SpinTensor n l)
  let M (T : SpinTensor n l) := (fderiv ℝ tensorAction (1, T)).comp J
  have hM : Continuous M := by
    exact (((tensorAction_smooth n l).continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  obtain ⟨C, hC⟩ :=
    (isCompact_sphere (0 : SpinTensor n l) 1).bddAbove_image hM.norm.continuousOn
  let C' := max 1 C
  have hs (T : SpinTensor n l) (hT : ‖T‖ = 1) : ‖M T‖ ≤ C' :=
    (hC ⟨T, by simpa using hT, rfl⟩).trans (le_max_right _ _)
  have hDeriv (T : SpinTensor n l) :
      HasFDerivAt (fun R => tensorAction (R, T)) (M T) (1 : End n) := by
    have h := ((tensorAction_smooth n l).differentiable one_ne_zero (1, T)).hasFDerivAt
    have hJ : HasFDerivAt (fun R : End n => (R, T)) J 1 := by
      convert (hasFDerivAt_id (𝕜 := ℝ) (1 : End n)).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) T (1 : End n)) using 1
      · rfl
      · ext R <;> rfl
    exact h.comp (1 : End n) hJ
  have hom (T : SpinTensor n l) (t : ℝ) : M (t • T) = t • M T := by
    refine (hDeriv (t • T)).unique ((hDeriv T).const_smul t |>.congr_of_eventuallyEq ?_)
    exact Filter.Eventually.of_forall fun R => tensorAction_smul R T t
  have hop (T : SpinTensor n l) : ‖M T‖ ≤ C' * ‖T‖ := by
    by_cases hT : T = 0
    · have h0 := hom T 0
      simp only [zero_smul] at h0
      simp [hT, h0]
    · let U := ‖T‖⁻¹ • T
      have hU : ‖U‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hT
      have he : ‖T‖ • U = T := by
        simp only [U, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hT), one_smul]
      conv_lhs => rw [← he, hom, norm_smul, Real.norm_of_nonneg (norm_nonneg T)]
      rw [mul_comm C']
      exact mul_le_mul_of_nonneg_left (hs U hU) (norm_nonneg _)
  refine ⟨C', zero_lt_one.trans_le (le_max_left _ _), fun A T => ?_⟩
  change ‖M T A‖ ≤ _
  calc
    _ ≤ ‖M T‖ * ‖A‖ := (M T).le_opNorm A
    _ ≤ (C' * ‖T‖) * ‖A‖ := mul_le_mul_of_nonneg_right (hop T) (norm_nonneg _)
    _ = _ := by ring

/-- The derivative of a tensor under a common rotation is bounded by the product of the
generator norm and tensor norm. Equivariance only needs to hold along the orbit in question. -/
theorem common_rotation_derivative (n l : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {X : Type} [Fintype X] (G : Config X n → SpinTensor n l) (q : Config X n)
      (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A),
    DifferentiableAt ℝ (normalizedExtension G) (ambientConfig q) →
    (∀ t, G (rotConfig (rotationExpIso A hA t) q) =
      tensorRot (rotationExpIso A hA t) (G q)) →
    ‖fderiv ℝ (normalizedExtension G) (ambientConfig q) (fun x => A (q x))‖ ≤
      C * ‖A‖ * ‖G q‖ := by
  obtain ⟨C, hC, hbound⟩ := tensorAction_derivative n l
  refine ⟨C, hC, ?_⟩
  intro X _ G q A hA hd he
  let p := fun t : ℝ => ambientConfig (rotConfig (rotationExpIso A hA t) q)
  have h0 : p 0 = ambientConfig q := by
    funext x
    change exp ((0 : ℝ) • A) (q x : Amb n) = q x
    rw [rotationExp_zero]
    rfl
  have hp : HasDerivAt p (fun x => A (q x)) 0 := by
    apply hasDerivAt_pi.mpr
    intro x
    simpa only [p, ambientConfig, rotConfig, rotSpin, rotationExpIso_apply,
      rotationExp_zero, one_apply_eq_self] using
      hasDerivAt_rotationExp_apply A 0 (q x : Amb n)
  have hf : HasFDerivAt (normalizedExtension G)
      (fderiv ℝ (normalizedExtension G) (ambientConfig q)) (p 0) := by
    rw [h0]
    exact hd.hasFDerivAt
  have hleft := hf.comp_hasDerivAt 0 hp
  have hr : HasDerivAt (fun t : ℝ => (exp (t • A), G q)) (A, 0) 0 := by
    have hh : HasDerivAt (fun t : ℝ => exp (t • A)) A 0 := by
      simpa only [rotationExp_zero, mul_one] using hasDerivAt_exp_smul_const' A (0 : ℝ)
    exact hh.prodMk (hasDerivAt_const 0 (G q))
  have hright := ((tensorAction_smooth n l).differentiable one_ne_zero (1, G q)).hasFDerivAt
  have hh := hright.comp_hasDerivAt_of_eq 0 hr (by simp only [rotationExp_zero])
  have heq : normalizedExtension G ∘ p =
      tensorAction ∘ (fun t : ℝ => (exp (t • A), G q)) := by
    funext t
    rw [Function.comp_apply, Function.comp_apply]
    change normalizedExtension G (ambientConfig (rotConfig (rotationExpIso A hA t) q)) = _
    unfold ambientConfig
    rw [CompactMinimumComparison.normalizedExtension_coe, he t]
    rfl
  rw [heq] at hleft
  rw [hleft.unique hh]
  exact hbound A (G q)

end
end SigmaModel.CalCancelContraction
