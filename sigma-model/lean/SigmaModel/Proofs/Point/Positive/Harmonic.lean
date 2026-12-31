module

public import SigmaModel.Proofs.Point.Positive.Pinned
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Existence
public import SigmaModel.Proofs.Bg.Sphere.HarmonicsZonal.Zonal

/-! # Zonal reduction for PointPositive (L7811)
The traceless phase tensor is the real part of the power of the null coordinate vector,
as in this repository's Bg/Sphere/Harmonics/Existence.lean.
-/

public section

open MeasureTheory Finset
open scoped InnerProductSpace

namespace SigmaModel.PointPositive

noncomputable section

open Bg

variable {n l : ℕ}

private def phaseAxis (a b j : Fin n) : ℂ := if j = a then 1 else if j = b then Complex.I else 0

private theorem phaseAxis_null (a b : Fin n) (hab : a ≠ b) :
    (∑ j, phaseAxis a b j * phaseAxis a b j) = 0 := by
  classical
  have he : (∑ j ∈ univ.erase a, phaseAxis a b j * phaseAxis a b j) =
      Complex.I * Complex.I := by
    calc
      _ = phaseAxis a b b * phaseAxis a b b := by
        apply sum_eq_single b
        · intro j hj hjb
          simp [phaseAxis, ne_of_mem_erase hj, hjb]
        · simp [hab.symm]
      _ = _ := by simp [phaseAxis, hab.symm]
  rw [← sum_erase_add _ _ (mem_univ a), he]
  simp [phaseAxis, ← pow_two, Complex.I_sq]

/-- Real tensor detecting the real part of the phase power. -/
def phaseTensor (l : ℕ) (a b : Fin n) : SpinTensor n l :=
  WithLp.toLp 2 fun i => (∏ d, phaseAxis a b (i d)).re

theorem phaseTensor_mem (a b : Fin n) (hab : a ≠ b) :
    phaseTensor l a b ∈ symTraceless n l := by
  classical
  constructor
  · intro σ i
    exact congrArg Complex.re (Equiv.prod_comp σ (fun d => phaseAxis a b (i d)))
  · intro s t hst i
    change (∑ j, Complex.re (∏ d, phaseAxis a b
      (Function.update (Function.update i s j) t j d))) = 0
    have hprod (j : Fin n) :
        (∏ d, phaseAxis a b (Function.update (Function.update i s j) t j d)) =
          (phaseAxis a b j * phaseAxis a b j) *
            ∏ d ∈ (univ.erase s).erase t, phaseAxis a b (i d) := by
      let f d := phaseAxis a b (Function.update (Function.update i s j) t j d)
      change (∏ d, f d) = _
      rw [← mul_prod_erase univ f (mem_univ s),
        ← mul_prod_erase _ f (mem_erase.mpr ⟨hst.symm, mem_univ t⟩), ← mul_assoc]
      have hs : f s = phaseAxis a b j := by simp [f, hst]
      have ht : f t = phaseAxis a b j := by simp [f]
      rw [hs, ht]
      congr 1
      refine prod_congr rfl fun d hd => ?_
      dsimp only [f]
      rw [Function.update_of_ne (ne_of_mem_erase hd),
        Function.update_of_ne (ne_of_mem_erase (mem_of_mem_erase hd))]
    simp_rw [hprod]
    change (∑ j, Complex.reLm ((phaseAxis a b j * phaseAxis a b j) * _)) = 0
    rw [← map_sum, ← sum_mul, phaseAxis_null a b hab, zero_mul, map_zero]

/-- The traceless phase tensor evaluates to the real part of the phase power. -/
theorem inner_phaseTensor (a b : Fin n) (hab : a ≠ b) (v : Amb n) :
    inner ℝ (spinPower l v) (phaseTensor l a b) = (phase a b v ^ l).re := by
  classical
  have hsum : (∑ j, phaseAxis a b j * (v j : ℂ)) = phase a b v := by
    have h : (∑ j ∈ univ.erase a, phaseAxis a b j * (v j : ℂ)) =
        Complex.I * (v b : ℂ) := by
      calc
        _ = phaseAxis a b b * (v b : ℂ) := by
          apply sum_eq_single b
          · intro j hj hjb
            simp [phaseAxis, ne_of_mem_erase hj, hjb]
          · simp [hab.symm]
        _ = _ := by simp [phaseAxis, hab.symm]
    rw [← sum_erase_add _ _ (mem_univ a), h]
    simp [phase, phaseAxis, add_comm]
  rw [← hsum]
  have hexp : (∑ j, phaseAxis a b j * (v j : ℂ)) ^ l =
      ∑ i : Fin l → Fin n, ∏ d, phaseAxis a b (i d) * (v (i d) : ℂ) := by
    rw [← Fintype.prod_sum (fun (_ : Fin l) (j : Fin n) => phaseAxis a b j * (v j : ℂ))]
    simp
  rw [hexp]
  change _ = Complex.reLm _
  rw [map_sum]
  simp only [PiLp.inner_apply, Real.inner_apply, spinPower, phaseTensor]
  refine sum_congr rfl fun i _ => ?_
  change _ = (∏ d, phaseAxis a b (i d) * (v (i d) : ℂ)).re
  rw [prod_mul_distrib, ← Complex.ofReal_prod, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  ring

/-- Evaluation of the normalized projection on a traceless phase tensor. -/
theorem inner_harmonic_phaseTensor (a b : Fin n) (hab : a ≠ b)
    (P : SpinTensor n l →L[ℝ] SpinTensor n l) (c : ℝ) (h : IsSpinHarmonic P c)
    (v : Amb n) :
    inner ℝ (spinHarmonic P c v) (phaseTensor l a b) = c * (phase a b v ^ l).re := by
  have hp := (h.2.1 (spinPower l v)).2 (phaseTensor l a b)
    ((Harmonics.isSymmetricTraceless_iff_mem _).2 (phaseTensor_mem a b hab))
  rw [inner_sub_left, sub_eq_zero] at hp
  rw [spinHarmonic, real_inner_smul_left, ← hp, inner_phaseTensor a b hab]

@[expose] def tensorRotLinear (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    SpinTensor n l →ₗ[ℝ] SpinTensor n l where
  toFun := tensorRot g
  map_add' u v := by
    ext i
    change (∑ j, (u j + v j) * (∏ k, g (EuclideanSpace.single (j k) 1) (i k))) =
      (∑ j, u j * (∏ k, g (EuclideanSpace.single (j k) 1) (i k))) +
        ∑ j, v j * (∏ k, g (EuclideanSpace.single (j k) 1) (i k))
    simp only [add_mul, sum_add_distrib]
  map_smul' r v := by
    ext i
    change (∑ j, (r * v j) * (∏ k, g (EuclideanSpace.single (j k) 1) (i k))) =
      r * ∑ j, v j * (∏ k, g (EuclideanSpace.single (j k) 1) (i k))
    simp only [mul_assoc, mul_sum]

/-- Orthogonal tensor action as a continuous linear map. -/
@[expose] def tensorRotCLM (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    SpinTensor n l →L[ℝ] SpinTensor n l := (tensorRotLinear g).toContinuousLinearMap

@[simp] theorem tensorRotCLM_apply (g : Amb n ≃ₗᵢ[ℝ] Amb n) (v : SpinTensor n l) :
    tensorRotCLM g v = tensorRot g v := rfl

/-- Orthogonal tensor action preserves the real inner product. -/
theorem tensorRot_inner (g : Amb n ≃ₗᵢ[ℝ] Amb n) (u v : SpinTensor n l) :
    inner ℝ (tensorRot g u) (tensorRot g v) = inner ℝ u v := by
  have h := norm_add_sq_real (tensorRot g u) (tensorRot g v)
  have hadd : tensorRot g (u + v) = tensorRot g u + tensorRot g v :=
    (tensorRotLinear g).map_add u v
  rw [← hadd, Harmonics.tensorRot_norm, Harmonics.tensorRot_norm, Harmonics.tensorRot_norm,
    norm_add_sq_real] at h
  linarith only [h]

/-- Normalized harmonic projection varies continuously on the sphere. -/
theorem continuous_spinHarmonic (P : SpinTensor n l →L[ℝ] SpinTensor n l) (c : ℝ) :
    Continuous (spinHarmonic P c) := by
  have h : Continuous (spinPower l : Amb n → SpinTensor n l) := continuous_tensorPow l
  exact (P.continuous.comp h).const_smul c

/-- A weighted integral of harmonic tensors lies in the symmetric traceless subspace. -/
theorem integral_spinHarmonic_mem {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : SpinTensor n l →L[ℝ] SpinTensor n l) (c : ℝ) (h : IsSpinHarmonic P c)
    (w : Ω → ℝ) (v : Ω → Amb n)
    (hi : Integrable (fun q => w q • spinHarmonic P c (v q)) μ) :
    IsSymmetricTraceless (∫ q, w q • spinHarmonic P c (v q) ∂μ) := by
  have hproj := (HarmonicDefs.proof n l P c h).1
  let F (q : Ω) := w q • spinHarmonic P c (v q)
  have hF (q : Ω) : P (F q) = F q := by
    simp only [F, spinHarmonic, map_smul, hproj]
    have hh : (symTraceless n l).starProjection (spinPower l (v q)) ∈ symTraceless n l :=
      ((symTraceless n l).orthogonalProjectionOnto (spinPower l (v q))).property
    rw [Submodule.starProjection_eq_self_iff.mpr hh]
  have hI := P.integral_comp_comm (show Integrable F μ from hi)
  simp_rw [hF] at hI
  change IsSymmetricTraceless (∫ q, F q ∂μ)
  rw [hI]
  exact (h.2.1 _).1

end

end SigmaModel.PointPositive
