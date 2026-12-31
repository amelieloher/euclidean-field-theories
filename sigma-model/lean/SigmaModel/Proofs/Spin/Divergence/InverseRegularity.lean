module

public import SigmaModel.Proofs.Bg.Gauss2.Inverse.NeumannEnvelope
public import SigmaModel.Defs.Spin.Inverse
public import SigmaModel.Proofs.Bg.Gauss2.Inverse.Neumann
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Scalar
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Continuous first derivatives of the finite Gaussian inverse

L3345–L3356 and L3364. The weak Gaussian inverse can be differentiated
once when the source and its first derivative are bounded.
-/

public section

open MeasureTheory Finset Real Set
open scoped Matrix

namespace SigmaModel.Bg.GaussianInverse

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Differentiation of the angle integral with a bounded C¹ source. -/
theorem gaussianG0_cOne_derivative (P : Matrix I I ℝ) (m : I → ℝ)
    (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ 1 f) {A B : ℝ}
    (hA : ∀ z, |f z| ≤ A) (hB : ∀ z, ‖fderiv ℝ f z‖ ≤ B) (i : I) :
    ContDiff ℝ 1 (fun z => gaussianG0 P m f z i) ∧
    ∀ z, HasFDerivAt (fun z => gaussianG0 P m f z i)
      (∫ p : ℝ × (I → ℝ), (p.2 i * cos p.1) • fderiv ℝ f (gaussianAngle m z p.2 p.1)
        ∂(volume.restrict (Ioc 0 (π / 2))).prod (gaussianCoords 0 P)) z := by
  let ν := gaussianCoords (0 : I → ℝ) P
  let τ := volume.restrict (Ioc 0 (π / 2))
  let F (z : I → ℝ) (p : ℝ × (I → ℝ)) := p.2 i * f (gaussianAngle m z p.2 p.1)
  let D (z : I → ℝ) (p : ℝ × (I → ℝ)) :=
    (p.2 i * cos p.1) • fderiv ℝ f (gaussianAngle m z p.2 p.1)
  have hnorm : Integrable (fun p : ℝ × (I → ℝ) => |p.2 i|) (τ.prod ν) :=
    (((coord_memLp P i 1 (by simp)).integrable le_rfl).norm).comp_snd τ
  have hFc (z : I → ℝ) : Continuous (F z) := by
    simp only [F, angle_eq]
    have := hf.continuous
    fun_prop
  have hFi (z : I → ℝ) : Integrable (F z) (τ.prod ν) := by
    refine (hnorm.const_mul A).mono' (hFc z).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [show F z p = p.2 i * f (gaussianAngle m z p.2 p.1) by rfl,
      norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hA _) (abs_nonneg _)
  have hDc (z : I → ℝ) : Continuous (D z) := by
    simp only [D, angle_eq]
    have := hf.continuous_fderiv one_ne_zero
    fun_prop
  have hb (z : I → ℝ) (p : ℝ × (I → ℝ)) : ‖D z p‖ ≤ B * |p.2 i| := by
    rw [show D z p = (p.2 i * cos p.1) • fderiv ℝ f (gaussianAngle m z p.2 p.1) by rfl,
      norm_smul, Real.norm_eq_abs, abs_mul, mul_comm B]
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
      (hB _) (norm_nonneg _) (abs_nonneg _)
  have hd (z : I → ℝ) (p : ℝ × (I → ℝ)) : HasFDerivAt (fun z => F z p) (D z p) z := by
    have h := ((hf.differentiable one_ne_zero _).hasFDerivAt.comp z
      (hasFDerivAt_angle_input m z p.2 p.1)).const_mul (p.2 i)
    refine h.congr_fderiv ?_
    ext v
    simp [D, mul_assoc]
  have hfield : (fun z => gaussianG0 P m f z i) = fun z => ∫ p, F z p ∂τ.prod ν := by
    funext z
    exact (integral_prod _ (hFi z)).symm
  have hdiff (z : I → ℝ) :
      HasFDerivAt (fun z => gaussianG0 P m f z i) (∫ p, D z p ∂τ.prod ν) z := by
    rw [hfield]
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
      (Filter.Eventually.of_forall fun z => (hFi z).aestronglyMeasurable) (hFi z)
      (hDc z).aestronglyMeasurable (ae_of_all _ fun p z _ => hb z p)
      (hnorm.const_mul B) (ae_of_all _ fun p z _ => hd z p)
  have hcontD : Continuous (fun z => ∫ p, D z p ∂τ.prod ν) := by
    refine continuous_of_dominated (fun z => (hDc z).aestronglyMeasurable)
      (fun z => ae_of_all _ (hb z)) (hnorm.const_mul B) (ae_of_all _ fun p => ?_)
    simp only [D, angle_eq]
    have := hf.continuous_fderiv one_ne_zero
    fun_prop
  exact ⟨contDiff_one_iff_hasFDerivAt.2 ⟨_, hcontD, hdiff⟩, hdiff⟩

end SigmaModel.Bg.GaussianInverse

namespace SigmaModel.SpinDivergence

open Bg Bg.GaussianInverse

variable {I : Type} [Fintype I] [DecidableEq I]

/-- All terms of the finite inverse are continuously differentiable.
The boundedness and derivative envelopes are those in the weak and local inverse. -/
theorem spin_inverse_cOne (P : Matrix I I ℝ) (m : I → ℝ)
    (W f : (I → ℝ) → ℝ) (hP : P.PosDef)
    (hW : ContDiff ℝ 2 W) (hf : ContDiff ℝ 1 f)
    (A D : ℝ) (s a : I → ℝ) (H : Matrix I I ℝ)
    (hA : ∀ z, |f z| ≤ A) (hD : ∀ z, |W z| ≤ D)
    (hs : ∀ z i, |coordDeriv i W z| ≤ s i)
    (hH : ∀ z i j, |coordDeriv j (coordDeriv i W) z| ≤ H i j)
    (ha : ∀ z i, |coordDeriv i f z| ≤ a i) (J : ℕ) :
    ContDiff ℝ 1 (fun z => fun i => spinInverse P m W f J z i) := by
  let N := spinInverseEnvelope P s H
  let T := spinInverseStep P m W
  let K := ∑ i, s i * (Real.pi / 2) * Real.sqrt (P i i)
  have hB (h : ℕ) : ∀ z, |(T^[h] f) z| ≤ A * K ^ h := by
    cases h with
    | zero => simpa only [Function.iterate_zero_apply, pow_zero, mul_one] using hA
    | succ h =>
      exact (GaussianNeumannInverse.proof P m W f A D s h hP
        ((abs_nonneg _).trans (hA 0)) ((abs_nonneg _).trans (hD 0))
        (fun i => (abs_nonneg _).trans (hs 0 i)) (hW.of_le (by decide))
        hD hs hf.continuous.measurable hA).2.2.2.2.1
  have hE (h : ℕ) := GaussianNeumannEnvelope.proof P m W f a s H hP hW hf hs hH ha h
  have hterm (h : ℕ) (i : I) : ContDiff ℝ 1 (fun z => gaussianG0 P m (T^[h] f) z i) := by
    exact (gaussianG0_cOne_derivative P m _ (hE h).1 (hB h)
      (fun z => opNorm_bound_of_coords ((hE h).2.1 z)) i).1
  apply contDiff_pi.mpr
  intro i
  exact ContDiff.sum fun h _ => hterm h i

end SigmaModel.SpinDivergence
