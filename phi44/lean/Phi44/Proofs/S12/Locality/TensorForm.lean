module

public import Phi44.Statements.S12.Integration
public import Phi44.Defs.S1314.Corrector
import Phi44.Proofs.S12.Locality.Bonds
import Phi44.Proofs.S12.Locality.Hessian
import Phi44.Proofs.S12.Locality.Weak
import Phi44.Proofs.S12.OneForm.L2Calculus
import Mathlib.Tactic.Ring

/-!
# One-form positivity on disjoint tensor supports

For (S \times S') with (S \cap S' = \varnothing), the two one-form
identities use disjoint sets of spin derivative directions, as in the
proof at paper lines 4185–4189.
-/

open Filter MeasureTheory Finset
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs

open Locality

variable {L : ℕ} [NeZero L]

/-- Every Hessian entry in a one-form pairing is integrable.
Diagonal terms follow from the identity on the corresponding single site. -/
public theorem locality_hessian_integrable (hOne : OneFormIdentity.Stmt)
    (mass g : ℝ) (hg : 0 < g) {v : TorusField L → TorusSite L → ℂ}
    {G : TorusField L → TorusSite L → TorusSite L → ℂ}
    (hG : ∀ i, IsWeakGrad (torusGibbs L mass g) (fun φ => v φ i) (fun φ j => G φ i j))
    (i j : TorusSite L) :
    Integrable (fun φ => conj (v φ i) * (gibbsHessian L mass g φ i j : ℂ) * v φ j)
      (torusGibbs L mass g) := by
  by_cases hij : i = j
  · subst j
    let a (j : TorusSite L) : ℂ := if j = i then 1 else 0
    let w φ j := a j * v φ j
    let J φ j k := a j * G φ j k
    have hz (φ : TorusField L) (j : TorusSite L) (h : j ∉ ({i} : Finset _)) : w φ j = 0 := by
      simp only [mem_singleton] at h
      simp [w, a, h]
    have hi := (hOne L mass g hg {i} w J hz (fun j => locality_weakGrad_mul (hG j) (a j))).2.1
    convert hi using 1
    funext φ
    rw [← locality_gibbsHessian_eq]
    rw [sum_eq_single i (fun j _ hj => by simp [w, a, hj]) (by simp)]
    rw [sum_eq_single i (fun j _ hj => by simp [w, a, hj]) (by simp)]
    simp [w, a]
  · simp_rw [locality_hessian_bonds mass g _ i j hij, mul_right_comm (conj (v _ i))]
    exact (OneForm.integrableInner (hG i).1 (hG j).1).mul_const _

/-- Nonnegativity of the one-form restricted to its support directions. -/
public theorem locality_oneform_supported (hOne : OneFormIdentity.Stmt)
    (mass g : ℝ) (hg : 0 < g) (S : Finset (TorusSite L))
    {v : TorusField L → TorusSite L → ℂ} {G : TorusField L → TorusSite L → TorusSite L → ℂ}
    (hG : ∀ i, IsWeakGrad (torusGibbs L mass g) (fun φ => v φ i) (fun φ j => G φ i j))
    (w : TorusSite L → ℝ) (hw : ∀ i ∉ S, w i = 0) :
    let μ := torusGibbs L mass g
    0 ≤ (∑ i, ∑ j ∈ S, w i ^ 2 * ∫ φ, ‖G φ i j‖ ^ 2 ∂μ) +
      ∑ i, ∑ j, w i * w j *
        (∫ φ, (conj (v φ i) * (gibbsHessian L mass g φ i j : ℂ) * v φ j).re ∂μ) := by
  intro μ
  have hz (φ : TorusField L) (i : TorusSite L) (hi : i ∉ S) : (w i : ℂ) * v φ i = 0 := by
    simp [hw i hi]
  have hi := (hOne L mass g hg S (fun φ i => (w i : ℂ) * v φ i)
    (fun φ i j => (w i : ℂ) * G φ i j) hz (fun i => locality_weakGrad_mul (hG i) _)).2.2
  have hn := hi.ge
  have hn' : 0 ≤ (∑ i ∈ S, ∑ j ∈ S, (∫⁻ φ, ‖(w i : ℂ) * G φ i j‖ₑ ^ 2 ∂μ).toReal) +
    (∫ φ, (∑ i, ∑ j, conj ((w i : ℂ) * v φ i) *
      (hessian (gibbsEnergy L mass g) φ i j : ℂ) * ((w j : ℂ) * v φ j)).re ∂μ) :=
    (add_nonneg ENNReal.toReal_nonneg (mul_nonneg (by norm_num)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ENNReal.toReal_nonneg))).trans hn
  have hq (i j : TorusSite L) :
      (∫⁻ φ, ‖(w i : ℂ) * G φ i j‖ₑ ^ 2 ∂μ).toReal =
        w i ^ 2 * ∫ φ, ‖G φ i j‖ ^ 2 ∂μ := by
    rw [OneForm.sqNormReal ((hG i).2.1 j |>.const_mul (w i : ℂ)), ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun φ => by
      change ‖(w i : ℂ) * G φ i j‖ ^ 2 = _
      rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have he (φ : TorusField L) :
      (∑ i, ∑ j, conj ((w i : ℂ) * v φ i) *
        (hessian (gibbsEnergy L mass g) φ i j : ℂ) * ((w j : ℂ) * v φ j)).re =
      ∑ i, ∑ j, w i * w j * (conj (v φ i) * (gibbsHessian L mass g φ i j : ℂ) * v φ j).re := by
    simp_rw [← locality_gibbsHessian_eq]
    have he (i j : TorusSite L) :
        (conj ((w i : ℂ) * v φ i) * (gibbsHessian L mass g φ i j : ℂ) * ((w j : ℂ) * v φ j)).re =
          w i * w j * (conj (v φ i) * (gibbsHessian L mass g φ i j : ℂ) * v φ j).re := by
      simp only [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
      ring
    change Complex.reCLM (∑ i, ∑ j, _) = _
    simp only [map_sum]
    simp_rw [show ∀ i j, Complex.reCLM (conj ((w i : ℂ) * v φ i) *
      (gibbsHessian L mass g φ i j : ℂ) * ((w j : ℂ) * v φ j)) = _ from he]
  have hInt (i j : TorusSite L) : Integrable (fun φ =>
      w i * w j * (conj (v φ i) * (gibbsHessian L mass g φ i j : ℂ) * v φ j).re) μ :=
    (locality_hessian_integrable hOne mass g hg hG i j).re.const_mul _
  have hf : (∫ φ, (∑ i, ∑ j, conj ((w i : ℂ) * v φ i) *
      (hessian (gibbsEnergy L mass g) φ i j : ℂ) * ((w j : ℂ) * v φ j)).re ∂μ) =
      ∑ i, ∑ j, w i * w j *
        (∫ φ, (conj (v φ i) * (gibbsHessian L mass g φ i j : ℂ) * v φ j).re ∂μ) := by
    simp_rw [he]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hInt i j)]
    exact sum_congr rfl fun i _ => by
      rw [integral_finsetSum _ (fun j _ => hInt i j)]
      simp_rw [integral_const_mul]
  have hD : (∑ i ∈ S, ∑ j ∈ S, (∫⁻ φ, ‖(w i : ℂ) * G φ i j‖ₑ ^ 2 ∂μ).toReal) =
       ∑ i, ∑ j ∈ S, w i ^ 2 * ∫ φ, ‖G φ i j‖ ^ 2 ∂μ := by
    simp_rw [hq]
    exact sum_subset (subset_univ S) fun i _ hi => by simp [hw i hi]
  rwa [hD, hf] at hn'

end Phi44.Proofs
