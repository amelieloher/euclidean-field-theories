module

public import Phi44.Statements.S12.Integration
public import Phi44.Proofs.S12.Locality.Differentiate
public import Phi44.Proofs.S12.Locality.TensorSum
import Phi44.Proofs.S12.Locality.Green
import Phi44.Proofs.S12.Locality.TensorForm
import Phi44.Proofs.S12.OneForm.L2Calculus
import Phi44.Proofs.S12.OneForm.Quartic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrated matrix elements of the tensor form

These real matrix elements record the form of the twice differentiated
equation and the product-support positivity at paper lines 4185–4191.
-/

open Filter MeasureTheory Finset
open scoped ENNReal ComplexConjugate ContDiff

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

/-- Integrated tensor-component squared norms. -/
@[expose] public noncomputable def localityTensorMass (μ : Measure (TorusField L))
    (U : TorusField L → TorusSite L → TorusSite L → ℂ) (a : TorusSite L × TorusSite L) : ℝ :=
  ∫ φ, ‖U φ a.1 a.2‖ ^ 2 ∂μ

/-- Integrated squared field derivatives of each tensor component. -/
@[expose] public noncomputable def localityTensorGradient (μ : Measure (TorusField L))
    (U : TorusField L → TorusSite L → TorusSite L → ℂ) (a : TorusSite L × TorusSite L) : ℝ :=
  ∑ i, ∫ φ, ‖partialAt (fun ψ => U ψ a.1 a.2) i φ‖ ^ 2 ∂μ

/-- Real correlation of two tensor components. -/
@[expose] public noncomputable def localityTensorPair (μ : Measure (TorusField L))
    (U : TorusField L → TorusSite L → TorusSite L → ℂ) (a b : TorusSite L × TorusSite L) : ℝ :=
  ∫ φ, (conj (U φ a.1 a.2) * U φ b.1 b.2).re ∂μ

/-- Integrated Hessian pairing at fixed second index. -/
@[expose] public noncomputable def localityTensorRowPair (mass g : ℝ) (U : TorusField L → TorusSite L → TorusSite L → ℂ)
    (y x i : TorusSite L) : ℝ :=
  ∫ φ, (conj (U φ x y) * (gibbsHessian L mass g φ x i : ℂ) * U φ i y).re ∂torusGibbs L mass g

/-- Integrated Hessian pairing at fixed first index. -/
@[expose] public noncomputable def localityTensorColPair (mass g : ℝ) (U : TorusField L → TorusSite L → TorusSite L → ℂ)
    (x y j : TorusSite L) : ℝ :=
  ∫ φ, (conj (U φ x y) * (gibbsHessian L mass g φ y j : ℂ) * U φ x j).re ∂torusGibbs L mass g

/-- Real Hessian pairings in the two coordinates. -/
@[expose] public noncomputable def localityTensorPotential (mass g : ℝ)
    (U : TorusField L → TorusSite L → TorusSite L → ℂ) (a b : TorusSite L × TorusSite L) : ℝ :=
  localityTensorMatrix (localityTensorRowPair mass g U) (localityTensorColPair mass g U) a b

private theorem locality_real_pair_symm (c : ℝ) (a b : ℂ) :
    (conj a * (c : ℂ) * b).re = (conj b * (c : ℂ) * a).re := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im]
  ring

omit [NeZero L] in
private theorem locality_hessian_symm (mass g : ℝ) (φ : TorusField L) (i j : TorusSite L) :
    gibbsHessian L mass g φ i j = gibbsHessian L mass g φ j i := by
  by_cases he : i = j
  · rw [he]
  · rw [locality_hessian_bonds mass g φ i j he, locality_hessian_bonds mass g φ j i (Ne.symm he),
      locality_bonds_symm]

public theorem locality_tensor_potential_symm (mass g : ℝ) (U : TorusField L → TorusSite L → TorusSite L → ℂ)
    (a b : TorusSite L × TorusSite L) :
    localityTensorPotential mass g U a b = localityTensorPotential mass g U b a := by
  apply locality_tensor_symm
  · intro j i k
    unfold localityTensorRowPair
    apply integral_congr_ae
    exact ae_of_all _ fun φ => (locality_real_pair_symm _ _ _).trans (by rw [locality_hessian_symm mass g φ i k])
  · intro j i k
    unfold localityTensorColPair
    apply integral_congr_ae
    exact ae_of_all _ fun φ => (locality_real_pair_symm _ _ _).trans (by rw [locality_hessian_symm mass g φ i k])

omit [NeZero L] in
public theorem locality_tensor_pair_le {μ : Measure (TorusField L)}
    (U : TorusField L → TorusSite L → TorusSite L → ℂ)
    (hU : ∀ i j, MemLp (fun φ => U φ i j) 2 μ) (a b : TorusSite L × TorusSite L) :
    localityTensorPair μ U a b ≤ (localityTensorMass μ U a + localityTensorMass μ U b) / 2 := by
  have ha := OneForm.integrableNormSq (hU a.1 a.2)
  have hb := OneForm.integrableNormSq (hU b.1 b.2)
  unfold localityTensorPair localityTensorMass
  rw [← integral_add ha hb, ← integral_div]
  refine integral_mono (OneForm.integrableInner (hU a.1 a.2) (hU b.1 b.2)).re ((ha.add hb).div_const _) ?_
  intro φ
  have hr := Complex.re_le_norm (conj (U φ a.1 a.2) * U φ b.1 b.2)
  rw [norm_mul, Complex.norm_conj] at hr
  exact hr.trans (by nlinarith only [sq_nonneg (‖U φ a.1 a.2‖ - ‖U φ b.1 b.2‖)])

public theorem locality_tensor_potential_off (mass g : ℝ) (U : TorusField L → TorusSite L → TorusSite L → ℂ)
    (a b : TorusSite L × TorusSite L) (hab : a ≠ b) :
    localityTensorPotential mass g U a b =
      -(localityTensorBonds a b * localityTensorPair (torusGibbs L mass g) U a b) := by
  rcases a with ⟨x, y⟩
  rcases b with ⟨i, j⟩
  have hrow (h : x ≠ i) : localityTensorRowPair mass g U y x i =
      -localityBonds x i * localityTensorPair (torusGibbs L mass g) U (x, y) (i, y) := by
    unfold localityTensorRowPair localityTensorPair
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun φ => by
      change (conj (U φ x y) * (gibbsHessian L mass g φ x i : ℂ) * U φ i y).re = _
      rw [locality_hessian_bonds mass g φ x i h]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
  have hcol (h : y ≠ j) : localityTensorColPair mass g U x y j =
      -localityBonds y j * localityTensorPair (torusGibbs L mass g) U (x, y) (x, j) := by
    unfold localityTensorColPair localityTensorPair
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun φ => by
      change (conj (U φ x y) * (gibbsHessian L mass g φ y j : ℂ) * U φ x j).re = _
      rw [locality_hessian_bonds mass g φ y j h]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
  by_cases h₁ : i = x <;> by_cases h₂ : j = y
  · subst i; subst j; exact (hab rfl).elim
  · subst i
    simp [localityTensorPotential, localityTensorBonds, localityTensorMatrix, h₂, hcol (Ne.symm h₂), neg_mul]
  · subst j
    simp [localityTensorPotential, localityTensorBonds, localityTensorMatrix, h₁, hrow (Ne.symm h₁), neg_mul]
  · simp [localityTensorPotential, localityTensorBonds, localityTensorMatrix, h₁, h₂]

/-- A product of disjoint supports yields a nonnegative tensor form. -/
public theorem locality_tensor_form_nonneg (hOne : OneFormIdentity.Stmt) (mass g : ℝ) (hg : 0 < g)
    (U : TorusField L → TorusSite L → TorusSite L → ℂ)
    (hU : ∀ i j, IsWeakGrad (torusGibbs L mass g) (fun φ => U φ i j)
      (classicalGrad (fun φ => U φ i j)))
    (S T : Finset (TorusSite L)) (hST : Disjoint S T)
    (w : TorusSite L × TorusSite L → ℝ)
    (hS : ∀ i ∉ S, ∀ j, w (i, j) = 0) (hT : ∀ j ∉ T, ∀ i, w (i, j) = 0) :
    0 ≤ (∑ a, w a ^ 2 * localityTensorGradient (torusGibbs L mass g) U a) +
      (∑ a, ∑ b, w a * w b * localityTensorPotential mass g U a b) := by
  let μ := torusGibbs L mass g
  let E x y i := ∫ φ, ‖partialAt (fun ψ => U ψ x y) i φ‖ ^ 2 ∂μ
  let X₁ := ∑ y, ((∑ x, ∑ i ∈ S, w (x, y) ^ 2 * E x y i) +
    ∑ x, ∑ i, w (x, y) * w (i, y) * localityTensorRowPair mass g U y x i)
  let X₂ := ∑ x, ((∑ y, ∑ i ∈ T, w (x, y) ^ 2 * E x y i) +
    ∑ y, ∑ j, w (x, y) * w (x, j) * localityTensorColPair mass g U x y j)
  have h₁ : 0 ≤ X₁ := by
    apply sum_nonneg
    intro y _
    exact locality_oneform_supported hOne mass g hg S (fun x => hU x y) (fun i => w (i, y))
      (fun i hi => hS i hi y)
  have h₂ : 0 ≤ X₂ := by
    apply sum_nonneg
    intro x _
    exact locality_oneform_supported hOne mass g hg T (hU x) (fun j => w (x, j))
      (fun j hj => hT j hj x)
  have hsum (a : TorusSite L × TorusSite L) :
      ∑ b, w a * w b * localityTensorPotential mass g U a b =
        (∑ i, w a * w (i, a.2) * localityTensorRowPair mass g U a.2 a.1 i) +
          ∑ j, w a * w (a.1, j) * localityTensorColPair mass g U a.1 a.2 j := by
    simp only [localityTensorPotential, localityTensorMatrix, Fintype.sum_prod_type, mul_add,
      sum_add_distrib, mul_ite, mul_zero]
    conv_lhs => arg 2; rw [sum_comm]
    simp
  have hle (x y : TorusSite L) :
      (∑ i ∈ S, w (x, y) ^ 2 * E x y i) + (∑ i ∈ T, w (x, y) ^ 2 * E x y i) ≤
        w (x, y) ^ 2 * localityTensorGradient μ U (x, y) := by
    rw [← sum_union hST, localityTensorGradient, mul_sum]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
      mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have he : X₁ + X₂ ≤ (∑ a, w a ^ 2 * localityTensorGradient μ U a) +
      ∑ a, ∑ b, w a * w b * localityTensorPotential mass g U a b := by
    simp only [X₁, X₂, sum_add_distrib, hsum, Fintype.sum_prod_type]
    have hswap (F : TorusSite L → TorusSite L → ℝ) : ∑ y, ∑ x, F x y = ∑ x, ∑ y, F x y := sum_comm
    rw [hswap (fun x y => ∑ i ∈ S, w (x, y) ^ 2 * E x y i),
      hswap (fun x y => ∑ i, w (x, y) * w (i, y) * localityTensorRowPair mass g U y x i)]
    simp_rw [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    simp only [sum_add_distrib]
    linarith only [hle x y]
  exact (add_nonneg h₁ h₂).trans he

/-- Test the off-diagonal differentiated equation against a single component. -/
public theorem locality_tensor_energy_equation (hOne : OneFormIdentity.Stmt)
    (mass g : ℝ) (hg : 0 < g) (hd : HasGibbsDensity (gibbsEnergy L mass g)) (s : ℝ)
    (U : TorusField L → TorusSite L → TorusSite L → ℂ)
    (hU : ∀ i j, IsWeakGrad (torusGibbs L mass g) (fun φ => U φ i j)
      (classicalGrad (fun φ => U φ i j)))
    (hs : ∀ i j, ContDiff ℝ ∞ (fun φ => U φ i j))
    (a : TorusSite L × TorusSite L)
    (heq : ∀ φ, localityGenerator (gibbsEnergy L mass g) (fun ψ => U ψ a.1 a.2) φ =
      (s : ℂ) * U φ a.1 a.2 +
      (∑ i, (gibbsHessian L mass g φ i a.1 : ℂ) * U φ i a.2) +
      (∑ j, (gibbsHessian L mass g φ j a.2 : ℂ) * U φ a.1 j)) :
    localityTensorGradient (torusGibbs L mass g) U a +
      ∑ b, localityTensorPotential mass g U a b =
      -s * localityTensorMass (torusGibbs L mass g) U a := by
  let μ := torusGibbs L mass g
  let H := gibbsEnergy L mass g
  let f φ := U φ a.1 a.2
  let P φ := conj (f φ) * localityGenerator H f φ
  let B i φ := conj (f φ) * (gibbsHessian L mass g φ a.1 i : ℂ) * U φ i a.2
  let C j φ := conj (f φ) * (gibbsHessian L mass g φ a.2 j : ℂ) * U φ a.1 j
  have hB (i : TorusSite L) : Integrable (B i) μ :=
    locality_hessian_integrable hOne mass g hg (fun i => hU i a.2) a.1 i
  have hC (j : TorusSite L) : Integrable (C j) μ :=
    locality_hessian_integrable hOne mass g hg (hU a.1) a.2 j
  have hfL : MemLp f 2 μ := (hU a.1 a.2).1
  have hp (φ : TorusField L) :
      P φ = (s : ℂ) * (conj (f φ) * f φ) + (∑ i, B i φ) + ∑ j, C j φ := by
    unfold P
    rw [heq]
    simp_rw [mul_add, Finset.mul_sum, ← mul_assoc]
    have h₁ : (∑ i, conj (f φ) * (gibbsHessian L mass g φ i a.1 : ℂ) * U φ i a.2) = ∑ i, B i φ :=
      sum_congr rfl fun i _ => by rw [locality_hessian_symm mass g φ i a.1]
    have h₂ : (∑ j, conj (f φ) * (gibbsHessian L mass g φ j a.2 : ℂ) * U φ a.1 j) = ∑ j, C j φ :=
      sum_congr rfl fun j _ => by rw [locality_hessian_symm mass g φ j a.2]
    rw [h₁, h₂, mul_comm (conj (f φ)) (s : ℂ), mul_assoc]
  have hP : Integrable P μ := (((OneForm.integrableInner hfL hfL).const_mul (s : ℂ)).add
    (integrable_finsetSum _ fun i _ => hB i) |>.add (integrable_finsetSum _ fun j _ => hC j)).congr
      (ae_of_all _ fun φ => (hp φ).symm)
  have hpR (φ : TorusField L) :
      (P φ).re = s * ‖f φ‖ ^ 2 + (∑ i, (B i φ).re) + ∑ j, (C j φ).re := by
    rw [hp, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, ← Complex.ofReal_mul]
    simp only [Complex.add_re, Complex.ofReal_re]
    change s * ‖f φ‖ ^ 2 + Complex.reCLM (∑ i, B i φ) + Complex.reCLM (∑ j, C j φ) = _
    simp only [map_sum]
    rfl
  have hGreen := locality_green_self hd (OneForm.smoothGibbsEnergy mass g) (hs a.1 a.2)
    hfL (hU a.1 a.2).2.1 hP
  change localityTensorGradient μ U a = -(∫ φ, (P φ).re ∂μ) at hGreen
  simp_rw [hpR] at hGreen
  have hI : Integrable (fun φ => s * ‖f φ‖ ^ 2) μ := (OneForm.integrableNormSq hfL).const_mul _
  have hBi : Integrable (fun φ => ∑ i, (B i φ).re) μ :=
    integrable_finsetSum _ fun i _ => (hB i).re
  have hCi : Integrable (fun φ => ∑ j, (C j φ).re) μ :=
    integrable_finsetSum _ fun i _ => (hC i).re
  have hIB : Integrable (fun φ => s * ‖f φ‖ ^ 2 + ∑ i, (B i φ).re) μ := hI.add hBi
  rw [integral_add hIB hCi, integral_add hI hBi, integral_const_mul] at hGreen
  have hBsum : (∫ φ, ∑ i, (B i φ).re ∂μ) = ∑ i, localityTensorRowPair mass g U a.2 a.1 i :=
    integral_finsetSum _ fun i _ => (hB i).re
  have hCsum : (∫ φ, ∑ j, (C j φ).re ∂μ) = ∑ j, localityTensorColPair mass g U a.1 a.2 j :=
    integral_finsetSum _ fun j _ => (hC j).re
  rw [hBsum, hCsum] at hGreen
  simp only [localityTensorPotential, locality_tensor_sum, localityTensorMass]
  change localityTensorGradient μ U a + ((∑ i, localityTensorRowPair mass g U a.2 a.1 i) +
    ∑ j, localityTensorColPair mass g U a.1 a.2 j) = -s * ∫ φ, ‖f φ‖ ^ 2 ∂μ
  linarith only [hGreen]

end Phi44.Proofs
