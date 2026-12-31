module

public import Phi44.Statements.S12.Integration
public import Phi44.Defs.S1314.Corrector
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# Nonnegativity of the corrector energy

The explicit Hessian used in the one-form resolvent is the Hessian
of the Gibbs energy. Thus (e.oneform) gives nonnegativity on the
form domain, which is used in Steps 4 and 5.
-/

open Matrix MeasureTheory Finset
open scoped Matrix ENNReal ContDiff ComplexConjugate

namespace Phi44.Proofs.TwoGrad

variable {L : ℕ} [NeZero L]

private abbrev evalSite (i : TorusSite L) : TorusField L →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private abbrev bond (i : TorusSite L) (k : Fin 4) : TorusField L →L[ℝ] ℝ :=
  evalSite (i + unitSite k) - evalSite i

private noncomputable def linearDrift (mass : ℝ) (i : TorusSite L) :
    TorusField L →L[ℝ] ℝ :=
  (∑ x, ∑ k, bond x k (Pi.single i 1) • bond x k) + mass • evalSite i

public theorem smoothGibbsEnergy (mass g : ℝ) : ContDiff ℝ ∞ (gibbsEnergy L mass g) := by
  unfold gibbsEnergy
  refine ContDiff.sum fun x _ => ?_
  have h₁ : ContDiff ℝ ∞ (fun z : TorusField L => ∑ k, torusGrad L z x k ^ 2) :=
    ContDiff.sum fun k _ => (bond x k).contDiff.pow 2
  exact ((contDiff_const.mul h₁).add (contDiff_const.mul ((evalSite x).contDiff.pow 2))).add
    (contDiff_const.mul ((evalSite x).contDiff.pow 4))

private theorem partialEnergy (mass g : ℝ) (i : TorusSite L) (z : TorusField L) :
    sitePartial i (gibbsEnergy L mass g) z = linearDrift mass i z + g * z i ^ 3 := by
  classical
  have hb (x : TorusSite L) (k : Fin 4) :=
    ((bond x k).hasFDerivAt (x := z)).pow 2
  have hd (x : TorusSite L) :=
    (((HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => hb x k).const_mul (1 / 2 : ℝ)).add
      (((evalSite x).hasFDerivAt (x := z)).pow 2 |>.const_mul (mass / 2))).add
      (((evalSite x).hasFDerivAt (x := z)).pow 4 |>.const_mul (g / 4))
  have hf := (HasFDerivAt.fun_sum (u := Finset.univ) fun x _ => hd x).fderiv
  unfold sitePartial
  rw [show fderiv ℝ (gibbsEnergy L mass g) z = _ from hf]
  simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, linearDrift,
    show ∀ (x : TorusSite L) (z : TorusField L), evalSite x z = z x from fun _ _ => rfl,
    Pi.single_apply, Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat]
  have hquad (x : TorusSite L) :
      1 / 2 * ∑ k : Fin 4, (2 * bond x k z) * bond x k (Pi.single i 1) =
        ∑ k : Fin 4, bond x k (Pi.single i 1) * bond x k z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hquad, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  ring

private theorem secondPartialEnergy (mass g : ℝ) (i j : TorusSite L) (z : TorusField L) :
    sitePartial j (sitePartial i (gibbsEnergy L mass g)) z =
      linearDrift mass i (Pi.single j 1) + if i = j then 3 * g * z i ^ 2 else 0 := by
  simp_rw [funext (partialEnergy mass g i)]
  have hd := ((linearDrift mass i).hasFDerivAt (x := z)).add
    (((evalSite i).hasFDerivAt (x := z)).pow 3 |>.const_mul g)
  unfold sitePartial
  rw [show fderiv ℝ (fun z => linearDrift mass i z + g * z i ^ 3) z = _ from hd.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
    Pi.single_apply, Nat.reduceSub, Nat.cast_ofNat, nsmul_eq_mul]
  split <;> ring


private theorem linearDrift_eq (mass : ℝ) (i : TorusSite L) (z : TorusField L) :
    linearDrift mass i z = -(laplacian L *ᵥ z) i + mass * z i := by
  classical
  rw [laplacian_mulVec_apply, linearDrift]
  simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [bond, _root_.sub_apply, ContinuousLinearMap.proj_apply,
    Pi.single_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  have he (x : TorusSite L) : x + unitSite k = i ↔ x = i - unitSite k :=
    eq_sub_iff_add_eq.symm
  simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sub_add_cancel]
  ring

omit [NeZero L] in
private theorem laplacian_transpose (i j : TorusSite L) :
    laplacian L i j = laplacian L j i := by
  simp only [laplacian, Matrix.of_apply]
  have hplus (k : Fin 4) : (j = i + unitSite k) ↔ (i = j - unitSite k) :=
    ⟨fun h => by rw [h, add_sub_cancel_right], fun h => by rw [h, sub_add_cancel]⟩
  have hminus (k : Fin 4) : (j = i - unitSite k) ↔ (i = j + unitSite k) :=
    ⟨fun h => by rw [h, sub_add_cancel], fun h => by rw [h, add_sub_cancel_right]⟩
  simp_rw [hplus, hminus, add_comm, eq_comm (a := j)]

omit [NeZero L] in
/-- The matrix in the Gibbs Hessian term is symmetric at each field. -/
public theorem gibbsHessian_symm (mass g : ℝ) (φ : TorusField L) (i j : TorusSite L) :
    gibbsHessian L mass g φ i j = gibbsHessian L mass g φ j i := by
  by_cases h : i = j
  · subst j
    rfl
  · simp [gibbsHessian, h, Ne.symm h, laplacian_transpose i j]

/-- The Hessian used in the corrector form equals the Hessian
differentiated from the finite-volume Gibbs energy. -/
public theorem gibbsHessian_eq (mass g : ℝ) (φ : TorusField L) :
    gibbsHessian L mass g φ = hessian (gibbsEnergy L mass g) φ := by
  classical
  ext i j
  have hd := (smoothGibbsEnergy (L := L) mass g).differentiable_iteratedFDeriv (m := 1) (by simp) φ
  have hh : hessian (gibbsEnergy L mass g) φ i j =
      sitePartial i (sitePartial j (gibbsEnergy L mass g)) φ := by
    simp only [hessian, Matrix.of_apply, derivEntry, sitePartial]
    rw [hd.iteratedFDeriv_succ_apply_left']
    simp only [Matrix.cons_val_zero, Fin.tail_def, Matrix.cons_val_succ, iteratedFDeriv_one_apply]
    rfl
  rw [hh, secondPartialEnergy, linearDrift_eq, Matrix.mulVec_single_one, col_apply,
    laplacian_transpose]
  by_cases h : i = j
  · subst j
    simp [gibbsHessian]
    ring
  · simp [gibbsHessian, h, Ne.symm h]

public theorem l2InnerField_self_re (μ : Measure (TorusField L))
    (v : TorusField L → TorusSite L → ℂ) (hv : ∀ i, MemLp (fun φ => v φ i) 2 μ) :
    (l2InnerField μ v v).re =
      ∑ i, (∫⁻ φ, ‖v φ i‖ₑ ^ 2 ∂μ).toReal := by
  have he (φ : TorusField L) (i : TorusSite L) : conj (v φ i) * v φ i = (‖v φ i‖ ^ 2 : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  unfold l2InnerField
  simp_rw [he, ← Complex.ofReal_sum, integral_complex_ofReal, Complex.ofReal_re]
  rw [integral_finsetSum _ (fun i _ => OneForm.integrableNormSq (hv i))]
  exact Finset.sum_congr rfl fun i _ => (OneForm.sqNormReal (hv i)).symm

/-- Nonnegativity of the one-form energy on its form domain,
using the paper's integration-by-parts identity. -/
public theorem corrector_form_nonneg (hOne : OneFormIdentity.Stmt)
    (mass g : ℝ) (hg : 0 < g) (u : TorusField L → TorusSite L → ℂ)
    (Gu : TorusSite L → TorusField L → TorusSite L → ℂ)
    (hdom : HVecDomain (torusGibbs L mass g) u Gu) :
    0 ≤ (hForm (torusGibbs L mass g) mass g u Gu u Gu).re := by
  let μ := torusGibbs L mass g
  obtain ⟨_, hInt, hId⟩ := hOne L mass g hg Finset.univ u (fun φ x y => Gu x φ y)
    (fun _ _ h => (h (Finset.mem_univ _)).elim) (fun i => (hdom i).1)
  have hG (i : TorusSite L) : (l2InnerField μ (Gu i) (Gu i)).re =
      ∑ j, (∫⁻ φ, ‖Gu i φ j‖ₑ ^ 2 ∂μ).toReal :=
    l2InnerField_self_re μ (Gu i) (hdom i).1.2.1
  change 0 ≤ (hForm μ mass g u Gu u Gu).re
  unfold hForm
  rw [Complex.add_re, Complex.re_sum]
  simp_rw [hG, gibbsHessian_eq]
  let v (φ : TorusField L) :=
    ∑ x, ∑ y, conj (u φ x) * (hessian (gibbsEnergy L mass g) φ x y : ℂ) * u φ y
  have he : (∫ φ, v φ ∂μ).re = ∫ φ, (v φ).re ∂μ := (integral_re hInt).symm
  change 0 ≤ (∑ x, ∑ j, (∫⁻ φ, ‖Gu x φ j‖ₑ ^ 2 ∂μ).toReal) + (∫ φ, v φ ∂μ).re
  rw [he]
  have hpos : 0 ≤ (sqNorm μ (fun φ => ∑ x,
      (-Gu x φ x + (sitePartial x (gibbsEnergy L mass g) φ : ℂ) * u φ x))).toReal +
      (1 / 2) * ∑ x, ∑ y, (∫⁻ φ, ‖Gu x φ y - Gu y φ x‖ₑ ^ 2 ∂μ).toReal := by positivity
  exact hId.symm ▸ hpos

end Phi44.Proofs.TwoGrad
