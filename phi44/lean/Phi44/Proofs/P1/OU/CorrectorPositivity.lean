module

public import Phi44.Defs.S1314.Corrector
import Phi44.Proofs.S12.OneForm.Assembly
import Phi44.Proofs.S12.OneForm.Pair
import Phi44.Proofs.S12.OneForm.Quartic
import Phi44.Proofs.S1314.TorusRev.Potential
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Nonnegativity of the corrector form

The nonnegative form in the resolvent estimate at paper line 4971 is the
one-form energy of (e.oneform), paper lines 4151–4155.
-/

open Matrix MeasureTheory
open scoped Matrix ENNReal ContDiff ComplexConjugate

namespace Phi44.Proofs

open OneForm

variable {L : ℕ} [NeZero L]

private abbrev evalSite (i : TorusSite L) : TorusField L →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private abbrev bond (i : TorusSite L) (k : Fin 4) : TorusField L →L[ℝ] ℝ :=
  evalSite (i + unitSite k) - evalSite i

private noncomputable def linearDrift (mass : ℝ) (i : TorusSite L) :
    TorusField L →L[ℝ] ℝ :=
  (∑ x, ∑ k, bond x k (Pi.single i 1) • bond x k) + mass • evalSite i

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

/-- The Hessian used in the corrector form equals the Hessian
differentiated from the finite-volume Gibbs energy. -/
private theorem ou_gibbsHessian_eq (mass g : ℝ) (φ : TorusField L) :
    gibbsHessian L mass g φ = hessian (gibbsEnergy L mass g) φ := by
  classical
  ext i j
  have hd := (OneForm.smoothGibbsEnergy (L := L) mass g).differentiable_iteratedFDeriv (m := 1) (by simp) φ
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

private theorem ou_l2InnerField_self_re (μ : Measure (TorusField L))
    (v : TorusField L → TorusSite L → ℂ) (hv : ∀ i, MemLp (fun φ => v φ i) 2 μ) :
    (l2InnerField μ v v).re =
      ∑ i, (∫⁻ φ, ‖v φ i‖ₑ ^ 2 ∂μ).toReal := by
  have he (φ : TorusField L) (i : TorusSite L) : conj (v φ i) * v φ i = (‖v φ i‖ ^ 2 : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  unfold l2InnerField
  simp_rw [he, ← Complex.ofReal_sum, integral_complex_ofReal, Complex.ofReal_re]
  rw [integral_finsetSum _ (fun i _ => OneForm.integrableNormSq (hv i))]
  exact Finset.sum_congr rfl fun i _ => (OneForm.sqNormReal (hv i)).symm

private theorem hessian_partial {L : ℕ} [NeZero L] {H : TorusField L → ℝ}
    (hH : ContDiff ℝ ∞ H) (z : TorusField L) (i j : TorusSite L) :
    hessian H z i j = sitePartial j (sitePartial i H) z := by
  simp only [hessian, Matrix.of_apply, derivEntry, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hdf := (hH.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z
  change _ = fderiv ℝ (fun y => fderiv ℝ H y (Pi.single i 1)) z (Pi.single j 1)
  rw [fderiv_clm_apply hdf (differentiableAt_const _)]
  simpa using hH.contDiffAt.isSymmSndFDerivAt (by simp) (Pi.single i 1) (Pi.single j 1)

/-- The corrector form is nonnegative on its full domain at any bare mass. -/
public theorem ou_corrector_form_nonneg (mass g : ℝ) (hg : 0 < g)
    (v : TorusField L → TorusSite L → ℂ)
    (G : TorusSite L → TorusField L → TorusSite L → ℂ)
    (hv : HVecDomain (torusGibbs L mass g) v G) :
    0 ≤ (hForm (torusGibbs L mass g) mass g v G v G).re := by
  classical
  let H := gibbsEnergy L mass g
  let μ := torusGibbs L mass g
  let U := fun φ x y => G x φ y
  let S : Finset (TorusSite L) := Finset.univ
  have hvS : ∀ φ x, x ∉ S → v φ x = 0 := fun _ _ h => (h (Finset.mem_univ _)).elim
  have hU (x : TorusSite L) : IsWeakGrad μ (fun φ => v φ x) (fun φ y => U φ x y) :=
    (hv x).1
  have hd : HasGibbsDensity H := (hasGibbsDensity_iff_integrable H).mpr
    (TorusRev.integrable_exp_neg_gibbsEnergy (L := L) mass g hg)
  have hH : ContDiff ℝ ∞ H := smoothGibbsEnergy mass g
  have hμ : μ = gibbsLaw H := rfl
  simp only [hμ] at hU ⊢
  obtain ⟨C, hC, hCbound⟩ := quarticSecondPartials (L := L) mass g (1 / 4) hg (by norm_num)
  let q := fun z => ∑ j, (sitePartial j H z)^2
  let P := fun z (i j : TorusSite L) => sitePartial j (sitePartial i H) z
  have hP₀ (z : TorusField L) : (∑ i, ∑ j, |P z i j|) ≤ C + (1 / 4) * q z := hCbound z
  have hsub (z : TorusField L) (i j : TorusSite L) : |P z i j| ≤ ∑ u, |P z i u| :=
    Finset.single_le_sum (fun u _ => abs_nonneg (P z i u)) (Finset.mem_univ j)
  have hTrace (z : TorusField L) : (∑ i, P z i i) ≤ C + (1 / 4) * q z :=
    (Finset.sum_le_sum (fun i _ => (le_abs_self _).trans (hsub z i i))).trans (hP₀ z)
  have hP (i j : TorusSite L) (z : TorusField L) : |P z i j| ≤ (C + 1) * driftWeight H z ^ 2 := by
    have h₁ := (hsub z i j).trans ((Finset.single_le_sum
      (fun u _ => Finset.sum_nonneg fun w _ => abs_nonneg (P z u w))
      (Finset.mem_univ i)).trans (hP₀ z))
    have hq : 0 ≤ q z := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [driftWeightSq]
    change _ ≤ (C + 1) * (1 + q z)
    nlinarith only [h₁, hq, mul_nonneg hC hq]
  have hw (i : TorusSite L) :
      MemLp (fun z => driftWeight H z • v z i) 2 (gibbsLaw H) :=
    (weakWeightEstimate hH hd hTrace (hU i)).1
  have hDrift (i : TorusSite L) :
      MemLp (fun z => sitePartial i H z • v z i) 2 (gibbsLaw H) :=
    driftMemLp hH (hU i).1 (hw i) i
  have hCurvature (i j : TorusSite L) :
      Integrable (fun z => conj (v z i) * (P z i j : ℂ) * v z j) (gibbsLaw H) := by
    simpa only [P, curvatureProduct] using integrableInner (hw i)
      (curvatureMemLp hH (hU j).1 (hw j) i j (hP i j))
  let D := fun z (i : TorusSite L) => -U z i i + sitePartial i H z • v z i
  have hD (i : TorusSite L) : MemLp (fun z => D z i) 2 (gibbsLaw H) :=
    ((hU i).2.1 i).neg.add (hDrift i)
  have hp (i j : TorusSite L) := weakAdjointPair hH hd (hU i) (hU j) (hw i) (hw j) i j (hP i j)
  have hId := assemble S v D U P hvS hD (fun i j => (hU i).2.1 j) hCurvature hp
  have hpos : 0 ≤ (sqNorm (gibbsLaw H) fun z => ∑ i ∈ S, D z i).toReal +
      (1 / 2) * ∑ i ∈ S, ∑ j ∈ S, (∫⁻ z, ‖U z i j - U z j i‖ₑ ^ 2 ∂gibbsLaw H).toReal := by
    positivity
  change 0 ≤ (hForm μ mass g v G v G).re
  unfold hForm
  rw [Complex.add_re, Complex.re_sum]
  have hGrad (x : TorusSite L) : (l2InnerField μ (G x) (G x)).re =
      ∑ y, (∫⁻ φ, ‖U φ x y‖ₑ ^ 2 ∂gibbsLaw H).toReal :=
    ou_l2InnerField_self_re μ (G x) (hv x).1.2.1
  have hHess (φ : TorusField L) (x y : TorusSite L) : gibbsHessian L mass g φ x y = P φ x y := by
    rw [ou_gibbsHessian_eq, hessian_partial hH]
  simp_rw [hGrad, hHess, hμ]
  have hInt : Integrable (fun φ => ∑ x, ∑ y, conj (v φ x) * (P φ x y : ℂ) * v φ y)
      (gibbsLaw H) := integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hCurvature i j
  have hRe : (∫ φ, ∑ x, ∑ y, conj (v φ x) * (P φ x y : ℂ) * v φ y ∂gibbsLaw H).re =
      ∫ φ, (∑ x, ∑ y, conj (v φ x) * (P φ x y : ℂ) * v φ y).re ∂gibbsLaw H :=
    (integral_re hInt).symm
  rw [hRe]
  simp only [S] at hId
  simp only [S, sqNorm] at hpos
  rw [← hId] at hpos
  exact hpos

end Phi44.Proofs
