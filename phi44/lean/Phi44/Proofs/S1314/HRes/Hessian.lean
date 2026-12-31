module

public import Phi44.Defs.S1314.Corrector
import Phi44.Defs.S7b.HelfferSjostrand
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith

/-!
# The torus Hessian in the one-form identity

The explicit Hessian in the form at paper line 5082 equals the twice
differentiated energy used in the one-form identity at lines 5087–5091.
The derivative computation is adapted from `Phi44.Proofs.S12.Locality.Hessian`.
-/

open Matrix MeasureTheory
open scoped Matrix ContDiff

namespace Phi44.Proofs.HRes

variable {L : ℕ} [NeZero L]

private abbrev evalSite (i : TorusSite L) : TorusField L →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private abbrev bond (i : TorusSite L) (k : Fin 4) : TorusField L →L[ℝ] ℝ :=
  evalSite (i + unitSite k) - evalSite i

private noncomputable def linearDrift (mass : ℝ) (i : TorusSite L) :
    TorusField L →L[ℝ] ℝ :=
  (∑ x, ∑ k, bond x k (Pi.single i 1) • bond x k) + mass • evalSite i

public theorem hres_smoothGibbsEnergy (mass g : ℝ) : ContDiff ℝ ∞ (gibbsEnergy L mass g) := by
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
public theorem hres_laplacian_transpose (i j : TorusSite L) :
    laplacian L i j = laplacian L j i := by
  simp only [laplacian, Matrix.of_apply]
  have hplus (k : Fin 4) : (j = i + unitSite k) ↔ (i = j - unitSite k) :=
    ⟨fun h => by rw [h, add_sub_cancel_right], fun h => by rw [h, sub_add_cancel]⟩
  have hminus (k : Fin 4) : (j = i - unitSite k) ↔ (i = j + unitSite k) :=
    ⟨fun h => by rw [h, sub_add_cancel], fun h => by rw [h, add_sub_cancel_right]⟩
  simp_rw [hplus, hminus, add_comm, eq_comm (a := j)]

/-- The Hessian used in the corrector form equals the Hessian
differentiated from the finite-volume Gibbs energy. -/
public theorem hres_gibbsHessian_eq (mass g : ℝ) (φ : TorusField L) :
    gibbsHessian L mass g φ = hessian (gibbsEnergy L mass g) φ := by
  classical
  ext i j
  have hd := (hres_smoothGibbsEnergy (L := L) mass g).differentiable_iteratedFDeriv (m := 1) (by simp) φ
  have hh : hessian (gibbsEnergy L mass g) φ i j =
      sitePartial i (sitePartial j (gibbsEnergy L mass g)) φ := by
    simp only [hessian, Matrix.of_apply, derivEntry, sitePartial]
    rw [hd.iteratedFDeriv_succ_apply_left']
    simp only [Matrix.cons_val_zero, Fin.tail_def, Matrix.cons_val_succ, iteratedFDeriv_one_apply]
    rfl
  rw [hh, secondPartialEnergy, linearDrift_eq, Matrix.mulVec_single_one, col_apply,
    hres_laplacian_transpose]
  by_cases h : i = j
  · subst j
    simp [gibbsHessian]
    ring
  · simp [gibbsHessian, h, Ne.symm h]

/-- `e^{-H}` is integrable on the field space for `g > 0`. -/
public theorem hres_integrable_exp (m g : ℝ) (hg : 0 < g) :
    Integrable (fun s : TorusField L => Real.exp (-gibbsEnergy L m g s)) := by
  let c := (1 - m / 2) ^ 2 / g
  let f (z : ℝ) := Real.exp (c - z ^ 2)
  have hf : Integrable f := by
    simpa only [f, sub_eq_add_neg, Real.exp_add, neg_mul, one_mul] using
      (integrable_exp_neg_mul_sq (b := 1) zero_lt_one).const_mul (Real.exp c)
  have hprod : Integrable (fun s : TorusField L => ∏ i, f (s i)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ => f) (fun _ => hf)
  apply hprod.mono'
  · unfold gibbsEnergy torusGrad
    fun_prop
  · filter_upwards [] with s
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), ← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    rw [gibbsEnergy, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hq : 0 ≤ g / 4 * (s i ^ 2 - 2 * (1 - m / 2) / g) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hgrad : 0 ≤ ∑ j, torusGrad L s i j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : g / 4 * (s i ^ 2 - 2 * (1 - m / 2) / g) ^ 2 =
        g / 4 * s i ^ 4 - (1 - m / 2) * s i ^ 2 + (1 - m / 2) ^ 2 / g := by
      field_simp
      ring
    simp only [c]
    nlinarith

end Phi44.Proofs.HRes
