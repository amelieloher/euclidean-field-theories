module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Defs.S7b.HelfferSjostrand
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Function.L2Space

/-! Polynomial moments and square-integrable scores for the finite torus Gibbs law. -/

public section

open MeasureTheory
open scoped ENNReal ContDiff

namespace Phi44.Proofs.S12Exist

variable {L : ℕ} [NeZero L]

theorem torusDensity (h : FlowDomain.Stmt) (mass g : ℝ) (hg : 0 < g) :
    HasGibbsDensity (gibbsEnergy L mass g) := by
  have hside : levelSide L 1 0 0 = L := by simp [levelSide]
  have hd : ∀ i : NeZero (levelSide L 1 0 0),
      HasGibbsDensity (@gibbsEnergy (levelSide L 1 0 0) i mass g) := fun _ => (h 1 L 0 mass g hg).1
  have he : ∀ i : NeZero L, HasGibbsDensity (@gibbsEnergy L i mass g) := hside ▸ hd
  exact he inferInstance

private theorem density_upper (mass g : ℝ) (hg : 0 < g) (φ : TorusField L) :
    Real.exp (-gibbsEnergy L mass g φ) ≤
      ∏ i, Real.exp ((1 - mass / 2) ^ 2 / g - φ i ^ 2) := by
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  rw [gibbsEnergy, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hq : 0 ≤ g / 4 * (φ i ^ 2 - 2 * (1 - mass / 2) / g) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have hgrad : 0 ≤ ∑ j, torusGrad L φ i j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hquart : -mass / 2 * φ i ^ 2 - g / 4 * φ i ^ 4 ≤ (1 - mass / 2) ^ 2 / g - φ i ^ 2 := by
    field_simp [hg.ne'] at hq ⊢
    nlinarith only [hq]
  nlinarith only [hquart, hgrad]

theorem torusPower_memLp (mass g : ℝ) (hg : 0 < g)
    (hd : HasGibbsDensity (gibbsEnergy L mass g)) (i : TorusSite L) (n : ℕ) :
    MemLp (fun φ : TorusField L => φ i ^ n) 2 (torusGibbs L mass g) := by
  let c := (1 - mass / 2) ^ 2 / g
  let f (z : ℝ) := Real.exp (c - z ^ 2)
  have hf : Integrable f := by
    simpa only [f, sub_eq_add_neg, Real.exp_add, neg_mul, one_mul] using
      (integrable_exp_neg_mul_sq (b := 1) zero_lt_one).const_mul (Real.exp c)
  have hi : Integrable (fun z : ℝ => f z * (z ^ n) ^ 2) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1) zero_lt_one
      (s := ((n * 2 : ℕ) : ℝ)) (by exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
    convert h.const_mul (Real.exp c) using 1
    funext z
    simp only [Real.rpow_natCast, ← pow_mul, mul_comm, f, sub_eq_add_neg, Real.exp_add]
    rw [show z ^ 2 * (-1 : ℝ) = -(z ^ 2) by ring]
    ring
  let F (j : TorusSite L) (z : ℝ) := f z * if j = i then (z ^ n) ^ 2 else 1
  have hprod : Integrable (fun φ : TorusField L => ∏ j, F j (φ j)) := by
    rw [volume_pi]
    apply Integrable.fintype_prod
    intro j
    by_cases hj : j = i
    · simpa only [F, hj, ite_true] using hi
    · simpa only [F, hj, ite_false, mul_one] using hf
  have hmeas : AEStronglyMeasurable (fun φ : TorusField L => φ i ^ n) (torusGibbs L mass g) :=
    ((continuous_apply i).pow n).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hmeas).mpr
  change Integrable _ (gibbsLaw (gibbsEnergy L mass g))
  apply (integrable_tilted_iff hd.1 _).mpr
  refine hprod.mono' ?_ (ae_of_all _ fun φ => ?_)
  · unfold gibbsEnergy torusGrad
    fun_prop
  · rw [Real.norm_of_nonneg (by positivity)]
    simp only [F, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true,
      Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (density_upper mass g hg φ) (sq_nonneg _)

private abbrev evalSite (i : TorusSite L) : TorusField L →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private abbrev bond (i : TorusSite L) (k : Fin 4) : TorusField L →L[ℝ] ℝ :=
  evalSite (i + unitSite k) - evalSite i

private noncomputable def linearDrift (mass : ℝ) (i : TorusSite L) :
    TorusField L →L[ℝ] ℝ :=
  (∑ x, ∑ k, bond x k (Pi.single i 1) • bond x k) + mass • evalSite i

theorem smoothEnergy (mass g : ℝ) : ContDiff ℝ ∞ (gibbsEnergy L mass g) := by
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

theorem score_memLp (mass g : ℝ) (hg : 0 < g)
    (hd : HasGibbsDensity (gibbsEnergy L mass g)) (i : TorusSite L) :
    MemLp (sitePartial i (gibbsEnergy L mass g)) 2 (torusGibbs L mass g) := by
  rw [funext (partialEnergy mass g i)]
  have hid : MemLp (id : TorusField L → TorusField L) 2 (torusGibbs L mass g) := by
    apply memLp_pi_iff.mpr
    intro j
    simpa only [id_eq, pow_one] using torusPower_memLp mass g hg hd j 1
  exact ((linearDrift mass i).comp_memLp' hid).add ((torusPower_memLp mass g hg hd i 3).const_mul g)

end Phi44.Proofs.S12Exist
