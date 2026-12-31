module

public import Phi44.Defs.S1314.Corrector
import Phi44.Defs.S7b.HelfferSjostrand
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Derivatives of the torus energy

The Hessian has the directed bond multiplicities of the torus Laplacian.
Its field derivative is diagonal, as used in Lemma 12.5 at paper line 4191.
The computation of the Hessian is adapted from the corrector energy proof
in `Phi44/Proofs/S1314/TwoGrad/OneFormEnergy.lean`.
-/

open Matrix
open scoped Matrix ContDiff

namespace Phi44.Proofs.Locality

variable {L : ℕ} [NeZero L]

private abbrev evalSite (i : TorusSite L) : TorusField L →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private abbrev bond (i : TorusSite L) (k : Fin 4) : TorusField L →L[ℝ] ℝ :=
  evalSite (i + unitSite k) - evalSite i

private noncomputable def linearDrift (mass : ℝ) (i : TorusSite L) :
    TorusField L →L[ℝ] ℝ :=
  (∑ x, ∑ k, bond x k (Pi.single i 1) • bond x k) + mass • evalSite i

private theorem smoothGibbsEnergy (mass g : ℝ) : ContDiff ℝ ∞ (gibbsEnergy L mass g) := by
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

/-- The Hessian used in the corrector form equals the Hessian
differentiated from the finite-volume Gibbs energy. -/
public theorem locality_gibbsHessian_eq (mass g : ℝ) (φ : TorusField L) :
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

/-- The Hessian as the two successive site partial derivatives. -/
public theorem locality_hessian_partial (mass g : ℝ) (φ : TorusField L) (i j : TorusSite L) :
    partialAt (partialAt (gibbsEnergy L mass g) i) j φ = gibbsHessian L mass g φ i j := by
  rw [locality_gibbsHessian_eq]
  have hH := smoothGibbsEnergy (L := L) mass g
  simp only [hessian, Matrix.of_apply, derivEntry, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hdf := (hH.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero φ
  change fderiv ℝ (fun y => fderiv ℝ (gibbsEnergy L mass g) y (Pi.single i 1)) φ
    (Pi.single j 1) = _
  rw [fderiv_clm_apply hdf (differentiableAt_const _)]
  simpa using hH.contDiffAt.isSymmSndFDerivAt (by simp) (Pi.single j 1) (Pi.single i 1)

omit [NeZero L] in
/-- The off-diagonal entries of the Hessian are the constant bond coefficients. -/
public theorem locality_hessian_offDiag (mass g : ℝ) (φ : TorusField L)
    {i j : TorusSite L} (h : i ≠ j) :
    gibbsHessian L mass g φ i j = -laplacian L i j := by
  simp [gibbsHessian, h]

omit [NeZero L] in
/-- The diagonal entries contain all field dependence of the Hessian. -/
public theorem locality_hessian_diag (mass g : ℝ) (φ : TorusField L) (i : TorusSite L) :
    gibbsHessian L mass g φ i i = -laplacian L i i + mass + 3 * g * φ i ^ 2 := by
  simp [gibbsHessian]
  ring

/-- Only three equal indices contribute to the third derivative of the energy. -/
public theorem locality_hessian_derivative (mass g : ℝ) (φ : TorusField L) (i j k : TorusSite L) :
    partialAt (fun ψ => gibbsHessian L mass g ψ i j) k φ =
      if i = j ∧ j = k then 6 * g * φ i else 0 := by
  by_cases hij : i = j
  · subst j
    simp_rw [locality_hessian_diag]
    have h := (hasFDerivAt_const (x := φ) (-laplacian L i i + mass)).add
      (((evalSite i).hasFDerivAt (x := φ)).pow 2 |>.const_mul (3 * g))
    change fderiv ℝ ((fun _ : TorusField L => -laplacian L i i + mass) +
      fun ψ => 3 * g * evalSite i ψ ^ 2) φ (Pi.single k 1) = _
    rw [h.fderiv]
    simp only [zero_add,
      _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply, Pi.single_apply,
      true_and, Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat]
    by_cases hk : i = k
    · simp [hk]
      ring
    · simp [hk]
  · simp [locality_hessian_offDiag mass g _ hij, hij, partialAt]

end Phi44.Proofs.Locality
