module

public import SigmaModel.Proofs.Compact.Minimum.Array
public import SigmaModel.Proofs.Compact.Minimum.Reference
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Extension of a fixed tangent energy (P2:L1049–1051)

The normal directions are given a quadratic cost. Their Hessian is exactly
the normal part of the reference matrix.
-/

public section

open scoped ENat Topology

namespace SigmaModel.CompactMinimumTools

open Compact

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

@[expose] def normalMap (T : Config X n) (x : X) : (X × Fin n → ℝ) →L[ℝ] ℝ :=
  (innerSL ℝ (T x : Amb n)).comp ((ContinuousLinearMap.proj x).comp ambientArray)

@[expose] def fixedEnergy (T : Config X n) (W : TangentCoords T → ℝ)
    (z : X × Fin n → ℝ) : ℝ :=
  W (tangentArray T z) + ∑ x, (normalMap T x z) ^ 2 / 2

omit [DecidableEq X] in
theorem normalMap_apply (T : Config X n) (x : X) (z : X × Fin n → ℝ) :
    normalMap T x z = inner ℝ (T x : Amb n) (ambientArray z x) := rfl

theorem normalMap_single (T : Config X n) (x y : X) (i : Fin n) :
    normalMap T x (Pi.single (y, i) 1) = if x = y then normalBasis T y i else 0 := by
  rw [normalMap_apply, ambientArray_single]
  by_cases h : x = y
  · subst x
    simp [normalBasis]
  · simp [h]

omit [DecidableEq X] in
theorem hasFDerivAt_fixedEnergy (T : Config X n) (W : TangentCoords T → ℝ)
    (z : X × Fin n → ℝ) (hW : DifferentiableAt ℝ W (tangentArray T z)) :
    HasFDerivAt (fixedEnergy T W)
      ((fderiv ℝ W (tangentArray T z)).comp (tangentArray T) +
        ∑ x, (normalMap T x z) • normalMap T x) z := by
  have h := hW.hasFDerivAt.comp z (tangentArray T).hasFDerivAt
  have hn (x : X) : HasFDerivAt (fun z => (normalMap T x z) ^ 2 / 2)
      ((normalMap T x z) • normalMap T x) z := by
    have hp := ((normalMap T x).hasFDerivAt (x := z).pow 2).const_smul (1 / 2 : ℝ)
    convert hp using 1
    · funext v
      simp [smul_eq_mul]
      ring
    · ext v
      simp [smul_smul]
  exact h.add (HasFDerivAt.fun_sum fun x _ => hn x)

omit [DecidableEq X] in
theorem fixedEnergy_fderiv (T : Config X n) (W : TangentCoords T → ℝ)
    (z h : X × Fin n → ℝ) (hW : DifferentiableAt ℝ W (tangentArray T z)) :
    fderiv ℝ (fixedEnergy T W) z h =
      fderiv ℝ W (tangentArray T z) (tangentArray T h) +
        ∑ x, normalMap T x z * normalMap T x h := by
  rw [(hasFDerivAt_fixedEnergy T W z hW).fderiv]
  simp

omit [DecidableEq X] in
theorem fixedEnergy_smooth (T : Config X n) (W : TangentCoords T → ℝ)
    (z : X × Fin n → ℝ) {k : WithTop ℕ∞} (hW : ContDiffAt ℝ k W (tangentArray T z)) :
    ContDiffAt ℝ k (fixedEnergy T W) z :=
  (hW.comp z (tangentArray T).contDiff.contDiffAt).add
    (ContDiffAt.sum fun x _ => (((normalMap T x).contDiff.contDiffAt).pow 2).div_const 2)

omit [DecidableEq X] in
theorem fixedEnergy_hessian (T : Config X n) (W : TangentCoords T → ℝ)
    (z h k : X × Fin n → ℝ) (hW : ContDiffAt ℝ 2 W (tangentArray T z)) :
    iteratedFDeriv ℝ 2 (fixedEnergy T W) z ![h, k] =
      iteratedFDeriv ℝ 2 W (tangentArray T z) ![tangentArray T h, tangentArray T k] +
        ∑ x, normalMap T x h * normalMap T x k := by
  have hloc : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ W (tangentArray T w) := by
    filter_upwards [(tangentArray T).continuous.continuousAt.eventually
      (hW.eventually (by norm_num))] with w hw
    exact hw.differentiableAt (by norm_num)
  have hfirst :
      (fun w => fderiv ℝ (fixedEnergy T W) w k) =ᶠ[𝓝 z]
      (fun w => fderiv ℝ W (tangentArray T w) (tangentArray T k) +
        ∑ x, normalMap T x w * normalMap T x k) := by
    filter_upwards [hloc] with w hw
    exact fixedEnergy_fderiv T W w k hw
  have hd := (hW.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hder :
      HasFDerivAt (fun w => fderiv ℝ W (tangentArray T w) (tangentArray T k))
        ((ContinuousLinearMap.apply ℝ ℝ (tangentArray T k)).comp
          ((fderiv ℝ (fderiv ℝ W) (tangentArray T z)).comp (tangentArray T))) z :=
    (ContinuousLinearMap.apply ℝ ℝ (tangentArray T k)).hasFDerivAt.comp z
      (hd.hasFDerivAt.comp z (tangentArray T).hasFDerivAt)
  have hn (x : X) : HasFDerivAt (fun w => normalMap T x w * normalMap T x k)
      (normalMap T x k • normalMap T x) z := by
    simpa [mul_comm] using (normalMap T x).hasFDerivAt.mul_const (normalMap T x k)
  have he := (hder.add (HasFDerivAt.fun_sum fun x _ => hn x)).congr_of_eventuallyEq hfirst
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  have hdf := ((fixedEnergy_smooth T W z hW).fderiv_right (m := 1)
    (by norm_num)).differentiableAt (by norm_num)
  have happ := ((ContinuousLinearMap.apply ℝ ℝ k).hasFDerivAt.comp z hdf.hasFDerivAt).fderiv
  change fderiv ℝ (fun w => fderiv ℝ (fixedEnergy T W) w k) z =
    (ContinuousLinearMap.apply ℝ ℝ k).comp (fderiv ℝ (fderiv ℝ (fixedEnergy T W)) z) at happ
  have hEq := congrArg (fun L : (X × Fin n → ℝ) →L[ℝ] ℝ => L h) happ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at hEq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] 
  rw [← hEq, he.fderiv]
  simp [mul_comm]

end

end SigmaModel.CompactMinimumTools
