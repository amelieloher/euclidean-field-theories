module

public import SigmaModel.Defs.Spin.Harmonic
public import SigmaModel.Proofs.Bg.Sphere.Calculus.HorizontalGenerator
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The common-rotation derivative in `SpinCutoff.Stmt`, L3413. -/

public section

namespace SigmaModel.SpinCutoffBounds

open Bg NormedSpace
open scoped ENNReal

private theorem rotation_entry {n : ℕ} (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A)
    (i j : Fin n) :
    HasDerivAt (fun t : ℝ => rotationExpIso A hA t (EuclideanSpace.single j 1) i)
      (A (EuclideanSpace.single j 1) i) 0 := by
  have h := hasDerivAt_rotationExp_apply A 0 (EuclideanSpace.single j 1)
  rw [rotationExp_zero] at h
  exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt 0 h

private theorem rotation_product {n l : ℕ} (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A)
    (i j : Fin l → Fin n) :
    ∃ d : ℝ, HasDerivAt
      (fun t : ℝ => ∏ a, rotationExpIso A hA t (EuclideanSpace.single (j a) 1) (i a)) d 0 ∧
      ‖d‖ ≤ (l : ℝ) * ‖A‖ := by
  classical
  let f (a : Fin l) (t : ℝ) :=
    rotationExpIso A hA t (EuclideanSpace.single (j a) 1) (i a)
  let d (a : Fin l) := A (EuclideanSpace.single (j a) 1) (i a)
  have hf (a : Fin l) : ‖f a 0‖ ≤ 1 := by
    refine (PiLp.norm_apply_le _ _).trans ?_
    rw [(rotationExpIso A hA 0).norm_map, PiLp.norm_single 2 (fun _ => ℝ), norm_one]
  have hd (a : Fin l) : ‖d a‖ ≤ ‖A‖ := by
    refine (PiLp.norm_apply_le _ _).trans ((A.le_opNorm _).trans ?_)
    rw [PiLp.norm_single 2 (fun _ => ℝ), norm_one, mul_one]
  refine ⟨_, HasDerivAt.fun_finsetProd (fun a _ => rotation_entry A hA (i a) (j a)), ?_⟩
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _a : Fin l, ‖A‖ := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_smul, norm_prod]
      exact (mul_le_mul (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => hf k) (hd a)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp

private theorem tensor_rotation_derivative {n l : ℕ}
    (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) (T : Tensor n l) :
    ∃ D : Tensor n l, HasDerivAt (fun t : ℝ => tensorRot (rotationExpIso A hA t) T) D 0 ∧
      ‖D‖ ≤ ((Fintype.card (Fin l → Fin n) : ℝ) ^ 2 * l) * ‖A‖ * ‖T‖ := by
  classical
  let I := Fin l → Fin n
  choose d hder hd using fun i j : I => rotation_product A hA i j
  let a (i : I) := ∑ j : I, T j * d i j
  have ha (i : I) : ‖a i‖ ≤ (Fintype.card I : ℝ) * (‖T‖ * ((l : ℝ) * ‖A‖)) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : I, ‖T‖ * ((l : ℝ) * ‖A‖) := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul]
        exact mul_le_mul (PiLp.norm_apply_le T j) (hd i j) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)
  let D : Tensor n l := e.symm a
  have hcurve : HasDerivAt (fun t : ℝ => e (tensorRot (rotationExpIso A hA t) T)) a 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    exact HasDerivAt.fun_sum fun j _ => (hder i j).const_mul (T j)
  refine ⟨D, ?_, ?_⟩
  · simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using
      e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hcurve
  · let B := EuclideanSpace.basisFun I ℝ
    calc
      ‖D‖ = ‖∑ i, a i • B i‖ := by
        congr 1
        symm
        exact B.sum_repr D
      _ ≤ ∑ i, ‖a i • B i‖ := norm_sum_le _ _
      _ = ∑ i, ‖a i‖ := by
        simp only [norm_smul, B.orthonormal.norm_eq_one, mul_one]
      _ ≤ ∑ _i : I, (Fintype.card I : ℝ) * (‖T‖ * ((l : ℝ) * ‖A‖)) :=
        Finset.sum_le_sum fun i _ => ha i
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem common_rotation_le {S : Finset Lattice} {n l : ℕ}
    {F : (S → Amb n) → Tensor n l} {q : Config S n}
    (heq : SpinTensorEquivariant F) (hF : DifferentiableAt ℝ F (ambientConfig q))
    (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) :
    ‖fderiv ℝ F (ambientConfig q) (fun y => A (q y))‖ ≤
      ((Fintype.card (Fin l → Fin n) : ℝ) ^ 2 * l) * ‖A‖ * ‖F (ambientConfig q)‖ := by
  let p := ambientConfig q
  let g := rotationExpIso A hA
  let c (t : ℝ) := fun y : S => g t (q y)
  have hc : c 0 = p := by
    funext y
    change (exp ((0 : ℝ) • A)) (q y) = q y
    rw [rotationExp_zero]
    rfl
  have hc' : HasDerivAt c (fun y => A (q y)) 0 := by
    apply hasDerivAt_pi.mpr
    intro y
    have h := hasDerivAt_rotationExp_apply A 0 (q y)
    rw [rotationExp_zero] at h
    exact h
  have hF' : HasFDerivAt F (fderiv ℝ F p) (c 0) := by
    rw [hc]
    exact hF.hasFDerivAt
  obtain ⟨D, hD, hbound⟩ := tensor_rotation_derivative A hA (F p)
  have he : (fun t => F (c t)) = fun t => tensorRot (g t) (F p) :=
    funext fun t => heq (g t) q
  have hh := hF'.comp_hasDerivAt 0 hc'
  rw [show F ∘ c = fun t => tensorRot (g t) (F p) from he] at hh
  rw [← hh.deriv, hD.deriv]
  exact hbound

end SigmaModel.SpinCutoffBounds
