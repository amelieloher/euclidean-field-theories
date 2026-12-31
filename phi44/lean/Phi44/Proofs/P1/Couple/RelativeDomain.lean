module

public import Phi44.Defs.S7b.HelfferSjostrand
public import Phi44.Defs.S7.Energy
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Phi44.Proofs.S7b.Gibbs.Moments
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Regularity after subtracting the covariance quadratic in paper
lines 3285 and 3322. -/

namespace Phi44.Proofs

open Matrix MeasureTheory
open scoped ContDiff

private noncomputable def rowCLM {X : Type*} [Fintype X] (P : Matrix X X ℝ) (i : X) :
    (X → ℝ) →L[ℝ] ℝ := ∑ j, P i j • ContinuousLinearMap.proj j

private theorem rowCLM_apply {X : Type*} [Fintype X] (P : Matrix X X ℝ) (i : X) (v : X → ℝ) :
    rowCLM P i v = (P *ᵥ v) i := by
  simp only [rowCLM, Matrix.mulVec, dotProduct, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply]

private theorem quadratic_contDiff {X : Type*} [Fintype X] (P : Matrix X X ℝ) :
    ContDiff ℝ ∞ (fun v => 1 / 2 * (v ⬝ᵥ (P *ᵥ v))) := by
  unfold dotProduct
  apply contDiff_const.mul
  refine ContDiff.sum fun j _ => (ContinuousLinearMap.proj j : (X → ℝ) →L[ℝ] ℝ).contDiff.mul ?_
  have hh : (fun x => (P *ᵥ x) j) = ⇑(rowCLM P j) := funext fun x => (rowCLM_apply P j x).symm
  rw [hh]
  exact (rowCLM P j).contDiff

private theorem quadratic_partial {X : Type*} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ)
    (hP : Pᵀ = P) (i : X) (v : X → ℝ) :
    sitePartial i (fun v => 1 / 2 * (v ⬝ᵥ (P *ᵥ v))) v = rowCLM P i v := by
  have hd (j : X) := ((ContinuousLinearMap.proj j).hasFDerivAt (x := v)).mul
    ((rowCLM P j).hasFDerivAt (x := v))
  have hs := (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => hd j).const_mul (1 / 2)
  have hh (j : X) (z : X → ℝ) :
      (⇑(ContinuousLinearMap.proj j : (X → ℝ) →L[ℝ] ℝ) * ⇑(rowCLM P j)) z =
        z j * (P *ᵥ z) j := by
    change z j * rowCLM P j z = _
    rw [rowCLM_apply]
  simp only [hh, ContinuousLinearMap.proj_apply, rowCLM_apply] at hs
  rw [sitePartial, show fderiv ℝ (fun x => 1 / 2 * (x ⬝ᵥ (P *ᵥ x))) v = _ from hs.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul, _root_.sum_apply, _root_.add_apply, ContinuousLinearMap.proj_apply,
    rowCLM_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have he (j : X) : P j i = P i j := congrFun (congrFun (congrArg Matrix.of.symm hP) i) j
  simp_rw [he, mul_comm (v _), Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private theorem relative_partial {X : Type*} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) (hP : Pᵀ = P) {H : (X → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H)
    (i : X) :
    sitePartial i (fun z => H z - 1 / 2 * (z ⬝ᵥ (P *ᵥ z))) =
      fun z => sitePartial i H z - rowCLM P i z := by
  funext z
  change fderiv ℝ (fun z => H z - 1 / 2 * (z ⬝ᵥ (P *ᵥ z))) z (Pi.single i 1) = _
  rw [fderiv_fun_sub (hH.differentiable (by simp) z)
    ((quadratic_contDiff P).differentiable (by simp) z), _root_.sub_apply]
  exact congrArg (sitePartial i H z - ·) (quadratic_partial P hP i z)

private theorem relative_second_partial {X : Type*} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) (hP : Pᵀ = P) {H : (X → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H)
    (φ : X → ℝ) (i j : X) :
    sitePartial i (sitePartial j (fun z => H z - 1 / 2 * (z ⬝ᵥ (P *ᵥ z)))) φ =
      sitePartial i (sitePartial j H) φ - P j i := by
  rw [relative_partial P hP hH j]
  let L := ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : X → ℝ)
  have hC : ContDiff ℝ 1 (sitePartial j H) :=
    L.contDiff.comp (hH.fderiv_right (m := 1) (by simp))
  change fderiv ℝ (fun z => sitePartial j H z - rowCLM P j z) φ (Pi.single i 1) =
    fderiv ℝ (sitePartial j H) φ (Pi.single i 1) - P j i
  rw [fderiv_fun_sub (hC.differentiable (by norm_num) φ) (rowCLM P j).differentiableAt,
    _root_.sub_apply, (rowCLM P j).hasFDerivAt.fderiv, rowCLM_apply]
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Smoothness and square-integrable force after subtracting a symmetric
quadratic from an energy with an (L^2) force. -/
public theorem coupling_relative_regular {X : Type*} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) (hP : Pᵀ = P) {H : (X → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H)
    (μ : Measure (X → ℝ)) (hL : ∀ i, MemLp (fun z : X → ℝ => z i) 2 μ)
    (hD : ∀ i, MemLp (sitePartial i H) 2 μ) :
    let V := fun z => H z - 1 / 2 * (z ⬝ᵥ (P *ᵥ z))
    ContDiff ℝ ∞ V ∧ (∀ i, MemLp (sitePartial i V) 2 μ) := by
  intro V
  refine ⟨hH.sub (quadratic_contDiff P), fun i => ?_⟩
  change MemLp (sitePartial i (fun z => H z - 1 / 2 * (z ⬝ᵥ (P *ᵥ z)))) 2 μ
  rw [relative_partial P hP hH i]
  apply (hD i).sub
  change MemLp (fun z => rowCLM P i z) 2 μ
  simp only [rowCLM_apply, Matrix.mulVec, dotProduct]
  exact memLp_finsetSum _ fun j _ => (hL j).const_mul _

/-- Every fixed finite precision has a finite quadratic-form upper bound,
with no uniformity needed in the time choice for a link. -/
public theorem coupling_precision_has_upper_bound {X : Type*} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) :
    ∃ B : ℝ, ∀ v : X → ℝ, v ⬝ᵥ (P *ᵥ v) ≤ B * ∑ x, v x ^ 2 := by
  let C := ∑ i : X, ∑ j : X, |P i j|
  refine ⟨(Fintype.card X : ℝ) ^ 2 * C, fun v => ?_⟩
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hc (i j : X) : |P i j| ≤ C := by
    dsimp only [C]
    exact (Finset.single_le_sum (f := fun z => |P i z|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum
        (f := fun x => ∑ y, |P x y|) (fun _ _ => by positivity) (Finset.mem_univ i))
  have hv (i j : X) : |v i * v j| ≤ ∑ x, v x ^ 2 := by
    have hi := Finset.single_le_sum (f := fun x => v x ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
    have hj := Finset.single_le_sum (f := fun x => v x ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)
    rw [abs_mul]
    nlinarith only [hi, hj, sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  calc
    _ ≤ ∑ _ : X, ∑ _ : X, C * (∑ x, v x ^ 2) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      calc
        _ ≤ |v i * (P i j * v j)| := le_abs_self _
        _ = |P i j| * |v i * v j| := by rw [show v i * (P i j * v j) = P i j * (v i * v j) by ring, abs_mul]
        _ ≤ _ := mul_le_mul (hc i j) (hv i j) (abs_nonneg _) hC
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; rw [← Finset.mul_sum]; ring

/-- A lower Hessian bound for the energy gives a lower Hessian bound for
the covariance-relative force on a finite torus. -/
public theorem coupling_relative_curvature {X : Type*} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) (hP : Pᵀ = P) {H : (X → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H)
    {c : ℝ} (hlow : HessianGE c H) :
    let V := fun z => H z - 1 / 2 * (z ⬝ᵥ (P *ᵥ z))
    ∃ k : ℝ, ∀ φ f : X → ℝ, -k * ∑ x, f x ^ 2 ≤
      ∑ x, ∑ y, f x * sitePartial x (sitePartial y V) φ * f y := by
  intro V
  obtain ⟨B, hB⟩ := coupling_precision_has_upper_bound P
  refine ⟨B - c, fun φ f => ?_⟩
  have hp (i j : X) : P j i = P i j := congrFun (congrFun (congrArg Matrix.of.symm hP) i) j
  change - (B - c) * ∑ x, f x ^ 2 ≤ ∑ x, ∑ y,
    f x * sitePartial x (sitePartial y (fun z => H z - 1 / 2 * (z ⬝ᵥ (P *ᵥ z)))) φ * f y
  simp only [relative_second_partial P hP hH, hp, mul_sub, sub_mul, Finset.sum_sub_distrib]
  have h := hlow φ f
  have hh := hB f
  have he : f ⬝ᵥ (P *ᵥ f) = ∑ x, ∑ y, f x * P x y * f y := by
    unfold Matrix.mulVec dotProduct
    simp only [Finset.mul_sum, mul_assoc]
  rw [he] at hh
  calc
    _ = c * (∑ x, f x ^ 2) - B * ∑ x, f x ^ 2 := by ring
    _ ≤ _ := sub_le_sub h hh

end Phi44.Proofs
