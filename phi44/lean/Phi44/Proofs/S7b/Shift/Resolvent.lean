module

public import Phi44.Defs.S7b.HelfferSjostrand
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The inverse equation for the fluctuation of a transfer column (paper lines 1592–1594). -/

public section

open MeasureTheory

namespace Phi44.Proofs

variable {X Y : Type} [Fintype X] [DecidableEq X]

private theorem column_partial_sub_const (x : X) (F : (X → ℝ) → ℝ) (a : ℝ) :
    sitePartial x (fun z => F z - a) = sitePartial x F := by
  funext z
  rw [sitePartial, sitePartial, fderiv_sub_const]

/-- Subtracting a deterministic column changes the datum by its Hessian contraction. -/
theorem shift_fluctuation_equation {W : (X → ℝ) → ℝ} {Tadj : X → Y → ℝ}
    {J : (X → ℝ) → X → Y → ℝ} (hJ : IsTransferMatrix W Tadj J)
    (v : X → ℝ) (y : Y)
    (hv : ∀ i, ∑ x, sitePartial i (sitePartial x W) 0 * v x = Tadj i y)
    (z : X → ℝ) (I : Fin 1 → X) :
    hsOperator W (fun ψ K => J ψ (K 0) y - v (K 0)) z I =
      ∑ x, (sitePartial (I 0) (sitePartial x W) 0 - sitePartial (I 0) (sitePartial x W) z) * v x := by
  have heq (x : X) : (Function.update I 0 x) 0 = x := Function.update_self _ _ _
  have h := hJ.equation y z I
  rw [← hv] at h
  simp only [hsOperator, column_partial_sub_const, Fin.sum_univ_one, heq] at h ⊢
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib] at h ⊢
  linarith only [h]

/-- The fluctuation is the weak inverse of the Hessian difference contracted with the column. -/
theorem shift_fluctuation_inverse (hclassical : HSInverse.OfClassical.Stmt)
    {W : (X → ℝ) → ℝ} {Tadj : X → Y → ℝ}
    {J : (X → ℝ) → X → Y → ℝ} (hJ : IsTransferMatrix W Tadj J)
    {c : ℝ} (hc : 0 < c) (hW : HasPolyHigherDerivs W) (hess : HessianGE c W)
    (v : X → ℝ) (y : Y)
    (hv : ∀ i, ∑ x, sitePartial i (sitePartial x W) 0 * v x = Tadj i y)
    (hF : ∀ i, MemLp (fun z => ∑ x,
      (sitePartial i (sitePartial x W) 0 - sitePartial i (sitePartial x W) z) * v x) 2 (gibbsLaw W)) :
    IsHSInverse W
      (fun z (I : Fin 1 → X) => ∑ x, (sitePartial (I 0) (sitePartial x W) 0 -
        sitePartial (I 0) (sitePartial x W) z) * v x)
      (fun z I => J z (I 0) y - v (I 0)) := by
  obtain ⟨hdensity, hinv⟩ := hclassical X W c hc hW hess
  let := hdensity.isProbabilityMeasure
  refine hinv 1 _ _ (fun I => ?_) (fun I => ?_) (fun I => hF (I 0)) (fun z I => ?_)
  · exact ((hJ.contDiff (I 0) y).sub contDiff_const).of_le (by simp)
  · exact (hJ.memLp (I 0) y).sub (memLp_const _)
  · exact shift_fluctuation_equation hJ v y hv z I

/-- The transfer equation itself gives a weak inverse for the constant datum. -/
theorem shift_transfer_inverse (hclassical : HSInverse.OfClassical.Stmt)
    {W : (X → ℝ) → ℝ} {Tadj : X → Y → ℝ}
    {J : (X → ℝ) → X → Y → ℝ} (hJ : IsTransferMatrix W Tadj J)
    {c : ℝ} (hc : 0 < c) (hW : HasPolyHigherDerivs W) (hess : HessianGE c W) (y : Y) :
    IsHSInverse W (fun _ (I : Fin 1 → X) => Tadj (I 0) y)
      (fun z I => J z (I 0) y) := by
  obtain ⟨hdensity, hinv⟩ := hclassical X W c hc hW hess
  let := hdensity.isProbabilityMeasure
  exact hinv 1 _ _ (fun I => (hJ.contDiff (I 0) y).of_le (by simp))
    (fun I => hJ.memLp (I 0) y) (fun _ => memLp_const _) (hJ.equation y)

end Phi44.Proofs
