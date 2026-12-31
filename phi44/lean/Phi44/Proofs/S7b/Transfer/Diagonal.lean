module

public import Phi44.Defs.S7b.HelfferSjostrand
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The diagonal Hessian of a sum of one-site energies, as in paper line 3861. -/

open scoped ContDiff

namespace Phi44.Proofs.TransferRegularity

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem sitePotential_smooth (V : X → ℝ → ℝ)
    (hW : ContDiff ℝ ∞ fun z : X → ℝ => ∑ j, V j (z j)) (i : X) :
    ContDiff ℝ ∞ (V i) := by
  let L : ℝ →L[ℝ] (X → ℝ) :=
    (LinearIsometry.single ℝ (fun _ : X => ℝ) i).toContinuousLinearMap
  have he : V i = fun t => (∑ j, V j (L t j)) -
      ∑ j ∈ Finset.univ.erase i, V j 0 := by
    funext t
    have hsplit := Finset.sum_erase_add (s := Finset.univ)
      (f := fun j => V j (L t j)) (Finset.mem_univ i)
    have hsum : ∑ j ∈ Finset.univ.erase i, V j (L t j) =
        ∑ j ∈ Finset.univ.erase i, V j 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      change V j ((Pi.single i t : X → ℝ) j) = V j 0
      rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
    have hi : L t i = t := Pi.single_eq_same (M := fun _ : X => ℝ) i t
    rw [hsum, hi] at hsplit
    linarith
  rw [he]
  exact (hW.comp L.contDiff).sub contDiff_const

private theorem partial_eval {v : ℝ → ℝ} (hv : Differentiable ℝ v)
    (i j : X) (z : X → ℝ) :
    sitePartial i (fun t => v (t j)) z = deriv v (z j) * (Pi.single i 1 : X → ℝ) j := by
  let P : (X → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hd := ((hv (z j)).hasDerivAt.comp_hasFDerivAt z P.hasFDerivAt).fderiv
  unfold sitePartial
  change fderiv ℝ (v ∘ P) z (Pi.single i 1) = _
  rw [hd]
  rfl

/-- Distinct sites have vanishing mixed Hessian entries. -/
public theorem sitePotential_mixed_zero (V : X → ℝ → ℝ)
    (hW : ContDiff ℝ ∞ fun z : X → ℝ => ∑ j, V j (z j)) (i j : X) (hij : i ≠ j)
    (z : X → ℝ) : sitePartial i (sitePartial j fun t : X → ℝ => ∑ x, V x (t x)) z = 0 := by
  have hV (x : X) := sitePotential_smooth V hW x
  have hd (x : X) := (hV x).differentiable (by simp)
  have he : sitePartial j (fun t : X → ℝ => ∑ x, V x (t x)) = fun t => deriv (V j) (t j) := by
    funext t
    unfold sitePartial
    have hdiff (x : X) : DifferentiableAt ℝ (fun y : X → ℝ => V x (y x)) t :=
      (hd x).differentiableAt.comp t
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x).differentiableAt
    rw [fderiv_fun_sum (fun x _ => hdiff x), sum_apply]
    change (∑ x, sitePartial j (fun s => V x (s x)) t) = _
    simp only [partial_eval (hd _), Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [he, partial_eval (((hV j).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).differentiable_deriv_two),
    Pi.single_eq_of_ne hij.symm, mul_zero]

/-- Testing the full Hessian on the single-site direction gives its diagonal lower bound. -/
public theorem hessianGE_diagonal {W : (X → ℝ) → ℝ} {c : ℝ} (h : HessianGE c W)
    (z : X → ℝ) (i : X) : c ≤ sitePartial i (sitePartial i W) z := by
  simpa [Pi.single_apply, mul_ite, ite_mul, Finset.sum_ite_eq] using h z (Pi.single i 1)

end Phi44.Proofs.TransferRegularity
