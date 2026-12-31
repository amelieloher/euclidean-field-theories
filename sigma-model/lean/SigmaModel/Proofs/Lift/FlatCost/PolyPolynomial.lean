module

public import SigmaModel.Proofs.Lift.FlatCost.PolyKernel
public import SigmaModel.Proofs.Lift.FlatCost.PolynomialNorm
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The degree-two and degree-four polynomials retained in LiftFlatPoly (L3892–L3896). -/

@[expose] public section

open scoped RealInnerProductSpace
open MvPolynomial

namespace SigmaModel.LiftFlat

noncomputable section

def leadingPairPoly (h n : ℕ) : MvPolynomial (PairLabels h × Fin n) ℝ :=
  ∏ i, ∑ j : Fin n, (X (some (i, false), j) - X (none, j)) *
    (X (some (i, true), j) - X (none, j))

theorem leadingPairPoly_degree (h n : ℕ) : (leadingPairPoly h n).totalDegree ≤ 2 * h := by
  classical
  unfold leadingPairPoly
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin h, 2 := Finset.sum_le_sum fun i _ => by
      apply degree_sum_le
      intro j _
      let X' (l : PairLabels h) := (X (l, j) : MvPolynomial (PairLabels h × Fin n) ℝ)
      have hd (l : PairLabels h) : (X' l - X' none).totalDegree ≤ 1 :=
        (totalDegree_sub _ _).trans (by simp [X'])
      exact (totalDegree_mul _ _).trans (add_le_add (hd _) (hd _))
    _ = _ := by simp [mul_comm]

theorem leadingPairPoly_eval {h n : ℕ} (v : PairLabels h → Amb n) :
    eval (fun i => v i.1 i.2) (leadingPairPoly h n) = pairLeading v := by
  simp [leadingPairPoly, pairLeading, pairPrimary, PiLp.inner_apply, mul_comm]

theorem pairLeading_scale {h n : ℕ} (R : ℝ) (v : PairLabels h → Amb n) :
    pairLeading (fun i => R • v i) = R ^ (2 * h) * pairLeading v := by
  simp only [pairLeading, pairPrimary, ← smul_sub, real_inner_smul_left, real_inner_smul_right]
  simp_rw [← mul_assoc, ← sq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_mul]

end

end SigmaModel.LiftFlat
