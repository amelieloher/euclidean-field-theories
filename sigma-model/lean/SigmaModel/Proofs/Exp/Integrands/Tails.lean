module

public import SigmaModel.Proofs.Exp.Integrands.Fields
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Absolute kinetic tail envelopes for IntegrandBounded (L1463–L1466, L1636–L1640)
-/

public section

namespace SigmaModel.IntegrandBounded

open BoundedMeasurable

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (B : Finset G') (m : Finset (Mark G G')) (V : Config G' n)

private theorem root_abs_summable {c A : ℝ} (hc : 0 ≤ c)
    {k : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    (hk : KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1-f.1)) c k A A)
    (e : EdgeOf Lattice) : Summable fun f => |k e f| := by
  apply (hk.1 e).1.of_nonneg_of_le (fun f => abs_nonneg _)
  intro f
  rw [Real.norm_eq_abs]
  exact le_mul_of_one_le_left (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg hc (by unfold euclNorm; positivity)))

private theorem diff_bound (T : Periods G) (q : Config G n) (e : EdgeOf G) :
    ‖T.diff q e‖ ≤ 2 := by
  unfold Periods.diff
  exact (norm_sub_le _ _).trans (by simp; norm_num)

theorem bm_tailIn {c A : ℝ} (hc : 0 ≤ c)
    (hk : KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1-f.1)) c X.O.root A A)
    (o : G') (P : Finset G') :
    BoundedMeasurable (fun q => X.tailIn ⟨B,m,V,q⟩ o P) := by
  classical
  unfold StepOn.tailIn
  dsimp only
  refine BoundedMeasurable.finsetSum (X.edges B) fun e _ => ?_
  have hm := (bounded_mask (n := n) X.T X.S.rStar X.u e).div_const 2
  apply ((const (endWeight X.g X.T X.T' e o)).mul hm).mul
  let e₀ : EdgeOf Lattice := (X.T.lift e.1, e.2)
  let W (f : EdgeOf Lattice × EdgeOf Lattice) :=
    4 * (|X.O.root e₀ f.1| * |X.O.root e₀ f.2|)
  have hs := root_abs_summable hc hk e₀
  have hW : Summable W :=
    (hs.mul_of_nonneg hs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).mul_left 4
  apply BoundedMeasurable.tsum (D := W) (hD := hW)
  · intro f
    unfold StepOn.tailInSummand
    dsimp only
    split
    · exact measurable_const.mul
        ((bounded_diff (n := n) X.T (X.T.projEdge f.1)).inner
          (bounded_diff X.T (X.T.projEdge f.2))).1
    · exact measurable_const
  · intro f q
    unfold StepOn.tailInSummand
    dsimp only
    split
    · rw [norm_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have h := (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (diff_bound X.T q (X.T.projEdge f.1))
          (diff_bound X.T q (X.T.projEdge f.2)) (norm_nonneg _) (by norm_num))
      calc
        _ ≤ (|X.O.root e₀ f.1| * |X.O.root e₀ f.2|) * (2 * 2) :=
          mul_le_mul_of_nonneg_left h (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = W f := by dsimp [W]; ring
    · dsimp [W]
      rw [abs_zero]
      positivity

theorem bm_tailOut (o : G') (P : Finset G') :
    BoundedMeasurable (fun q => X.tailOut ⟨B,m,V,q⟩ o P) :=
  const (X.tailOut ⟨B,m,V,X.parent V⟩ o P)

end SigmaModel.IntegrandBounded
