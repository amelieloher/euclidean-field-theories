module

public import SigmaModel.Statements.Euclid.Parameters
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Coordinate jets on open charts (P2:L2635). -/

public section

namespace SigmaModel.EuclidParameters

open Set

variable {I : Type} [Fintype I] [DecidableEq I]

theorem partial_eq_iterated {U : Set (I → ℝ)} {f : (I → ℝ) → ℝ}
    (hU : IsOpen U) {r : ℕ} (hf : ContDiffOn ℝ (r : WithTop ℕ∞) f U)
    (n : ℕ) (hn : n ≤ r)
    (a : Fin n → I) (x : I → ℝ) (hx : x ∈ U) :
    euclidParamPartial f (List.ofFn a) x =
      iteratedFDeriv ℝ n f x (fun j => Pi.single (a j) 1) := by
  induction n generalizing x with
  | zero => simp [euclidParamPartial, iteratedFDeriv_zero_apply]
  | succ n ih =>
    rw [List.ofFn_succ, euclidParamPartial, Bg.coordDeriv]
    have he : (euclidParamPartial f (List.ofFn (Fin.tail a))) =ᶠ[nhds x]
        (fun y => iteratedFDeriv ℝ n f y (fun j => Pi.single (Fin.tail a j) 1)) :=
      Filter.mem_of_superset (hU.mem_nhds hx) fun y hy => ih (Nat.le_of_succ_le hn) _ y hy
    change fderiv ℝ (euclidParamPartial f (List.ofFn (Fin.tail a))) x _ = _
    rw [he.fderiv_eq]
    have hd := (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (m := n) (by exact_mod_cast hn)
    exact (hd.iteratedFDeriv_succ_apply_left'
      (m := fun j => Pi.single (a j) 1)).symm

/-- Bound the operator norm using the finitely many standard-coordinate entries. -/
theorem norm_le_coordinate_bound {n : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => I → ℝ) ℝ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ a : Fin n → I,
      ‖M (fun j => Pi.single (a j) 1)‖ ≤ B) :
    ‖M‖ ≤ (Fintype.card (Fin n → I) : ℝ) * B := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have hv : v = fun j => ∑ i : I, v j i • Pi.single i (1 : ℝ) := by
    funext j i
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  change ‖M.toMultilinearMap (fun j => ∑ i : I, v j i • Pi.single i (1 : ℝ))‖ ≤ _
  rw [MultilinearMap.map_sum]
  calc
    _ ≤ ∑ a : Fin n → I, ‖M.toMultilinearMap (fun j => v j (a j) •
        Pi.single (a j) 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _a : Fin n → I, B * ∏ j, ‖v j‖ := by
      apply Finset.sum_le_sum
      intro a _
      rw [MultilinearMap.map_smul_univ, norm_smul, Real.norm_eq_abs, Finset.abs_prod]
      have hp : ∏ j, |v j (a j)| ≤ ∏ j, ‖v j‖ :=
        Finset.prod_le_prod₀ (fun j _ => abs_nonneg (v j (a j)))
          (fun j _ => by simpa [Real.norm_eq_abs] using norm_le_pi_norm (v j) (a j))
      exact (mul_le_mul hp (h a) (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
    _ = _ := by simp [mul_assoc]

end SigmaModel.EuclidParameters
