module

public import SigmaModel.Proofs.Obs.Fold.KernelAlgebra
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Counting norm estimates for the Green argument of CutSupremum, P2:L2428–2431. -/

public section

namespace SigmaModel.PredSup
noncomputable section

open scoped BigOperators

/-- Uniform absolute row mass. -/
@[expose] def RowMass {X Y : Type} (K : X → Y → ℝ) (R : ℝ) : Prop :=
  ∀ x, Summable (fun y => |K x y|) ∧ (∑' y, |K x y|) ≤ R

@[expose] def action {X Y : Type} (K : X → Y → ℝ) (f : Y → ℝ) (x : X) : ℝ :=
  ∑' y, K x y * f y

theorem square_point {X : Type} {f : X → ℝ} (hf : Summable (fun x => f x ^ 2))
    (x : X) : |f x| ≤ Real.sqrt (∑' y, f y ^ 2) := by
  apply Real.abs_le_sqrt
  exact hf.le_tsum x (fun _ _ => sq_nonneg _)

theorem action_abs_summable {X Y : Type} {K : X → Y → ℝ} {f : Y → ℝ} {R F : ℝ}
    (hK : RowMass K R) (hf : ∀ y, |f y| ≤ F) (x : X) :
    Summable (fun y => |K x y * f y|) := by
  refine ((hK x).1.mul_right F).of_nonneg_of_le (fun _ => abs_nonneg _) fun y => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hf y) (abs_nonneg _)

theorem action_sup {X Y : Type} {K : X → Y → ℝ} {f : Y → ℝ} {R F : ℝ}
    (hK : RowMass K R) (hF : 0 ≤ F) (hf : ∀ y, |f y| ≤ F) (x : X) :
    |action K f x| ≤ R * F := by
  have hs := action_abs_summable hK hf x
  unfold action
  calc
    _ ≤ ∑' y, |K x y * f y| := by simpa [Real.norm_eq_abs] using
      (norm_tsum_le_tsum_norm (f := fun y => K x y * f y) (by simpa using hs))
    _ ≤ ∑' y, |K x y| * F := hs.tsum_le_tsum
      (fun y => by rw [abs_mul]; gcongr; exact hf y) ((hK x).1.mul_right F)
    _ ≤ _ := by rw [tsum_mul_right]; gcongr; exact (hK x).2

theorem counting_cauchy {X : Type} {f g : X → ℝ}
    (hf : Summable (fun x => f x ^ 2)) (hg : Summable (fun x => g x ^ 2)) :
    Summable (fun x => |f x * g x|) ∧
      |∑' x, f x * g x| ≤ Real.sqrt (∑' x, f x ^ 2) * Real.sqrt (∑' x, g x ^ 2) := by
  have hs : Summable (fun x => |f x * g x|) :=
    ((hf.add hg).div_const 2).of_nonneg_of_le (fun _ => abs_nonneg _) fun x => by
      rw [abs_mul]
      nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]
  refine ⟨hs, ?_⟩
  apply le_of_tendsto' hs.of_abs.hasSum.abs
  intro s
  calc
    _ ≤ ∑ x ∈ s, |f x| * |g x| := by
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun x => f x * g x) s
    _ ≤ Real.sqrt (∑ x ∈ s, f x ^ 2) * Real.sqrt (∑ x ∈ s, g x ^ 2) := by
      simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt s
        (fun x => |f x|) (fun x => |g x|)
    _ ≤ _ := by
      gcongr
      · exact hf.sum_le_tsum s (fun _ _ => sq_nonneg _)
      · exact hg.sum_le_tsum s (fun _ _ => sq_nonneg _)

end
end SigmaModel.PredSup
