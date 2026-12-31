module

public import SigmaModel.Proofs.Pred.Supremum.Counting

/-! Absolute reassociation for bounded functions, P2:L2419–2421. -/

public section
namespace SigmaModel.PredSup
noncomputable section

theorem action_assoc {X Y Z : Type} {A : X → Y → ℝ} {B : Y → Z → ℝ}
    {r s F : ℝ} (hA : RowMass A r) (hB : RowMass B s)
    {f : Z → ℝ} (_hF : 0 ≤ F) (hf : ∀ z, |f z| ≤ F) (x : X) :
    action (kerMul A B) f x = action A (action B f) x := by
  have hp : Summable (fun p : Y × Z => |A x p.1| * |B p.1 p.2|) := by
    apply (summable_prod_of_nonneg
      (f := fun p : Y × Z => |A x p.1| * |B p.1 p.2|)
      (fun p => mul_nonneg (abs_nonneg _) (abs_nonneg _))).2
    constructor
    · intro y
      exact (hB y).1.mul_left (|A x y|)
    · simp only [tsum_mul_left]
      exact ((hA x).1.mul_right s).of_nonneg_of_le
        (fun y => mul_nonneg (abs_nonneg _) (tsum_nonneg fun _ => abs_nonneg _))
        (fun y => mul_le_mul_of_nonneg_left (hB y).2 (abs_nonneg _))
  have hsum : Summable (fun p : Y × Z => A x p.1 * B p.1 p.2 * f p.2) := by
    apply Summable.of_abs
    simp only [abs_mul]
    exact (hp.mul_right F).of_nonneg_of_le (fun _ => by positivity)
      (fun p => mul_le_mul_of_nonneg_left (hf p.2) (by positivity))
  simp only [action, kerMul, ← tsum_mul_right, ← tsum_mul_left, ← mul_assoc]
  exact hsum.tsum_comm

theorem rowMass_mul {X Y Z : Type} {A : X → Y → ℝ} {B : Y → Z → ℝ}
    {r s : ℝ} (hs : 0 ≤ s) (hA : RowMass A r) (hB : RowMass B s) :
    RowMass (kerMul A B) (r*s) := by
  intro x
  have hp : Summable (fun p : Y × Z => |A x p.1| * |B p.1 p.2|) := by
    apply (summable_prod_of_nonneg
      (f := fun p : Y × Z => |A x p.1| * |B p.1 p.2|)
      (fun p => mul_nonneg (abs_nonneg _) (abs_nonneg _))).2
    constructor
    · intro y
      exact (hB y).1.mul_left (|A x y|)
    · simp only [tsum_mul_left]
      exact ((hA x).1.mul_right s).of_nonneg_of_le
        (fun y => mul_nonneg (abs_nonneg _) (tsum_nonneg fun _ => abs_nonneg _))
        (fun y => mul_le_mul_of_nonneg_left (hB y).2 (abs_nonneg _))
  have hmajor (z : Z) : |kerMul A B x z| ≤ ∑' y, |A x y| * |B y z| := by
    simpa only [kerMul, Real.norm_eq_abs, abs_mul] using
      norm_tsum_le_tsum_norm (f := fun y => A x y * B y z)
        (by simpa only [Real.norm_eq_abs, abs_mul, Prod.swap] using hp.prod_symm.prod_factor z)
  have h := hp.prod_symm.prod.of_nonneg_of_le (fun z => abs_nonneg _) hmajor
  refine ⟨h, (h.tsum_le_tsum hmajor hp.prod_symm.prod).trans ?_⟩
  rw [hp.tsum_comm]
  simp only [tsum_mul_left]
  have hp' : Summable (fun y => |A x y| * ∑' z, |B y z|) := by
    simpa only [tsum_mul_left] using hp.prod
  calc
    _ ≤ ∑' y, |A x y| * s := hp'.tsum_le_tsum
      (fun y => mul_le_mul_of_nonneg_left (hB y).2 (abs_nonneg _)) ((hA x).1.mul_right s)
    _ ≤ _ := by rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right (hA x).2 hs

end
end SigmaModel.PredSup


