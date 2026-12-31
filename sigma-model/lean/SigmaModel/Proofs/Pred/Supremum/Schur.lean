module

public import SigmaModel.Proofs.Pred.Supremum.Counting

/-! Schur's estimate for counting square sums, P2:L2428. -/

public section
namespace SigmaModel.PredSup
noncomputable section

private theorem schur_row_sq {X Y : Type} {K : X → Y → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hr : RowMass K R) {f : Y → ℝ}
    (hf : Summable (fun y => f y ^ 2)) (x : X)
    (hrow : Summable (fun y => |K x y| * f y ^ 2)) :
    action K f x ^ 2 ≤ R * ∑' y, |K x y| * f y ^ 2 := by
  have h₁ : Summable (fun y => (Real.sqrt |K x y|)^2) := by
    simp only [Real.sq_sqrt (abs_nonneg _)]
    exact (hr x).1
  have h₂ : Summable (fun y => (Real.sqrt |K x y| * |f y|)^2) := by
    simp only [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    exact hrow
  have h := counting_cauchy h₁ h₂
  have he (y : Y) : Real.sqrt |K x y| * (Real.sqrt |K x y| * |f y|) =
      |K x y * f y| := by
    rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), abs_mul]
  simp only [he, mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs, abs_abs] at h
  have ha := action_abs_summable hr (square_point hf) x
  have hh : |action K f x| ≤ Real.sqrt R * Real.sqrt (∑' y, |K x y| * f y ^ 2) := by
    calc
      _ ≤ ∑' y, |K x y * f y| := by
        simpa only [action, Real.norm_eq_abs] using
          (norm_tsum_le_tsum_norm (f := fun y => K x y * f y) (by simpa using ha))
      _ ≤ _ := by
        have hh := h.2
        rw [abs_of_nonneg (tsum_nonneg fun _ => abs_nonneg _)] at hh
        exact hh.trans (mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt (hr x).2) (Real.sqrt_nonneg _))
  have hh' := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs, mul_pow, Real.sq_sqrt hR,
    Real.sq_sqrt (tsum_nonneg fun _ => by positivity)] at hh'
  exact hh'

private theorem schur_column_sum {X Y : Type} {K : X → Y → ℝ} {C : ℝ}
    (hc : RowMass (kerT K) C) {f : Y → ℝ} (hf : Summable (fun y => f y ^ 2)) :
    Summable (fun p : X × Y => |K p.1 p.2| * f p.2 ^ 2) ∧
      (∑' x : X, ∑' y : Y, |K x y| * f y ^ 2) ≤ C * ∑' y, f y ^ 2 := by
  have hc₀ (y : Y) :
      0 ≤ (∑' x : X, |K x y|) * f y ^ 2 := by positivity
  have hc₁ (y : Y) : (∑' x : X, |K x y|) * f y ^ 2 ≤ C * f y ^ 2 :=
    mul_le_mul_of_nonneg_right (hc y).2 (sq_nonneg _)
  have hcol := (hf.mul_left C).of_nonneg_of_le hc₀ hc₁
  have hpair : Summable (fun p : Y × X => |K p.2 p.1| * f p.1 ^ 2) := by
    apply (summable_prod_of_nonneg
      (f := fun p : Y × X => |K p.2 p.1| * f p.1 ^ 2)
      (fun p => mul_nonneg (abs_nonneg _) (sq_nonneg _))).2
    constructor
    · intro y
      exact (hc y).1.mul_right (f y ^ 2)
    · simpa only [tsum_mul_right] using hcol
  refine ⟨hpair.prod_symm, ?_⟩
  have he : (∑' x : X, ∑' y : Y, |K x y| * f y ^ 2) =
      ∑' y : Y, ∑' x : X, |K x y| * f y ^ 2 := hpair.tsum_comm
  rw [he]
  simp only [tsum_mul_right]
  calc
    _ ≤ ∑' y, C * f y ^ 2 := hcol.tsum_le_tsum hc₁ (hf.mul_left C)
    _ = _ := tsum_mul_left

theorem action_schur {X Y : Type} {K : X → Y → ℝ} {R C : ℝ}
    (hR : 0 ≤ R) (_hC : 0 ≤ C) (hr : RowMass K R) (hc : RowMass (kerT K) C)
    {f : Y → ℝ} (hf : Summable (fun y => f y ^ 2)) :
    Summable (fun x => action K f x ^ 2) ∧
      (∑' x, action K f x ^ 2) ≤ R * C * ∑' y, f y ^ 2 := by
  obtain ⟨hs, hsum⟩ := schur_column_sum hc hf
  have hrow (x : X) : Summable (fun y => |K x y| * f y ^ 2) := hs.prod_factor x
  have hsq (x : X) := schur_row_sq hR hr hf x (hrow x)
  have hmajor : Summable (fun x => R * ∑' y, |K x y| * f y ^ 2) :=
    hs.prod.mul_left R
  have hout := hmajor.of_nonneg_of_le (fun _ => sq_nonneg _) hsq
  refine ⟨hout, (hout.tsum_le_tsum hsq hmajor).trans ?_⟩
  rw [tsum_mul_left, mul_assoc R C]
  exact mul_le_mul_of_nonneg_left hsum hR

end
end SigmaModel.PredSup
