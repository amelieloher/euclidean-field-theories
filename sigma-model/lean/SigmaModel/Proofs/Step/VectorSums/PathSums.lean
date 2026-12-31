module

public import SigmaModel.Proofs.Obs.Fold.KernelAlgebra

/-! Absolute sums along finite kernel paths (L1962). -/

public section

namespace SigmaModel.ObsFold

/-- An absolute kernel bound gives a uniform entry bound. -/
theorem AbsBound.abs_le {A B : Type} {K : A → B → ℝ} (hK : AbsBound K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ a b, |K a b| ≤ R := by
  obtain ⟨R, C, hR, hC, h⟩ := hK
  refine ⟨R, hR, fun a b => ?_⟩
  have hr : Summable (fun i => |K a i|) ∧ (∑' i, |K a i|) ≤ R := by
    simpa only [zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs] using h.1 a
  exact (hr.1.le_tsum b (fun _ _ => abs_nonneg _)).trans hr.2

/-- Prepending an absolutely bounded kernel to a uniformly summable nonnegative family
preserves uniform absolute summability on the product of the two path index sets. -/
theorem AbsBound.extendPath {A B C : Type} {K : A → B → ℝ} {f : B → C → ℝ}
    {N : ℝ} (hK : AbsBound K) (hf0 : ∀ b c, 0 ≤ f b c)
    (hf : ∀ b, Summable (f b) ∧ (∑' c, f b c) ≤ N) :
    ∃ M, ∀ a, Summable (fun p : B × C => |K a p.1| * f p.1 p.2) ∧
      (∑' p : B × C, |K a p.1| * f p.1 p.2) ≤ M := by
  obtain ⟨R, S, hR, hS, h⟩ := hK
  refine ⟨R * max N 0, fun a => ?_⟩
  have hr : Summable (fun i => |K a i|) ∧ (∑' i, |K a i|) ≤ R := by
    simpa only [zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs] using h.1 a
  have hs : Summable (fun b => |K a b| * ∑' c, f b c) :=
    (hr.1.mul_right (max N 0)).of_nonneg_of_le
      (fun b => mul_nonneg (abs_nonneg _) (tsum_nonneg (hf0 b)))
      (fun b => mul_le_mul_of_nonneg_left ((hf b).2.trans (le_max_left _ _)) (abs_nonneg _))
  let g : B × C → ℝ := fun p => |K a p.1| * f p.1 p.2
  have hg : 0 ≤ g := fun p => mul_nonneg (abs_nonneg _) (hf0 p.1 p.2)
  have hinner (b : B) : Summable (fun c => g (b, c)) := (hf b).1.mul_left (|K a b|)
  have houter : Summable (fun b => ∑' c, g (b, c)) := by
    simpa only [g, tsum_mul_left] using hs
  have hp : Summable g := (summable_prod_of_nonneg hg).mpr ⟨hinner, houter⟩
  refine ⟨hp, ?_⟩
  change (∑' p, g p) ≤ _
  rw [hp.tsum_prod]
  simp only [g, tsum_mul_left]
  calc
    _ ≤ ∑' b, |K a b| * max N 0 := hs.tsum_le_tsum
      (fun b => mul_le_mul_of_nonneg_left ((hf b).2.trans (le_max_left _ _)) (abs_nonneg _))
      (hr.1.mul_right _)
    _ = (∑' b, |K a b|) * max N 0 := tsum_mul_right
    _ ≤ _ := mul_le_mul_of_nonneg_right hr.2 (le_max_right _ _)

/-- Absolute kernel rows are a uniformly summable nonnegative family. -/
theorem AbsBound.pathRows {A B : Type} {K : A → B → ℝ} (hK : AbsBound K) :
    ∃ R, ∀ a, Summable (fun b => |K a b|) ∧ (∑' b, |K a b|) ≤ R := by
  obtain ⟨R, S, hR, hS, h⟩ := hK
  exact ⟨R, by simpa only [zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs] using h.1⟩

end SigmaModel.ObsFold
