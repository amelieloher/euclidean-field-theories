module

public import SigmaModel.Proofs.FieldLimit.Observed.SignedWeights

/-! Combine the three errors of L7981–L7985 in the weighted history norm. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.FieldObserved

private theorem weighted {Ω E ι : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] {μ : Measure Ω} {p : ℝ≥0} (hp : 1 ≤ p)
    (w : ι → ℝ) (f : ι → Ω → E) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ i, SpinLpLe μ p (f i) A) :
    SpinLpLe μ p (fun q => ∑ i, w i • f i q) (A * ∑ i, |w i|) := by
  have h := SpinLpLe.sum hp Finset.univ (fun i => w i • f i)
    (fun i => |w i| * A) (fun i _ => (hf i).smul _) (fun i _ => by positivity)
  convert h using 1
  · funext q
    simp
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Remove the radial correction and replace the descendant means by the smooth direction. -/
theorem combine {Ω E ι : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] {μ : Measure Ω} {p : ℝ≥0} (hp : 1 ≤ p)
    (w : ι → ℝ) (y x pred e : ι → Ω → E) (R : ι → Ω → ℝ)
    {a b d r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hlocal : ∀ i, SpinLpLe μ p (fun q => y i q - x i q) d)
    (hR : ∀ i, SpinLpLe μ p (R i) r)
    (he : ∀ i, StronglyMeasurable (e i)) (hnorm : ∀ i q, ‖e i q‖ = 1)
    (h : ∀ c : ι → ℝ, (∀ i, 0 ≤ c i) → (∑ i, c i) = 1 →
      SpinLpLe μ p (fun q => ∑ i, c i • (x i q - pred i q - R i q • e i q))
        (a * Real.sqrt (∑ i, c i ^ 2) + b)) :
    SpinLpLe μ p (fun q => (∑ i, w i • y i q) - ∑ i, w i • pred i q)
      (2 * a * Real.sqrt (∑ i, w i ^ 2) + (b + d + r) * ∑ i, |w i|) := by
  have hrad (i : ι) : SpinLpLe μ p (fun q => R i q • e i q) r := by
    refine ⟨(hR i).1.smul (he i), ?_⟩
    exact (eLpNorm_congr_norm_ae ((hR i).1.smul (he i)).aestronglyMeasurable
      (hR i).1.aestronglyMeasurable (.of_forall fun q => by simp [norm_smul, hnorm])).trans_le
        (hR i).2
  have h₁ := SpinLpLe.signed_average hp _ ha hb h w
  have h₂ := weighted hp w _ hd hlocal
  have h₃ := weighted hp w _ hr hrad
  have H := (h₁.add hp h₂ (by positivity) (by positivity)).add hp h₃
    (by positivity) (by positivity)
  convert H using 1
  · funext q
    simp only [Pi.add_apply, Finset.sum_sub_distrib, smul_sub]
    abel
  · ring

end SigmaModel.FieldObserved
