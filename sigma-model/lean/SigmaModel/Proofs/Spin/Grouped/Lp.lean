module

public import SigmaModel.Proofs.Spin.Prediction.Telescope
public import SigmaModel.Proofs.Cost.AngleChord.WeightedDifference

/-! Finite weighted sums and majorants in the Lp estimates of L3593–L3602. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.SpinGrouped

variable {Ω E I : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {p : ℝ≥0}

theorem lp_mono {f : Ω → E} {g : Ω → ℝ} {C : ℝ}
    (hf : StronglyMeasurable f) (hg : SpinLpLe μ p g C)
    (h : ∀ q, ‖f q‖ ≤ g q) : SpinLpLe μ p f C :=
  ⟨hf, (eLpNorm_mono_real hf.aestronglyMeasurable h).trans hg.2⟩

theorem lp_bound [IsProbabilityMeasure μ] {f : Ω → E} {C : ℝ}
    (hf : StronglyMeasurable f) (hC : 0 ≤ C) (hp : 1 ≤ p) (h : ∀ q, ‖f q‖ ≤ C) :
    SpinLpLe μ p f C := by
  apply lp_mono hf (g := fun _ => C) ⟨stronglyMeasurable_const, ?_⟩ h
  rw [eLpNorm_const _ (by exact_mod_cast (ne_of_gt (zero_lt_one.trans_le hp)))
    (IsProbabilityMeasure.ne_zero μ)]
  simp [Real.enorm_of_nonneg hC]

theorem lp_finsetSum {s : Finset I} {f : I → Ω → E} {C : I → ℝ}
    (hp : 1 ≤ p) (hC : ∀ i ∈ s, 0 ≤ C i) (h : ∀ i ∈ s, SpinLpLe μ p (f i) (C i)) :
    SpinLpLe μ p (fun q => ∑ i ∈ s, f i q) (∑ i ∈ s, C i) := by
  classical
  have hm : StronglyMeasurable (∑ i ∈ s, f i) :=
    Finset.stronglyMeasurable_sum _ fun i hi => (h i hi).1
  have hm' : StronglyMeasurable (fun q => ∑ i ∈ s, f i q) := by
    convert hm using 1
    ext q
    simp only [Finset.sum_apply]
  refine ⟨hm', ?_⟩
  calc
    _ ≤ ∑ i ∈ s, eLpNorm (f i) (p : ℝ≥0∞) μ := by
      rw [show (fun q => ∑ i ∈ s, f i q) = ∑ i ∈ s, f i by ext q; simp]
      exact eLpNorm_sum_le (by exact_mod_cast hp)
    _ ≤ ∑ i ∈ s, ENNReal.ofReal (C i) := Finset.sum_le_sum fun i hi => (h i hi).2
    _ = _ := (ENNReal.ofReal_sum_of_nonneg hC).symm

theorem lp_norm {f : Ω → E} {C : ℝ} (h : SpinLpLe μ p f C) :
    SpinLpLe μ p (fun q => ‖f q‖) C :=
  ⟨h.1.norm, (eLpNorm_norm _ h.1.aestronglyMeasurable).le.trans h.2⟩

end SigmaModel.SpinGrouped
