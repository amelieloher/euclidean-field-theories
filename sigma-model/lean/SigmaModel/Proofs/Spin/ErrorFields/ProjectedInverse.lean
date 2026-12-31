module

public import SigmaModel.Proofs.Spin.ErrorFields.Inverse
public import SigmaModel.Proofs.Spin.Grouped.Lp

/-!
# Lp majorants for the projected inverse (L3584–L3591)
-/

public section

namespace SigmaModel.SpinErrorFieldsBounds

open MeasureTheory SpinPredictionBounds SpinGrouped
open scoped ENNReal NNReal

/-- A weighted affine envelope of random Gaussian input and mean coordinates. -/
theorem affine_majorant_lp {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ≥0} (hp : 1 ≤ p)
    (z m : Ω → I → ℝ) (b s A T : I → ℝ) (d : ℝ)
    (hb : ∀ i, 0 ≤ b i) (hs : ∀ i, 0 ≤ s i)
    (hA : ∀ i, 0 ≤ A i) (hT : ∀ i, 0 ≤ T i) (hd : 0 ≤ d)
    (hz : ∀ i, SpinLpLe μ p (fun q => z q i) (A i))
    (hm : ∀ i, SpinLpLe μ p (fun q => m q i) (T i)) :
    SpinLpLe μ p (fun q => d + ∑ i, b i * (|z q i| + 2*|m q i| + s i))
      (d + ∑ i, b i * (A i + 2*T i + s i)) := by
  have hconst (c : ℝ) (hc : 0 ≤ c) : SpinLpLe μ p (fun _ => c) c :=
    lp_bound stronglyMeasurable_const hc hp (fun _ => by simp [Real.norm_of_nonneg hc])
  have hsum (i : I) : SpinLpLe μ p
      (fun q => |z q i| + 2*|m q i| + s i) (A i + 2*T i + s i) := by
    have hza := lp_norm (hz i)
    have hma := lp_scale (by norm_num : 0 ≤ (2:ℝ)) (lp_norm (hm i))
    have h := lp_sub_triangle hp (hA i) (mul_nonneg (by norm_num) (hT i)) hza hma
    have hg := lp_sub_triangle hp (add_nonneg (hA i) (mul_nonneg (by norm_num) (hT i)))
      (hs i) h (hconst _ (hs i))
    exact hg
  have h := lp_finsetSum (s := Finset.univ) hp
    (fun i _ => mul_nonneg (hb i)
      (add_nonneg (add_nonneg (hA i) (mul_nonneg (by norm_num) (hT i))) (hs i)))
    (fun i _ => lp_scale (hb i) (hsum i))
  have H := lp_sub_triangle hp hd (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hb i) (add_nonneg (add_nonneg (hA i) (mul_nonneg (by norm_num) (hT i))) (hs i)))
    (hconst d hd) h
  exact H

end SigmaModel.SpinErrorFieldsBounds

