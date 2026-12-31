module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The smooth majorant of P2:L1754 and the jet bounds of its reciprocal
-/

public section

open Set

namespace SigmaModel.CompactSelectorNormalization

/-- A smooth function above `max t (mmin / 2)` which is the identity above `mmin`. -/
theorem exists_majorant (mmin : ℝ) (h : 0 < mmin) :
    ∃ M : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) M ∧ (∀ t, max t (mmin / 2) ≤ M t) ∧
      ∀ t, mmin ≤ t → M t = t := by
  have hhalf : 0 < mmin / 2 := half_pos h
  let σ : ℝ → ℝ := fun t => Real.smoothTransition ((t - mmin / 2) / (mmin / 2))
  have heq : ∀ t, mmin ≤ t → mmin + σ t * (t - mmin) = t := by
    intro t ht
    have h1 : σ t = 1 := Real.smoothTransition.one_of_one_le <| by
      rw [one_le_div hhalf]
      linarith
    rw [h1]
    ring
  refine ⟨fun t => mmin + σ t * (t - mmin), ?_, fun t => ?_, heq⟩
  · have hσ : ContDiff ℝ (⊤ : ℕ∞) σ :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    exact contDiff_const.add (hσ.mul (contDiff_id.sub contDiff_const))
  change max t (mmin / 2) ≤ mmin + σ t * (t - mmin)
  rcases le_or_gt mmin t with ht | ht
  · rw [heq t ht]
    exact max_le le_rfl (by linarith)
  have h0 : 0 ≤ σ t := Real.smoothTransition.nonneg _
  have h1 : σ t ≤ 1 := Real.smoothTransition.le_one _
  refine max_le ?_ ?_
  · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr ht.le)]
  rcases le_or_gt t (mmin / 2) with ht' | ht'
  · have hz : σ t = 0 := Real.smoothTransition.zero_of_nonpos <|
      div_nonpos_of_nonpos_of_nonneg (by linarith) hhalf.le
    rw [hz]
    linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr ht.le)]

/-- The jets of a smooth function up to a given order are bounded on a compact interval. -/
theorem exists_jet_bound_Icc {R : ℝ → ℝ} (hR : ContDiff ℝ (⊤ : ℕ∞) R) (a b : ℝ) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i ≤ m, ∀ t ∈ Icc a b, ‖iteratedFDeriv ℝ i R t‖ ≤ K := by
  have h : ∀ i : ℕ, ∃ K : ℝ, ∀ t ∈ Icc a b, ‖iteratedFDeriv ℝ i R t‖ ≤ K := fun i =>
    isCompact_Icc.exists_bound_of_continuousOn
      (hR.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).continuousOn
  choose K hK using h
  refine ⟨∑ i ∈ Finset.range (m + 1), |K i|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun i hi t ht => ?_⟩
  exact ((hK i t ht).trans (le_abs_self _)).trans <|
    Finset.single_le_sum (f := fun j => |K j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

end SigmaModel.CompactSelectorNormalization
