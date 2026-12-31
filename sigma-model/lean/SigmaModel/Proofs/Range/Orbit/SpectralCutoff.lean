module

public import SigmaModel.Proofs.Bg.Oper.Heat.FormCalculus

/-!
# Bounded-calculus order on spectral support
The multiplier comparison for P2:L6576–6579 uses only the spectrum
seen by the given vector.
-/

public section

open MeasureTheory RCLike
open scoped NNReal InnerProductSpace

namespace SigmaModel.RangeOrbit

open Bg.Spectrum Bg.HeatCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}

/-- A bounded multiplier may be set to zero on a spectrally null measurable set. -/
theorem calculus_zero_on_set (hP : IsCalculus P) {s : Set ℝ≥0}
    [DecidablePred (· ∈ s)] (hs : MeasurableSet s)
    (f : E) (hf : P (fun r => if r ∈ s then 1 else 0) f = 0)
    {m : ℝ≥0 → ℂ} (hm : IsSymbol m) :
    IsSymbol (fun r => if r ∈ s then 0 else m r) ∧
      P (fun r => if r ∈ s then 0 else m r) f = P m f := by
  classical
  let p : ℝ≥0 → ℂ := fun r => if r ∈ s then 1 else 0
  let a : ℝ≥0 → ℂ := fun r => if r ∈ s then 0 else m r
  have hp : IsSymbol p := by
    refine ⟨Measurable.ite hs measurable_const measurable_const, 1, ?_⟩
    intro r
    simp only [p]
    split <;> simp
  obtain ⟨M, hM⟩ := hm.2
  have ha : IsSymbol a := by
    refine ⟨Measurable.ite hs measurable_const hm.1, max 0 M, ?_⟩
    intro r
    simp only [a]
    split
    · simp
    · exact (hM r).trans (le_max_right _ _)
  have he : (fun r => a r + m r * p r) = m := by
    funext r
    by_cases hr : r ∈ s <;> simp [a, p, hr]
  have hmul : P (fun r => m r * p r) f = 0 := by
    rw [hP.mul _ _ hm hp, mul_apply_eq_comp, show P p f = 0 from hf, map_zero]
  have hadd := congrArg (fun T : E →L[ℂ] E => T f)
    (hP.add _ _ ha (symbolMul hm hp))
  rw [he, add_apply, hmul, add_zero] at hadd
  exact ⟨ha, hadd.symm⟩

/-- Real multipliers are ordered in diagonal pairings if ordered off a null spectral set. -/
theorem calculusRealOrder_off_set (hP : IsCalculus P) {s : Set ℝ≥0}
    [DecidablePred (· ∈ s)] (hs : MeasurableSet s)
    (f : E) (hf : P (fun r => if r ∈ s then 1 else 0) f = 0)
    {m n : ℝ≥0 → ℝ} (hm : IsSymbol (fun r => (m r : ℂ)))
    (hn : IsSymbol (fun r => (n r : ℂ))) (hle : ∀ r ∉ s, m r ≤ n r) :
    re ⟪f, P (fun r => (m r : ℂ)) f⟫_ℂ ≤ re ⟪f, P (fun r => (n r : ℂ)) f⟫_ℂ := by
  obtain ⟨hm', heqm⟩ := calculus_zero_on_set hP hs f hf hm
  obtain ⟨hn', heqn⟩ := calculus_zero_on_set hP hs f hf hn
  have hcast (a : ℝ≥0 → ℝ) : (fun r => ((if r ∈ s then 0 else a r : ℝ) : ℂ)) =
      (fun r => if r ∈ s then 0 else (a r : ℂ)) := by
    funext r
    split <;> simp
  rw [← hcast] at hm' hn' heqm heqn
  rw [← heqm, ← heqn]
  exact calculusRealOrder hP hm' hn' (fun r => by
    by_cases hr : r ∈ s
    · simp [hr]
    · simpa [hr] using hle r hr) f

end SigmaModel.RangeOrbit
