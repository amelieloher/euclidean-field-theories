module

public import SigmaModel.Proofs.Spin.Grouped.Lp

/-!
# Uniform finite telescopes
L5237–L5240. Choose the tests successively before the averaging period;
the Lp errors telescope on every later permitted period.
-/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory
open scoped ENNReal NNReal

/-- A finite sequence of local test replacements, each serving all periods,
serves all periods after telescoping. The index types may change with the level. -/
theorem uniform_telescope {P : Type*} {Ω : P → Type} [∀ t, MeasurableSpace (Ω t)]
    {E : Type} [NormedAddCommGroup E] (μ : ∀ t, Measure (Ω t))
    (p : ℝ≥0) (hp : 1 ≤ p) (A : ℕ → Type)
    (f : ∀ (i : ℕ), A i → ∀ t, Ω t → E) (m : ℕ)
    (e : ℕ → ℝ) (he : ∀ i < m, 0 ≤ e i)
    (hstep : ∀ i < m, ∀ a : A i, ∃ b : A (i+1), ∀ t,
      SpinLpLe (μ t) p (f i a t - f (i+1) b t) (e i))
    (a : A 0) :
    ∃ b : A m, ∀ t,
      SpinLpLe (μ t) p (f 0 a t - f m b t) (∑ i ∈ Finset.range m, e i) := by
  induction m with
  | zero =>
    refine ⟨a,fun _ => ?_⟩
    refine ⟨?_,by simp⟩
    rw [sub_self]
    exact stronglyMeasurable_const
  | succ m ih =>
    obtain ⟨b,hb⟩ := ih (fun i hi => he i (by omega)) (fun i hi => hstep i (by omega))
    obtain ⟨c,hc⟩ := hstep m (Nat.lt_succ_self _) b
    refine ⟨c,fun t => ?_⟩
    rw [Finset.sum_range_succ]
    have hh := SpinPredictionBounds.lp_sub_triangle hp
      (Finset.sum_nonneg fun i hi => he i (by have := Finset.mem_range.mp hi; omega))
      (he m (Nat.lt_succ_self _)) (hb t) (hc t)
    convert hh using 1
    ext q
    simp

end SigmaModel.MobRadialReduction
