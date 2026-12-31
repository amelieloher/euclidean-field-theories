module

public import KPZ.Proofs.Sec05.Interval.Cancellation
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# A drift bound common to every test

The right side of Step 4 of the proof of Proposition 5.15 bounds every coefficient of
the remainder.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Interval

/-- The sum of the absolute values of the exponential coefficients. -/
@[expose] public noncomputable def coefficientWeight (k : ℕ) (y : ℝ) : ℝ≥0∞ :=
  ∑ a ∈ Finset.range (k+1), ‖coefficient a y‖ₑ

public theorem measurable_coefficientWeight (k : ℕ) : Measurable (coefficientWeight k) :=
  Finset.measurable_sum _ fun a _ => ((coefficient_smooth a).continuous.measurable).enorm

public theorem drift_bound {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} {ξ : NoiseSpace l → Ω → ℝ} {s T : ℝ} {D : ℕ → ℝ}
    {n : ℕ} {f : (Fin n → Plane) → ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hD : ∀ j, 0 < D j)
    {h : Height} {t : ℝ} {ω : Ω} {i c k : ℕ} (hck : c ≤ k) {B K : ℕ → ℝ}
    (hF : ∀ j ≤ i, ∀ b, Measurable (trialTest η d v l s D f j (T-t) b))
    (hB : ∀ j ≤ i, ∀ b X, |trialTest η d v l s D f j (T-t) b X| ≤ B j)
    (hK : ∀ j < i, 0 < K j)
    (hstar : ∀ j < i, ∀ b, let g := trialTest η d v l s D f j (T-t) b
      ContDiff ℝ 1 g ∧ IsPeriodicTest l g ∧ starNorm l g ≤ ENNReal.ofReal (K j))
    (hm : IsProbabilityMeasure (maximiser (s+T-t) (flow η d v ξ 0 t h ω) 0)) :
    let y := valueAlong η d v ξ (s+T) t h 0 ω
    let m := maximiser (s+T-t) (flow η d v ξ 0 t h ω) 0
    ‖∑ j ∈ Finset.range (i+1), ∑ a ∈ Finset.range (c+1),
        trialDrift η d v l ξ s T D h f j a (c-a) t ω‖ₑ ≤
      coefficientWeight k y *
        (ENNReal.ofReal (Trial.insertionConstant (n+2*i)) *
          ENNReal.ofReal (B i * pairing η d v l m m) +
          ∑ j ∈ Finset.range i, ENNReal.ofReal (Trial.insertionConstant (n+2*j)) *
            (ENNReal.ofReal (K j) * comparisonDefect η d v l (D j) (n+2*j) m)) := by
  dsimp only
  rw [trial_drift_cancel hd hv hdl hlt hD hF hB hm]
  let m := maximiser (s+T-t) (flow η d v ξ 0 t h ω) 0
  let y := valueAlong η d v ξ (s+T) t h 0 ω
  let E := ENNReal.ofReal (Trial.insertionConstant (n+2*i)) *
    ENNReal.ofReal (B i * pairing η d v l m m)
  let A (j : ℕ) := ENNReal.ofReal (Trial.insertionConstant (n+2*j)) *
    (ENNReal.ofReal (K j) * comparisonDefect η d v l (D j) (n+2*j) m)
  let g := fun j => trialTest η d v l s D f j (T-t)
  let U (b : ℕ) := ∫ X, insertion (torusPotential η d v l) (g i) b X ∂Measure.pi (fun _ => m)
  let V (j b : ℕ) := ∫ X, (insertion (torusPotential η d v l) (g j) b X -
    insertion (periodize l (referenceMultiplier η d v (D j))) (g j) b X) ∂Measure.pi (fun _ => m)
  change ‖∑ a ∈ Finset.range (c+1), coefficient a y *
    (U (c-a) + ∑ j ∈ Finset.range i, V j (c-a))‖ₑ ≤ coefficientWeight k y *
      (E + ∑ j ∈ Finset.range i, A j)
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hU (b : ℕ) : ‖U b‖ₑ ≤ E :=
    energy_insertion m hd hv hl hdl (hF i le_rfl) (hB i le_rfl) b
  have hV (j : ℕ) (hj : j < i) (b : ℕ) : ‖V j b‖ₑ ≤ A j :=
    comparison_insertion m hd hv hl hdl hlt (hD j) (fun b => (hstar j hj b).1)
      (fun b => (hstar j hj b).2.1) (hK j hj) (hB j hj.le) (fun b => (hstar j hj b).2.2) b
  refine (enorm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ Finset.range (c+1), ‖coefficient a y‖ₑ * (E + ∑ j ∈ Finset.range i, A j) := by
      apply Finset.sum_le_sum
      intro a _
      rw [enorm_mul]
      exact mul_le_mul_right ((enorm_add_le _ _).trans (add_le_add (hU _)
        ((enorm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => hV j (Finset.mem_range.mp hj) _)))) _
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_left (Finset.sum_le_sum_of_subset
        (Finset.range_subset_range.mpr (Nat.succ_le_succ hck))) _

end KPZ.Interval
