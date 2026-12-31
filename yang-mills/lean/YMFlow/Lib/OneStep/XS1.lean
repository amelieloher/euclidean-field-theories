module

public import YMFlow.M1.Defs.Derivs
public import YMFlow.Lib.Series.Series01
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Order.Interval.Finset.Nat

/-!
# YMFlow.Lib.OneStep.XS1

Library subject `OneStep`: two arguments that the proofs M1 Data and M2 Remainder both wrote out, for their own
(different) hypotheses, stated here for what they use. Sources (the same text in both):

- `YMFlow.M1.Proofs.Data` (`Cover.lean`: the proof of `CoverTerms.tsum_le`; `ESum.lean`: the last calculation of `E_sum_le`)
- `YMFlow.M2.Proofs.Remainder` (`Cover.lean`, `ESum.lean`: the same, for `CmProp N 6` and `s ≤ 2`)
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.Lib.OneStep

open YMFlow

variable {N : ℕ}

/-- The sum over the tuples `(e_2, …, e_{j+1})` and the terms of the largest derivatives of the terms at
`(e₁, e_2, …, e_{j+1})`, with a weight `w` which is at most `Wt i` on the tuples in the support of the
term `i`, when the derivatives of the term `i` are at most `P i` on its support and vanish off it: the supports
contribute `|T_i|^j`. -/
theorem tsum_dirDerivSup_le {R : Type} [CommRing R] [DecidableEq R] {d : Decomp R N} {T : d.ι → Finset (Link R)} {j : ℕ}
    (A : Field R (Lie N)) (e₁ : Link R) (P : d.ι → ℝ≥0∞)
    (hb : ∀ i (es : Fin (j + 1) → Link R), dirDerivSup (d.term i) A es ≤ if ∀ l, es l ∈ T i then P i else 0)
    (w : (Fin j → Link R) → ℝ≥0∞) (Wt : d.ι → ℝ≥0∞) (Q : d.ι → Prop)
    [DecidablePred Q] (hw : ∀ i es, e₁ ∈ T i → (∀ l, es l ∈ T i) → w es ≤ Wt i) :
    ∑' es : Fin j → Link R, w es * ∑' i, (if Q i then
        dirDerivSup (d.term i) A (Fin.cons e₁ es : Fin (j + 1) → Link R) else 0) ≤
      ∑' i, if (Q i ∧ e₁ ∈ T i) then ((T i).card : ℝ≥0∞) ^ j * (Wt i * P i) else 0 := by
  classical
  have key := Lib.Series.tsum_tuple_le (fun i => T i) e₁ j (fun i => if Q i then Wt i * P i else 0)
    (fun i es => w es * (if Q i then
        dirDerivSup (d.term i) A (Fin.cons e₁ es : Fin (j + 1) → Link R) else 0)) (by
      intro i es
      by_cases hQ : Q i
      · simp only [if_pos hQ]
        have hb := hb i (Fin.cons e₁ es : Fin (j + 1) → Link R)
        have hiff : (∀ l, (Fin.cons e₁ es : Fin (j + 1) → Link R) l ∈ T i) ↔
            (e₁ ∈ T i ∧ ∀ l, es l ∈ T i) := by
          rw [Fin.forall_fin_succ]
          simp
        by_cases hc : e₁ ∈ T i ∧ ∀ l, es l ∈ T i
        · rw [if_pos hc]
          rw [if_pos (hiff.2 hc)] at hb
          exact mul_le_mul' (hw i es hc.1 hc.2) hb
        · rw [if_neg hc]
          rw [if_neg (fun h' => hc (hiff.1 h'))] at hb
          rw [le_zero_iff.1 hb, mul_zero]
      · simp [hQ])
  have e1 : ∑' es : Fin j → Link R, w es * ∑' i, (if Q i then
        dirDerivSup (d.term i) A (Fin.cons e₁ es : Fin (j + 1) → Link R) else 0) =
      ∑' es : Fin j → Link R, ∑' i, w es * (if Q i then
        dirDerivSup (d.term i) A (Fin.cons e₁ es : Fin (j + 1) → Link R) else 0) := by
    refine tsum_congr fun es => ?_
    rw [ENNReal.tsum_mul_left]
  rw [e1]
  refine key.trans (le_of_eq (tsum_congr fun i => ?_))
  by_cases hQ : Q i <;> by_cases he : e₁ ∈ T i <;> simp [hQ, he]

end YMFlow.Lib.OneStep
