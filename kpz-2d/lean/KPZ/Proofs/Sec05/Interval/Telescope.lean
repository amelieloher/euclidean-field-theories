module

public import KPZ.Proofs.Sec05.Interval.Value
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Summing the weighted value identities

The terminal and initial evaluations of the sum in Step 2 of the proof of Proposition 5.15.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Interval

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ} {s T : ℝ} {D : ℕ → ℝ}
variable {n : ℕ} {f : (Fin n → Plane) → ℝ}

/-- The sum of the coefficient drifts is integrable and gives the tested error. -/
public theorem trial_error (hValue : ValueAlongFlow.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    [IsProbabilityMeasure P] (hξ : IsRegularWhiteNoise l ξ P)
    {h : Height} (hh : IsPeriodic l h) (hs : 0 < s) (hT : 0 ≤ T) (hT₁ : T ≤ 1)
    (hD : ∀ j, 0 < D j) (hf : f ∈ unitTests l n) {i : ℕ} {B : ℕ → ℝ}
    (hB : ∀ j, 0 ≤ B j) (hb : ∀ j ≤ i, ∀ b τ, τ ∈ Icc (0 : ℝ) 1 →
      ∀ X, |trialTest η d v l s D f j τ b X| ≤ B j) (c : ℕ) :
    let R := fun p : ℝ × Ω => ∑ j ∈ Finset.range (i+1), ∑ a ∈ Finset.range (c+1),
      trialDrift η d v l ξ s T D h f j a (c-a) p.1 p.2
    Integrable R ((volume.restrict (Icc 0 T)).prod P) ∧
      (∫ ω, coefficient c (valueAlong η d v ξ (s+T) T h 0 ω) *
        ∫ X, f X ∂Measure.pi (fun _ : Fin n => maximiser s (flow η d v ξ 0 T h ω) 0) ∂P) -
        trialIntegral η d v l s D T i c h f =
      ∫ p, R p ∂(volume.restrict (Icc 0 T)).prod P := by
  let ν := (volume.restrict (Icc 0 T)).prod P
  let R (j a : ℕ) (p : ℝ × Ω) := trialDrift η d v l ξ s T D h f j a (c-a) p.1 p.2
  let A (j a : ℕ) := coefficient a 0 * (∫ X, trialTest η d v l s D f j T (c-a) X
      ∂Measure.pi (fun _ : Fin (n+2*j) => maximiser (s+T) h 0))
  let E (j a : ℕ) (ω : Ω) := coefficient a (valueAlong η d v ξ (s+T) T h 0 ω) *
    ∫ X, trialTest η d v l s D f j 0 (c-a) X
      ∂Measure.pi (fun _ : Fin (n+2*j) => maximiser s (flow η d v ξ 0 T h ω) 0)
  have he (j a : ℕ) (hj : j ∈ Finset.range (i+1)) :
      Integrable (R j a) ν ∧ (∫ ω, E j a ω ∂P) = A j a + ∫ p, R j a p ∂ν :=
    (trial_value hValue hd hv hdl hlt hξ hh hs hT hT₁ hD hf hB hb j a (c-a)
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).2
  refine ⟨integrable_finsetSum _ (fun j hj => integrable_finsetSum _ fun a _ => (he j a hj).1), ?_⟩
  have hA (j : ℕ) :
      ∑ a ∈ Finset.range (c+1), A j a =
        ∫ X, trialTest η d v l s D f j T c X
          ∂Measure.pi (fun _ : Fin (n+2*j) => maximiser (s+T) h 0) := by
    rw [Finset.sum_eq_single 0]
    · simp [A, coefficient_zero]
    · intro a _ ha
      simp only [A, coefficient_zero, ite_eq_right ha, zero_mul]
    · simp
  have hE (j : ℕ) :
      (∑ a ∈ Finset.range (c+1), ∫ ω, E j a ω ∂P) =
        if j = 0 then
          ∫ ω, coefficient c (valueAlong η d v ξ (s+T) T h 0 ω) *
            ∫ X, f X ∂Measure.pi (fun _ : Fin n => maximiser s (flow η d v ξ 0 T h ω) 0) ∂P
        else 0 := by
    cases j with
    | zero =>
      simp only [ite_true]
      rw [Finset.sum_eq_single c]
      · simp only [E, trialTest_zero, Nat.sub_self, ite_true]
        rfl
      · intro a ha hac
        have hn : c-a ≠ 0 := by have := Finset.mem_range.mp ha; omega
        simp only [E, trialTest_zero, ite_eq_right hn, Pi.zero_apply, integral_zero, mul_zero]
      · simp
    | succ j =>
      simp only [Nat.succ_ne_zero, ite_false, E, trialTest_zero, Pi.zero_apply, integral_zero,
        mul_zero, Finset.sum_const_zero]
  have hsum : (∑ j ∈ Finset.range (i+1), ∑ a ∈ Finset.range (c+1), ∫ ω, E j a ω ∂P) =
      (∑ j ∈ Finset.range (i+1), ∑ a ∈ Finset.range (c+1), (A j a + ∫ p, R j a p ∂ν)) :=
    Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun a _ => (he j a hj).2
  simp only [Finset.sum_add_distrib, hA] at hsum
  simp only [hE, Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, ite_true] at hsum
  have hr (j : ℕ) (hj : j ∈ Finset.range (i+1)) :=
    integral_finsetSum (Finset.range (c+1)) (fun a _ => (he j a hj).1)
  have hhR : (∑ j ∈ Finset.range (i+1), ∑ a ∈ Finset.range (c+1), ∫ p, R j a p ∂ν) =
      ∫ p, ∑ j ∈ Finset.range (i+1), ∑ a ∈ Finset.range (c+1), R j a p ∂ν := by
    rw [integral_finsetSum _ (fun j hj => integrable_finsetSum _ fun a _ => (he j a hj).1)]
    exact Finset.sum_congr rfl fun j hj => (hr j hj).symm
  -- Use the finite-sum identity before subtracting the initial trial measure.
  change _ - _ = ∫ p, ∑ j ∈ Finset.range (i+1), ∑ a ∈ Finset.range (c+1), R j a p ∂ν
  rw [← hhR]
  exact (sub_eq_iff_eq_add).mpr (hsum.trans (add_comm _ _))

end KPZ.Interval
