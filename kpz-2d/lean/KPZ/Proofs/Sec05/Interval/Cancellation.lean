module

public import KPZ.Proofs.Sec05.Interval.Value
public import KPZ.Proofs.Sec05.Interval.Spatial
import KPZ.Proofs.Sec05.Interval.Coefficients
import KPZ.Proofs.Sec05.Trial.Multiplier
import KPZ.Proofs.Sec08.MomentKernels.Potential

/-!
# Cancellation of consecutive trial drifts

Only the differences of multipliers and the terminal insertion survive in
Step 2 of the proof of Proposition 5.15.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Interval

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} {ξ : NoiseSpace l → Ω → ℝ}
variable {s T : ℝ} {D : ℕ → ℝ} {n : ℕ} {f : (Fin n → Plane) → ℝ}

private theorem sum_consecutive (A B : ℕ → ℝ) (i : ℕ) (hB : B 0 = 0) :
    (∑ j ∈ Finset.range (i+1), (A j-B j)) = A i + ∑ j ∈ Finset.range i, (A j-B (j+1)) := by
  simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_range_succ (f := A), Finset.sum_range_succ' (f := B), hB, add_zero]
  ring

/-- The drift after cancelling the truncated insertion against the next source. -/
public theorem trial_drift_cancel
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hD : ∀ j, 0 < D j) {h : Height} {t : ℝ} {ω : Ω}
    {i c : ℕ} {B : ℕ → ℝ}
    (hF : ∀ j ≤ i, ∀ b, Measurable (trialTest η d v l s D f j (T-t) b))
    (hB : ∀ j ≤ i, ∀ b X, |trialTest η d v l s D f j (T-t) b X| ≤ B j)
    (hm : IsProbabilityMeasure (maximiser (s+T-t) (flow η d v ξ 0 t h ω) 0)) :
    let y := valueAlong η d v ξ (s+T) t h 0 ω
    let m := maximiser (s+T-t) (flow η d v ξ 0 t h ω) 0
    let F := fun j => trialTest η d v l s D f j (T-t)
    let W := torusPotential η d v l
    let V := fun j => periodize l (referenceMultiplier η d v (D j))
    (∑ j ∈ Finset.range (i+1), ∑ a ∈ Finset.range (c+1), trialDrift η d v l ξ s T D h f j a (c-a) t ω) =
      ∑ a ∈ Finset.range (c+1), coefficient a y *
        ((∫ X, insertion W (F i) (c-a) X ∂Measure.pi (fun _ => m)) +
          ∑ j ∈ Finset.range i,
            ∫ X, (insertion W (F j) (c-a) X - insertion (V j) (F j) (c-a) X)
              ∂Measure.pi (fun _ => m)) := by
  dsimp only
  let y := valueAlong η d v ξ (s+T) t h 0 ω
  let m := maximiser (s+T-t) (flow η d v ξ 0 t h ω) 0
  let F := fun j => trialTest η d v l s D f j (T-t)
  let W := torusPotential η d v l
  let V := fun j => periodize l (referenceMultiplier η d v (D j))
  let I (j b : ℕ) := ∫ X, insertion W (F j) b X ∂Measure.pi (fun _ => m)
  let J (j b : ℕ) := ∫ X, trialSource η d v l s D f j (T-t) b X ∂Measure.pi (fun _ => m)
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hw : Measurable W := (moments_continuous_periodized_pairPotential η hd hl).measurable
  have hwb (x : Plane) : |W x| ≤ v * rescale d η.autocorr 0 := by
    obtain ⟨hp, ht⟩ := moments_periodized_pairPotential_bounds η hd hv hl hdl x
    exact (abs_of_nonneg hp).trans_le ht
  have hsum (j : ℕ) (hj : j ≤ i) :
      (∑ a ∈ Finset.range (c+1), trialDrift η d v l ξ s T D h f j a (c-a) t ω) =
        ∑ a ∈ Finset.range (c+1), coefficient a y * (I j (c-a) - J j (c-a)) := by
    let Q (a : ℕ) := insertionJet W (fun X => coefficient a y * F j (c-a) X)
      (fun X => deriv (coefficient a) y * F j (c-a) X)
      (fun X => iteratedDeriv 2 (coefficient a) y * F j (c-a) X)
    have hQ (a : ℕ) : Integrable (Q a) (Measure.pi fun _ => m) :=
      integrable_insertionJet m hw hwb (hF j hj _) (hB j hj _) _ _ _
    have hI (a : ℕ) :
        Integrable (fun X => coefficient a y * insertion W (F j) (c-a) X)
            (Measure.pi fun _ => m) :=
      (integrable_insertion m hw hwb (hF j hj) (hB j hj) _).const_mul _
    have hwgt : (∑ a ∈ Finset.range (c+1), ∫ X, Q a X ∂Measure.pi (fun _ => m)) =
        ∑ a ∈ Finset.range (c+1), coefficient a y * I j (c-a) := by
      rw [← integral_finsetSum _ (fun a _ => hQ a)]
      simp_rw [Q, weighted_insertion]
      rw [integral_finsetSum _ (fun a _ => hI a)]
      simp only [I, integral_const_mul]
    change (∑ a ∈ Finset.range (c+1),
      (-(coefficient a y * J j (c-a)) + ∫ X, Q a X ∂Measure.pi (fun _ => m))) = _
    simp only [Finset.sum_add_distrib, hwgt, mul_sub, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  calc
    _ = ∑ j ∈ Finset.range (i+1), ∑ a ∈ Finset.range (c+1),
          coefficient a y * (I j (c-a) - J j (c-a)) :=
      Finset.sum_congr rfl fun j hj => hsum j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.mul_sum, sum_consecutive _ _ i (by simp [J, trialSource])]
      congr 2
      apply Finset.sum_congr rfl
      intro j hj
      have hji := (Finset.mem_range.mp hj).le
      obtain ⟨L, hL⟩ := Trial.bounded_multiplier (v := v) η hd (hD j) hl hlt
      have hmV : Measurable (V j) := (Trial.continuous_multiplier η hd (hD j) hl hlt).measurable
      exact (integral_sub (integrable_insertion m hw hwb (hF j hji) (hB j hji) _)
        (integrable_insertion m hmV hL (hF j hji) (hB j hji) _)).symm

end KPZ.Interval
