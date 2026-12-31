module

public import KPZ.Defs.Sec09a.Crossing
public import KPZ.Proofs.Sec09a.LongFlat.SideForecast
import KPZ.Proofs.Sec09a.LongFlat.DyadicEntropy
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Run averages for neighbouring-cut information

The averaging operations used in Step 6 of the proof of Lemma 9.13, including Jensen's
inequality for the logarithmic entropy bound.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.LongFlat

/-- Average of nonnegative extended real values over a run. -/
@[expose] noncomputable def ennRunAverage (a n : ℕ) (f : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.Ico a (a + n), f k

theorem ennRunAverage_mono {a n : ℕ} {f g : ℕ → ℝ≥0∞}
    (h : ∀ k ∈ Finset.Ico a (a + n), f k ≤ g k) :
    ennRunAverage a n f ≤ ennRunAverage a n g :=
  by
  unfold ennRunAverage
  gcongr
  exact h k ‹_›

theorem ennRunAverage_add {a n : ℕ} (f g : ℕ → ℝ≥0∞) :
    ennRunAverage a n (fun k => f k + g k) = ennRunAverage a n f + ennRunAverage a n g := by
  simp only [ennRunAverage, Finset.sum_add_distrib, mul_add]

private theorem ennRunAverage_ofReal {a n : ℕ} (hn : 0 < n) {f : ℕ → ℝ}
    (hf : ∀ k ∈ Finset.Ico a (a + n), 0 ≤ f k) :
    ennRunAverage a n (fun k => ENNReal.ofReal (f k)) = ENNReal.ofReal (runAverage a n f) := by
  rw [runAverage, ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
    ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg hf, ennRunAverage]

theorem ennRunAverage_toReal {a n : ℕ} (hn : 0 < n) {f : ℕ → ℝ≥0∞}
    (hf : ∀ k ∈ Finset.Ico a (a + n), f k ≠ ⊤) :
    ennRunAverage a n f = ENNReal.ofReal (runAverage a n fun k => (f k).toReal) := by
  rw [← ennRunAverage_ofReal hn (fun _ _ => ENNReal.toReal_nonneg)]
  unfold ennRunAverage
  congr 1
  exact Finset.sum_congr rfl fun k hk => (ENNReal.ofReal_toReal (hf k hk)).symm

theorem ennRunAverage_shift (a n u : ℕ) (f : ℕ → ℝ≥0∞) :
    ennRunAverage a n (fun k => f (k + u)) = ennRunAverage (a + u) n f := by
  unfold ennRunAverage
  congr 1
  apply Finset.sum_bij' (fun k _ => k + u) (fun k _ => k - u)
  · intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  · intro k _
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    omega
  · intros
    rfl

theorem ennRunAverage_shift_sub {a : ℕ} (n u : ℕ) (hu : u ≤ a) (f : ℕ → ℝ≥0∞) :
    ennRunAverage a n (fun k => f (k - u)) = ennRunAverage (a - u) n f := by
  calc
    _ = ennRunAverage (a - u + u) n (fun k => f (k - u)) := by rw [Nat.sub_add_cancel hu]
    _ = _ := by rw [← ennRunAverage_shift]; simp only [Nat.add_sub_cancel]

private theorem runAverage_log_bound {a n : ℕ} (hn : 0 < n) {x : ℕ → ℝ} {M : ℝ}
    (hx : ∀ k ∈ Finset.Ico a (a + n), 0 ≤ x k) (hM : runAverage a n x ≤ M) {u : ℝ} (hu : 0 ≤ u) :
    runAverage a n (fun k => Real.log (5 + u * x k)) ≤ Real.log (5 + u * M) := by
  let R := Finset.Ico a (a + n)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsum : ∑ _k ∈ R, (n : ℝ)⁻¹ = 1 := by
    simp only [R, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.add_sub_cancel_left, mul_inv_cancel₀ hn']
  have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := R) (w := fun _ => (n : ℝ)⁻¹) (p := fun k => 5 + u * x k)
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) hsum
    (fun k hk => show 0 < 5 + u * x k by have := mul_nonneg hu (hx k hk); linarith)
  have hleft : (∑ k ∈ R, (n : ℝ)⁻¹ * Real.log (5 + u * x k)) =
      runAverage a n (fun k => Real.log (5 + u * x k)) := by
    rw [runAverage, Finset.mul_sum]
  have hright : (∑ k ∈ R, (n : ℝ)⁻¹ * (5 + u * x k)) = 5 + u * runAverage a n x := by
    simp only [mul_add, Finset.sum_add_distrib, runAverage, Finset.mul_sum]
    rw [← Finset.sum_mul, hsum, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [smul_eq_mul] at hJ
  rw [hleft, hright] at hJ
  have hxavg : 0 ≤ runAverage a n x := by
    rw [← runAverage_const (a := a) hn 0]
    exact runAverage_mono_on hx
  exact hJ.trans (Real.log_le_log (by linarith only [mul_nonneg hu hxavg]) (by gcongr))

/-- The averaged entropy of the displacement of square indices, using the mean squared
displacement on the same run. -/
theorem runDisplacementEntropy :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (Q : Measure (Ω × Path)) [IsProbabilityMeasure Q]
      (a n u : ℕ) (i : ℤ), 0 < n →
    (∀ k ∈ Finset.Ico a (a + n),
      Integrable (fun p : Ω × Path => ‖p.2 ((k + u : ℕ) : ℝ) - p.2 k‖ ^ 2) Q) →
    ∀ M : ℝ, runAverage a n (fun k => ∫ p : Ω × Path, ‖p.2 ((k + u : ℕ) : ℝ) - p.2 k‖ ^ 2 ∂Q) ≤ M →
    ∀ forward : Bool,
    ennRunAverage a n (fun k => discreteEntropy Q (fun p =>
      if forward then squareIndex i (p.2 ((k + u : ℕ) : ℝ)) - squareIndex i (p.2 k)
      else squareIndex i (p.2 k) - squareIndex i (p.2 ((k + u : ℕ) : ℝ)))) ≤
        ENNReal.ofReal (C + Real.log (5 + 2 * ((4 : ℝ) ^ i)⁻¹ * M)) := by
  obtain ⟨C, hC, h⟩ := entropySquareIndexDiff
  refine ⟨C, hC, ?_⟩
  intro Ω _ Q _ a n u i hn hint M hM forward
  let x (k : ℕ) := ∫ p : Ω × Path, ‖p.2 ((k + u : ℕ) : ℝ) - p.2 k‖ ^ 2 ∂Q
  let c := 2 * ((4 : ℝ) ^ i)⁻¹
  have hc : 0 ≤ c := by positivity
  have hx (k : ℕ) : 0 ≤ x k := integral_nonneg fun _ => sq_nonneg _
  have hev (s : ℝ) : Measurable (fun p : Ω × Path => p.2 s) :=
    (ContinuousMap.measurable_eval s).comp measurable_snd
  refine (ennRunAverage_mono (g := fun k => ENNReal.ofReal (C + Real.log (5 + c * x k)))
    ?_).trans ?_
  · intro k hk
    cases forward
    · have hnorm (p : Ω × Path) :
          ‖p.2 (k : ℝ) - p.2 ((k + u : ℕ) : ℝ)‖ = ‖p.2 ((k + u : ℕ) : ℝ) - p.2 (k : ℝ)‖ :=
        norm_sub_rev _ _
      simpa only [Bool.false_eq_true, ↓reduceIte, c, x, hnorm] using
        h (Ω × Path) Q (fun p => p.2 k) (fun p => p.2 ((k + u : ℕ) : ℝ))
          (hev _) (hev _) (by simpa only [hnorm] using hint k hk) i
    · exact h (Ω × Path) Q _ _ (hev _) (hev _) (hint k hk) i
  ·
    rw [ennRunAverage_ofReal hn (fun k _ => add_nonneg hC.le (Real.log_nonneg
        (by linarith only [mul_nonneg hc (hx k)]))), runAverage_add, runAverage_const hn]
    exact ENNReal.ofReal_le_ofReal (add_le_add le_rfl (runAverage_log_bound hn (fun k _ => hx k) hM hc))

end KPZ.LongFlat
