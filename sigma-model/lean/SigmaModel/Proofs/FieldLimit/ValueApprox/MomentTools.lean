module

public import SigmaModel.Proofs.Cost.AngleTensor.Lp

/-! General moment summation lemmas for FieldValueApprox, L7947–L7952. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.FieldValueProof

/-- Sum successive Lp differences by enumerating backwards from the terminal index. -/
theorem level_telescope {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) (k : ℕ) (F : ℕ → Ω → E)
    (d : ℕ → ℝ≥0∞)
    (hd : ∀ v < k, eLpNorm (F (k - (v + 1)) - F (k - v)) p μ ≤ d v) :
    eLpNorm (F 0 - F k) p μ ≤ ∑ v ∈ Finset.range k, d v := by
  have h (l : ℕ) (hl : l ≤ k) :
      eLpNorm (F (k - l) - F k) p μ ≤ ∑ v ∈ Finset.range l, d v := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ]
      calc
        _ = eLpNorm ((F (k - l) - F k) + (F (k - (l + 1)) - F (k - l))) p μ := by
          congr 1
          abel
        _ ≤ _ := (eLpNorm_add_le hp).trans (add_le_add (ih (by omega)) (hd l (by omega)))
  simpa using h k le_rfl

/-- Finite-support weighted sums preserve a uniform moment estimate with the absolute mass. -/
theorem finite_weighted_moment {Ω E I : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {p : ℝ≥0} (hp : 1 ≤ p)
    (w : I → ℝ) (hw : (Function.support w).Finite) (F : I → Ω → E)
    {D : ℝ} (hD : 0 ≤ D) (hF : ∀ i, SpinLpLe μ p (F i) D) :
    SpinLpLe μ p (fun q => ∑' i, w i • F i q) (D * ∑' i, |w i|) := by
  classical
  let s := hw.toFinset
  have hb := SpinLpLe.sum hp s (fun i => w i • F i) (fun i => |w i| * D)
    (fun i _ => (hF i).smul (w i)) (fun i _ => mul_nonneg (abs_nonneg _) hD)
  have he (q : Ω) : (∑' i, w i • F i q) = ∑ i ∈ s, w i • F i q := by
    apply tsum_eq_sum
    intro i hi
    have hwi : w i = 0 := by simpa [s, Function.mem_support] using hi
    simp [hwi]
  have hmass : (∑' i, |w i|) = ∑ i ∈ s, |w i| := by
    apply tsum_eq_sum
    intro i hi
    have hwi : w i = 0 := by simpa [s, Function.mem_support] using hi
    simp [hwi]
  convert hb using 1
  · funext q
    simpa using he q
  · rw [hmass, ← Finset.sum_mul, mul_comm]

end SigmaModel.FieldValueProof
