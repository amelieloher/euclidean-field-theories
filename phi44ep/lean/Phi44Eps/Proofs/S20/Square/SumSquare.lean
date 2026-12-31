module

public import Phi44Eps.Proofs.S20.Square.TimeSquare

/-!
# Fubini for a finite sum of squares

Paper `paper/phi44eps.tex`, line 9006. The mean of the sum over the sites of the squares of the time integrals is the integral over two times, if the second moments are bounded in the time.
-/

public section

open MeasureTheory Finset

namespace Phi44Eps.Proofs.LowerSquare

theorem sum_fubini {ι T Ω : Type} [Fintype ι] [MeasurableSpace T] [MeasurableSpace Ω] {μ : Measure T} {P : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure P]
    {a : ι → T × Ω → ℝ} (ha : ∀ y, Measurable (a y)) {S : Set T} (hS : ∀ᵐ t ∂μ, t ∈ S) {A : ι → ℝ}
    (hA : ∀ y, ∀ t ∈ S, Integrable (fun ω => a y (t, ω) ^ 2) P ∧ ∫ ω, a y (t, ω) ^ 2 ∂P ≤ A y) :
    Integrable (fun ω => ∑ y, (∫ t, a y (t, ω) ∂μ) ^ 2) P ∧
      Integrable (fun p : T × T => ∑ y, ∫ ω, a y (p.1, ω) * a y (p.2, ω) ∂P) (μ.prod μ) ∧
      ∫ ω, ∑ y, (∫ t, a y (t, ω) ∂μ) ^ 2 ∂P = ∫ p : T × T, ∑ y, ∫ ω, a y (p.1, ω) * a y (p.2, ω) ∂P ∂μ.prod μ := by
  have hsq (y : ι) : Integrable (fun p => a y p ^ 2) (μ.prod P) := by
    have hm : Measurable fun p : T × Ω => a y p ^ 2 := (ha y).pow_const 2
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨hS.mono fun t ht => (hA y t ht).1, (integrable_const (A y)).mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (hS.mono fun t ht => ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun ω => norm_nonneg _)]
    simp only [Real.norm_of_nonneg (sq_nonneg (a y _))]
    exact (hA y t ht).2
  have hf (y : ι) := fubini_sq (ha y) (hsq y)
  refine ⟨integrable_finsetSum _ fun y _ => (hf y).1, integrable_finsetSum _ fun y _ => (hf y).2.1, ?_⟩
  rw [integral_finsetSum _ fun y _ => (hf y).1, integral_finsetSum _ fun y _ => (hf y).2.1]
  exact sum_congr rfl fun y _ => (hf y).2.2

end Phi44Eps.Proofs.LowerSquare
