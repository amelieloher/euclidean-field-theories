module

public import SigmaModel.Proofs.Cal.TestsLimit.Window

/-!
# Under `T₀` the posteriors may be replaced by the averages, for `CalTestsLimit` (P2:L5184–5189)

The polynomial of the posteriors of the appended output and the polynomial of the block averages
have close means under `T₀`, by Hölder's inequality with the uniform moments of the averages.
-/

public section

open MeasureTheory hiding average
open ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalTestsLimit

open Compact Stiff Cal

variable {r : Cal.Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs}
  {E : Reference D true} {i : Fin (s.J+1)} {t n : ℕ}

private theorem abs_coord_le' (v : Amb s.n) (a : Fin s.n) : |v a| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le v a

private theorem measurable_coord' (a : Fin s.n) : Measurable fun v : Amb s.n => v a :=
  (PiLp.continuous_apply 2 _ a).measurable

/-- Under `T₀` the mean of the polynomial of the posteriors is close to that of the polynomial of
the averages. -/
theorem abs_eval_posterior_average_le (hE : E.Valid r) (T : Measure (Run s true))
    [IsProbabilityMeasure T] (hT : T ≪ E.P)
    (levels : Fin t → Fin (s.J+1)) (site : ∀ h, s.LevelSite true (levels h)) (hn : s.n = n)
    (f : MvPolynomial (Fin t × Fin n) ℝ) {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (hpoly : ∀ B : ℝ, 1 ≤ B → ∀ g g' : Fin t × Fin n → ℝ, (∀ q, |g q| ≤ B) →
      (∀ q, |g' q| ≤ B) → |MvPolynomial.eval g f| ≤ C * B ^ d ∧
        |MvPolynomial.eval g f - MvPolynomial.eval g' f| ≤ C * B ^ d * ∑ q, |g q - g' q|)
    {Ba NW τ u : ℝ} (hBa : 1 ≤ Ba) (hNW : 0 ≤ NW)
    (hYm : ∀ h, Measurable fun V => E.Y i (levels h) V (site h))
    (hYb : ∀ h, ∀ V ∈ outputSupport s true i r.a₂ r.cut, ‖E.Y i (levels h) V (site h)‖ ≤ Ba)
    (hmom : ∀ h, ∀ V ∈ levelSupport D r.t true (Fin.last s.J),
      fieldLpLe (E.givenV (Fin.last s.J) V) ((2*d+2 : ℕ) : ℝ≥0)
        (fun z x => z.X hs (levels h) x) NW)
    (htail : ∀ h, fieldLpLe (E.T0 T) 2
      (fun z x => z.X hs (levels h) x - E.meanX i (levels h) (z.v i) x) τ)
    (hu : ∀ h, ∫ z, ‖E.Y i (levels h) (z.M E.samplers i) (site h) -
      E.meanX i (levels h) (z.v i) (site h)‖^2 ∂E.T0 T ≤ u) :
    |(∫ w, MvPolynomial.eval (fun q =>
          E.Y i (levels q.1) (w.M E.samplers i) (site q.1) (Fin.cast hn.symm q.2)) f ∂E.T0 T) -
      ∫ w, MvPolynomial.eval (fun q =>
          w.X hs (levels q.1) (site q.1) (Fin.cast hn.symm q.2)) f ∂E.T0 T| ≤
      C * Ba ^ d * Real.sqrt ((Fintype.card (Fin t × Fin n) + 1 : ℝ) ^ (2*d+1) *
        (1 + Fintype.card (Fin t × Fin n) * NW ^ (2*d+2))) *
        (Fintype.card (Fin t × Fin n) * Real.sqrt (2*u + 2*τ^2)) := by
  have _ := s.levelNeZero hs true i
  have hM := measurable_appendedOutput hE i
  have h0 := T0_facts hE T hT
  have h0p : IsProbabilityMeasure (E.T0 T) := h0.1
  set a : Fin t × Fin n → Run s true → ℝ := fun q w =>
    E.Y i (levels q.1) (w.M E.samplers i) (site q.1) (Fin.cast hn.symm q.2) with ha
  set b : Fin t × Fin n → Run s true → ℝ := fun q w =>
    w.X hs (levels q.1) (site q.1) (Fin.cast hn.symm q.2) with hb
  have ham : ∀ q, Measurable (a q) := fun q =>
    (measurable_coord' _).comp ((hYm q.1).comp hM)
  have hbm : ∀ q, Measurable (b q) := fun q =>
    (measurable_coord' _).comp (measurable_X _ _)
  have haB : ∀ᵐ w ∂E.T0 T, ∀ q, |a q w| ≤ Ba := by
    filter_upwards [h0.2.1.ae_le (ae_output_mem hE i)] with w hw q
    exact (abs_coord_le' _ _).trans (hYb q.1 _ hw)
  have hbR : ∀ q w, |b q w| ≤ |s.β ^ spinNu s.n 1| := fun q w =>
    (abs_coord_le' _ _).trans (norm_X_le _ _ _)
  have hbmom : ∀ q, ∫ w, |b q w| ^ (2*d+2) ∂E.T0 T ≤ NW ^ (2*d+2) := by
    intro q
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun z => pow_nonneg (abs_nonneg _) _)
      (Integrable.of_bound ((measurable_X (levels q.1) (site q.1)).norm.pow_const
        (2*d+2)).aestronglyMeasurable (|s.β ^ spinNu s.n 1| ^ (2*d+2))
        (ae_of_all _ fun z => ?_)) (ae_of_all _ fun z => ?_))
      (integral_X_pow_le hE T hT (levels q.1) (site q.1) (2*d+2) (by omega) hNW
        fun V hV => hmom q.1 V hV)
    · rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_X_le _ _ _) _
    · exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le' _ _) _
  have hΔ : ∀ q, ∫ w, (a q w - b q w)^2 ∂E.T0 T ≤ 2*u + 2*τ^2 := fun q =>
    integral_Y_sub_X_sq_le hE T hT (levels q.1) (site q.1) (hYm q.1) (hYb q.1) (htail q.1)
      (hu q.1) (Fin.cast hn.symm q.2)
  exact abs_integral_eval_sub_le (μ := E.T0 T) f hC hpoly a b ham hbm hBa haB hbR hbmom hΔ

end SigmaModel.CalTestsLimit
