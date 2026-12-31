module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S1112.CutoffFacts
import Phi44Eps.Proofs.S1112.CutoffData.Equations
import Phi44Eps.Proofs.S1112.CutoffData.Join
import Phi44Eps.Proofs.S1112.CutoffData.Limits
import Phi44Eps.Proofs.S8.Cutoff.ExpMoment

/-!
# The flow in the cutoff

`cutoffFixedPointDataFlow_of` proves `CutoffFixedPointData.partFlow.Stmt` (e.ampl.flow1, e.ampl.flow2, paper `paper/phi44eps.tex`, lines 4295–4303, and line 4391 for the sixth cumulant). It remains to compute the joins: there
are none for `n = 2`, and for `n = 3` the twenty triples give the ten splits twice.
-/

public section

open Finset MeasureTheory
open scoped RealInnerProductSpace

namespace Phi44Eps.Proofs

open CutoffData

variable {Cw ε lam : ℝ}

/-- There are no joins for `n = 2`. -/
private theorem joinSum_two (r : ℝ) (q : Fin (2 * 2) → Space) : joinSum ε r 2 q = 0 := by
  rw [joinSum, filter_false_of_mem, sum_empty]
  rintro B - ⟨-, h1, h2⟩
  omega

private theorem integral_join_congr (f : (Fin (2 * 3) → Space) → ℝ) (B : Finset (Fin (2 * 3))) {a b : ℕ} (ha : a = 2) (hb : b = 2) :
    ∫ z, f z ∂measureJoin heatLaw B (fixedShape ε a) (fixedShape ε b) = ∫ z, f z ∂measureJoin heatLaw B (fixedShape ε 2) (fixedShape ε 2) := by
  subst ha hb
  rfl

/-- The joins for `n = 3`. -/
private theorem joinSum_three (H : CriticalLimits Cw ε lam) (r : ℝ) (q : Fin 6 → Space) (hq : ∑ i, q i = 0) :
    joinSum ε r 3 q = 2 * ∑ B ∈ tripleSplits, (∫ z, Real.cos (r * configPair (tripleFrequencies q B) z) ∂fixedShape ε 2) *
      (∫ z, Real.cos (r * configPair (tripleFrequencies q Bᶜ) z) ∂fixedShape ε 2) * Real.exp (-(r ^ 2 * ‖∑ i ∈ B, q i‖ ^ 2)) := by
  rw [joinSum, ← sum_triples (F := fun B => (∫ z, Real.cos (r * configPair (tripleFrequencies q B) z) ∂fixedShape ε 2) *
      (∫ z, Real.cos (r * configPair (tripleFrequencies q Bᶜ) z) ∂fixedShape ε 2) * Real.exp (-(r ^ 2 * ‖∑ i ∈ B, q i‖ ^ 2))) fun B => ?_]
  · refine sum_congr rfl fun B hB => ?_
    obtain ⟨-, -, h1, h2⟩ := mem_filter.1 hB
    have h3 : #B = 3 := by omega
    rw [integral_join_congr _ B (by rw [h3]) (by rw [h3])]
    have hf : IsFiniteMeasure (fixedShape ε 2 : Measure (Fin 4 → Space)) := instIsFiniteMeasureFixedShape ε 2
    exact integral_cos_join (H.shape_even (n := 2) (by norm_num)) hq h3 r
  · have hn : ‖∑ i ∈ Bᶜ, q i‖ = ‖∑ i ∈ B, q i‖ := by
      rw [← norm_neg]
      congr 1
      rw [← sum_add_sum_compl B] at hq
      exact (eq_neg_of_add_eq_zero_left hq).symm
    simp only [compl_compl, hn]
    ring

/-- **The flow in the cutoff** (e.ampl.flow1, e.ampl.flow2, lines 4298–4301, and line 4391), from the statements of Section 10. -/
theorem cutoffFixedPointDataFlow_of (h1 : Phi44Eps.FixedPointData.Stmt) (h2 : Phi44Eps.FixedPointUniqueness.partShapes.Stmt)
    (h3 : Phi44Eps.FixedPointLimits.partStationary.Stmt) (_h4 : Phi44Eps.FixedPointLimits.partInvariance.Stmt) : Phi44Eps.CutoffFixedPointData.partFlow.Stmt := by
  obtain ⟨ε₁, _C, hε₁, H1⟩ := h1
  obtain ⟨Cw, ε₂, -, hε₂, H2⟩ := exists_criticalLimits h2
  obtain ⟨ε₃, hε₃, H3⟩ := h3
  refine ⟨min (min ε₁ ε₂) (min ε₃ (1 / 5)), by positivity, fun ε h0 hlt r hr => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ : (ε < ε₁ ∧ ε < ε₂) ∧ ε < ε₃ ∧ ε < 1 / 5 := by simpa only [lt_min_iff] using hlt
  have hy := (H1 ε h0 e1).1.1
  have H := H2 ε h0 e2
  obtain ⟨s1, s2, s3⟩ := H3 ε h0 e3
  have hχ : 0 ≤ fixedScaledChi ε := div_nonneg (by linarith) (Cutoff.cutMass_pos h0.le e4.le one_pos).le
  refine ⟨cov_flow H h0 e4.le hy s1 s2 hr, fun q hq => ?_, fun q hq => ?_⟩
  · refine (shape_flow H h0 e4.le hy s1 le_rfl (s3 2 le_rfl) hr q hq).congr_deriv ?_
    rw [joinSum_two, mul_zero, mul_zero, add_zero]
  · refine (shape_flow H h0 e4.le hy s1 (by norm_num) (s3 3 (by norm_num)) hr q hq).congr_deriv ?_
    congr 3
    rw [joinSum_three H r q hq, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun B _ => ?_
    have h4 (q' : Fin (2 * 2) → Space) := configFourier_fixedCutShape hχ hr 2 q'
    rw [cutDensityFourier, h4 (tripleFrequencies q B), h4 (tripleFrequencies q Bᶜ), ← mass_mul h0 e4.le hr]
    have hp : r ^ (((3 : ℕ) : ℝ) * alphaExp ε + 3 * (((3 : ℕ) : ℝ) - 1)) * r ^ alphaExp ε =
        r ^ (((2 : ℕ) : ℝ) * alphaExp ε + 3 * (((2 : ℕ) : ℝ) - 1)) * r ^ (((2 : ℕ) : ℝ) * alphaExp ε + 3 * (((2 : ℕ) : ℝ) - 1)) := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 1
      push_cast
      ring
    generalize r ^ (((3 : ℕ) : ℝ) * alphaExp ε + 3 * (((3 : ℕ) : ℝ) - 1)) = Y at *
    generalize r ^ (((2 : ℕ) : ℝ) * alphaExp ε + 3 * (((2 : ℕ) : ℝ) - 1)) = Z at *
    generalize (∫ z, Real.cos (r * configPair (tripleFrequencies q B) z) ∂fixedShape ε 2) = I
    generalize (∫ z, Real.cos (r * configPair (tripleFrequencies q Bᶜ) z) ∂fixedShape ε 2) = I'
    generalize Real.exp (-(r ^ 2 * ‖∑ i ∈ B, q i‖ ^ 2)) = e
    linear_combination (fixedScaledChi ε ^ 8 * alphaExp ε * cutMass ε r * I * I' * e) * hp

end Phi44Eps.Proofs
