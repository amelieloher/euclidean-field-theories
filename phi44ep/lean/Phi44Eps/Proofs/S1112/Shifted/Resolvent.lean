module

public import Phi44Eps.Defs.S1112.SignedMeasures
import Mathlib.Analysis.SpecificLimits.Normed
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S1112.Shifted.Series

/-!
# The resolvent series of a measure

Paper `paper/phi44eps.tex`, lines 4320–4325. For an even finite measure `μ` on `ℝ³` with total mass `m`, and `|u| m < 1`, the signed measure `∑_{j ≥ 0} u^j μ^{*(j+1)}` has the Fourier transform `μ̂/(1 - u μ̂)`, and its variation is
at most the positive measure `∑_j |u|^j μ^{*(j+1)}`, whose total mass is `m/(1 - |u| m)`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Shifted

/-- The positive measure `∑_j |u|^j μ^{*(j+1)}`. -/
@[expose] noncomputable def majorant (u : ℝ) (μ : Measure Space) : Measure Space := Measure.sum fun j : ℕ => ENNReal.ofReal (|u| ^ j) • convPow μ (j + 1)

/-- The signed measure `∑_j u^j μ^{*(j+1)}`; `shiftedCov ε r` is `resolventSeries (massShift ε r) (fixedCutCov ε r)`. -/
@[expose] noncomputable def resolventSeries (u : ℝ) (μ : Measure Space) : SignedMeasure Space :=
  signedDiff (Measure.sum fun j : ℕ => ENNReal.ofReal (u ^ j) • convPow μ (j + 1)) (Measure.sum fun j : ℕ => ENNReal.ofReal (-(u ^ j)) • convPow μ (j + 1))

variable {u : ℝ} {μ : Measure Space}

private theorem hasSum_geom {a b : ℝ} (h : |a * b| < 1) : HasSum (fun j : ℕ => a ^ j * b ^ (j + 1)) (b / (1 - a * b)) := by
  refine ((hasSum_geometric_of_norm_lt_one (ξ := a * b) h).mul_left b).congr_fun fun j => ?_
  rw [mul_pow]
  ring

private theorem majorant_eq (u : ℝ) (μ : Measure Space) :
    majorant u μ = (Measure.sum fun j : ℕ => ENNReal.ofReal (u ^ j) • convPow μ (j + 1)) + Measure.sum fun j : ℕ => ENNReal.ofReal (-(u ^ j)) • convPow μ (j + 1) := by
  rw [Measure.sum_add_sum, majorant]
  congr 1
  funext j
  rw [← add_smul, ← abs_pow]
  congr 1
  rcases le_total 0 (u ^ j) with h | h
  · rw [abs_of_nonneg h, ENNReal.ofReal_of_nonpos (neg_nonpos.2 h), add_zero]
  · rw [abs_of_nonpos h, ENNReal.ofReal_of_nonpos h, zero_add]

section Mass

variable [IsFiniteMeasure μ] (hu : |u| * μ.real Set.univ < 1)

include hu

theorem majorant_univ : majorant u μ Set.univ = ENNReal.ofReal (μ.real Set.univ / (1 - |u| * μ.real Set.univ)) := by
  refine series_univ μ (fun j => by positivity) (fun j => j + 1) (hasSum_geom ?_)
  rwa [abs_of_nonneg (by positivity)]

theorem isFiniteMeasure_majorant : IsFiniteMeasure (majorant u μ) := ⟨by rw [majorant_univ hu]; exact ENNReal.ofReal_lt_top⟩

private theorem finite_parts : IsFiniteMeasure (Measure.sum fun j : ℕ => ENNReal.ofReal (u ^ j) • convPow μ (j + 1)) ∧
    IsFiniteMeasure (Measure.sum fun j : ℕ => ENNReal.ofReal (-(u ^ j)) • convPow μ (j + 1)) := by
  have h := isFiniteMeasure_majorant hu
  rw [majorant_eq] at h
  exact ⟨@isFiniteMeasure_of_le _ _ _ _ h (Measure.le_add_right le_rfl), @isFiniteMeasure_of_le _ _ _ _ h (Measure.le_add_left le_rfl)⟩

theorem resolventSeries_variation_le : (resolventSeries u μ).variation ≤ majorant u μ := by
  obtain ⟨h1, h2⟩ := finite_parts hu
  rw [majorant_eq, resolventSeries, signedDiff, dite_eq_left ⟨h1, h2⟩]
  refine VectorMeasure.variation_sub_le.trans ?_
  rw [Measure.variation_toSignedMeasure, Measure.variation_toSignedMeasure]

/-- The Fourier transform of the resolvent series, with `|u μ̂(q)| < 1`. -/
theorem resolventSeries_fourier (he : IsEvenMeasure μ) (q : Space) :
    |u * measureFourier μ q| < 1 ∧ signedFourier (resolventSeries u μ) q = measureFourier μ q / (1 - u * measureFourier μ q) := by
  obtain ⟨h1, h2⟩ := finite_parts hu
  have hF : |u * measureFourier μ q| < 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_measureFourier_le μ q) (abs_nonneg u)).trans_lt hu
  refine ⟨hF, ?_⟩
  have e (c : ℕ → ℝ) : (Measure.sum fun j : ℕ => ENNReal.ofReal (c j) • convPow μ (j + 1)) = Measure.sum fun j : ℕ => ENNReal.ofReal (max (c j) 0) • convPow μ (j + 1) := by
    congr 1
    funext j
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  have a1 := hasSum_series_fourier μ he (c := fun j => max (u ^ j) 0) (fun j => le_max_right _ _) (fun j => j + 1) (by rw [← e]; exact h1) q
  have a2 := hasSum_series_fourier μ he (c := fun j => max (-(u ^ j)) 0) (fun j => le_max_right _ _) (fun j => j + 1) (by rw [← e fun j => -(u ^ j)]; exact h2) q
  rw [← e] at a1
  rw [← e fun j => -(u ^ j)] at a2
  rw [signedFourier, resolventSeries, KernelNorm.integral_signedDiff _ _ (integrable_cos _ q) (integrable_cos _ q)]
  refine (a1.sub a2).unique ((hasSum_geom hF).congr_fun fun j => ?_)
  rw [← sub_mul]
  congr 1
  rcases le_total 0 (u ^ j) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]

theorem resolventSeries_univ (he : IsEvenMeasure μ) : resolventSeries u μ Set.univ = μ.real Set.univ / (1 - u * μ.real Set.univ) := by
  obtain ⟨h1, h2⟩ := finite_parts hu
  have h := (resolventSeries_fourier hu he 0).2
  have e (ν : Measure Space) : measureFourier ν 0 = ν.real Set.univ := by simp [measureFourier]
  rw [e, signedFourier, resolventSeries, KernelNorm.integral_signedDiff _ _ (integrable_cos _ 0) (integrable_cos _ 0)] at h
  rw [resolventSeries, signedDiff_apply _ _ MeasurableSet.univ, ← h]
  simp

end Mass

end Phi44Eps.Proofs.Shifted
