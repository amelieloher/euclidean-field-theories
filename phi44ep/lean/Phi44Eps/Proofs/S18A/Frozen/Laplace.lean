module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The Laplace transform of a correlation and its values on a grid

The last step of the proof of (e.exist.discrete), paper `paper/phi44eps.tex`, lines 7766–7772: if a function `C` with `|C| ≤ C₀` differs from the number `F_j` by at most `E C₀` for `jσ ≤ t ≤ (j+1)σ`, `j < J`, then
`∫₀^∞ ω e^{-ωt} C(t)/C₀ dt` differs from `∑_{j<J} (e^{-ωjσ} - e^{-ω(j+1)σ}) F_j/C₀` by at most `e^{-ωJσ} + E`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.FrozenDrift

private theorem hasDerivAt_neg_exp (ω t : ℝ) : HasDerivAt (fun t : ℝ => -Real.exp (-ω * t)) (ω * Real.exp (-ω * t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => -ω * t) (-ω) t := by simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-ω)
  exact h1.exp.fun_neg.congr_deriv (by ring)

private theorem integral_exp (ω a b : ℝ) : ∫ t in a..b, ω * Real.exp (-ω * t) = Real.exp (-ω * a) - Real.exp (-ω * b) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_neg_exp ω t) ((by fun_prop : Continuous fun t : ℝ => ω * Real.exp (-ω * t)).intervalIntegrable _ _)]
  ring

theorem laplace_sub_sum_le {C : ℝ → ℝ} {F : ℕ → ℝ} {C₀ ω σ E : ℝ} (hω : 0 < ω) (hσ : 0 < σ) (hC₀ : 0 < C₀) (hE : 0 ≤ E) (hi : IntegrableOn (fun t => Real.exp (-ω * t) * C t) (Ioi 0))
    (hC : ∀ t, 0 ≤ t → |C t| ≤ C₀) {J : ℕ} (h : ∀ j < J, ∀ t, j * σ ≤ t → t ≤ (j + 1) * σ → |C t - F j| ≤ E * C₀) :
    |(∫ t in Ioi (0 : ℝ), ω * Real.exp (-ω * t) * (C t / C₀)) - ∑ j ∈ Finset.range J, (Real.exp (-ω * (j * σ)) - Real.exp (-ω * ((j + 1) * σ))) * (F j / C₀)| ≤
      Real.exp (-ω * (J * σ)) + E := by
  let G (t : ℝ) : ℝ := ω * Real.exp (-ω * t) * (C t / C₀)
  have hG : IntegrableOn G (Ioi 0) := by
    refine (hi.const_mul (ω / C₀)).congr (ae_of_all _ fun t => ?_)
    simp only [G]
    ring
  have hJ : 0 ≤ (J : ℝ) * σ := by positivity
  have hG' : IntegrableOn G (Ioi (J * σ)) := hG.mono_set (Ioi_subset_Ioi hJ)
  have hint (j : ℕ) : IntervalIntegrable G volume (j * σ) ((j + 1 : ℕ) * σ) := by
    have h1 : (j : ℝ) * σ ≤ (j + 1 : ℕ) * σ := mul_le_mul_of_nonneg_right (by exact_mod_cast j.le_succ) hσ.le
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h1]
    exact hG.mono_set fun t ht => (by positivity : (0 : ℝ) ≤ j * σ).trans_lt ht.1
  have hsplit : ∫ t in Ioi (0 : ℝ), G t = (∑ j ∈ Finset.range J, ∫ t in (j * σ : ℝ)..((j + 1 : ℕ) * σ), G t) + ∫ t in Ioi (J * σ), G t := by
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (j : ℝ) * σ) (n := J) fun j _ => hint j
    rw [h1, Nat.cast_zero, zero_mul]
    exact (intervalIntegral.integral_interval_add_Ioi hG hG').symm
  -- the tail
  have hei : IntegrableOn (fun t => ω * Real.exp (-ω * t)) (Ioi (J * σ)) := (exp_neg_integrableOn_Ioi _ hω).const_mul ω
  have htail : |∫ t in Ioi (J * σ), G t| ≤ Real.exp (-ω * (J * σ)) := by
    have h1 : ∫ t in Ioi (J * σ), ω * Real.exp (-ω * t) = Real.exp (-ω * (J * σ)) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hω)]
      field_simp
    rw [← h1, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hei ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_))
    have h2 : |C t| / C₀ ≤ 1 := (div_le_one hC₀).2 (hC t (hJ.trans (le_of_lt ht)))
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hC₀, abs_of_pos (by positivity : 0 < ω * Real.exp (-ω * t))]
    exact mul_le_of_le_one_right (by positivity) h2
  -- one interval
  have hone (j : ℕ) (hj : j < J) : |(∫ t in (j * σ : ℝ)..((j + 1 : ℕ) * σ), G t) - (Real.exp (-ω * (j * σ)) - Real.exp (-ω * ((j + 1) * σ))) * (F j / C₀)| ≤
      E * (Real.exp (-ω * (j * σ)) - Real.exp (-ω * ((j + 1 : ℕ) * σ))) := by
    have hle : (j : ℝ) * σ ≤ (j + 1 : ℕ) * σ := mul_le_mul_of_nonneg_right (by exact_mod_cast j.le_succ) hσ.le
    have hec (c : ℝ) : IntervalIntegrable (fun t => ω * Real.exp (-ω * t) * c) volume (j * σ) ((j + 1 : ℕ) * σ) := (by fun_prop : Continuous fun t : ℝ => ω * Real.exp (-ω * t) * c).intervalIntegrable _ _
    rw [show ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) by push_cast; rfl, ← integral_exp, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub (hint j) (hec _), mul_comm E,
      ← intervalIntegral.integral_mul_const, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hle (ae_of_all _ fun t ht => ?_) (hec E)
    have h1 := h j hj t ht.1.le (by exact_mod_cast ht.2)
    have h2 : G t - ω * Real.exp (-ω * t) * (F j / C₀) = ω * Real.exp (-ω * t) * ((C t - F j) / C₀) := by
      simp only [G]
      ring
    rw [h2, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < ω * Real.exp (-ω * t)), abs_div, abs_of_pos hC₀]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hC₀).2 h1) (by positivity)
  have hsum : ∑ j ∈ Finset.range J, (Real.exp (-ω * (j * σ)) - Real.exp (-ω * ((j + 1 : ℕ) * σ))) ≤ 1 := by
    rw [Finset.sum_range_sub' (fun j : ℕ => Real.exp (-ω * (j * σ)))]
    simp only [Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero]
    linarith only [Real.exp_pos (-ω * (J * σ))]
  change |(∫ t in Ioi (0 : ℝ), G t) - _| ≤ _
  rw [hsplit, add_sub_right_comm, ← Finset.sum_sub_distrib, add_comm]
  refine (abs_add_le _ _).trans (add_le_add htail ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj => hone j (Finset.mem_range.1 hj)).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right hE hsum

end Phi44Eps.Proofs.FrozenDrift
