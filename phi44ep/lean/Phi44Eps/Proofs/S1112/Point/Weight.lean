module

public import Phi44Eps.Statements.S1112.ScalingFacts
import Phi44Eps.Proofs.S1112.Calculus.KernelReproduction
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The reproducing weight

Paper `paper/phi44eps.tex`, lines 4144–4170. With `σ = 1/200` the weight is `weight n t = σ⁻¹ ψ_n(t/σ)`. `IsWeight C n` collects its regularity, its support `[-σ,σ]`, the bounds (e.scal.kernelsize)
and the reproduction of polynomials (e.scal.reproduce).
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.PointRate

/-- `σ⁻¹ ψ_n(t/σ)` with `σ = 1/200` (line 4170). -/
@[expose] noncomputable def weight (n : ℕ) (t : ℝ) : ℝ := 200 * reproducingKernel n (200 * t)

/-- The properties (e.scal.reproduce), (e.scal.kernelsize) of `ψ_n` for the weight. -/
structure IsWeight (C : ℝ) (n : ℕ) : Prop where
  one_le : 1 ≤ C
  contDiff : ContDiff ℝ 2 (weight n)
  zero : ∀ t : ℝ, 1 / 200 ≤ |t| → weight n t = 0
  bound : ∀ j : ℕ, j ≤ 2 → ∀ t, |iteratedDeriv j (weight n) t| ≤ C * (1 + n) ^ (1 + j)
  reproduce : ∀ p : Polynomial ℝ, p.natDegree ≤ n → ∫ t, weight n t * p.eval t = p.eval 0

theorem exists_isWeight : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → IsWeight C n := by
  obtain ⟨C, hC⟩ := Proofs.reproducingKernel
  refine ⟨200 ^ 3 * |C| + 1, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hC n hn
  refine ⟨by linarith [abs_nonneg C], contDiff_const.mul (h1.comp (contDiff_const.mul contDiff_id)), fun t ht => ?_, fun j hj t => ?_, fun p hp => ?_⟩
  · rw [weight, reproducingKernel_eq_zero, mul_zero]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 200)]
    linarith
  · have e : iteratedDeriv j (weight n) t = 200 * (200 ^ j * iteratedDeriv j (Phi44Eps.reproducingKernel n) (200 * t)) := by
      have := iteratedDeriv_const_mul_field (n := j) (x := t) (200 : ℝ) fun t => Phi44Eps.reproducingKernel n (200 * t)
      rw [show weight n = fun t => 200 * Phi44Eps.reproducingKernel n (200 * t) from rfl, this,
        iteratedDeriv_comp_const_mul (h1.of_le (by exact_mod_cast hj)) 200]
    rw [e, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 200), abs_of_pos (by positivity : (0 : ℝ) < 200 ^ j)]
    have h4 : (200 : ℝ) ^ j ≤ 200 ^ 2 := pow_le_pow_right₀ (by norm_num) hj
    have h5 : |iteratedDeriv j (Phi44Eps.reproducingKernel n) (200 * t)| ≤ |C| * (1 + n) ^ (1 + j) :=
      (h2 j hj _).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    calc _ ≤ 200 * (200 ^ 2 * (|C| * (1 + n) ^ (1 + j))) := by gcongr
      _ = 200 ^ 3 * |C| * (1 + n) ^ (1 + j) := by ring
      _ ≤ _ := by gcongr; linarith
  · have h4 := h3 (p.comp (Polynomial.C (1 / 200) * Polynomial.X)) (by
      refine Polynomial.natDegree_comp_le.trans ?_
      have : (Polynomial.C (1 / 200 : ℝ) * Polynomial.X).natDegree ≤ 1 := (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
      nlinarith)
    have h5 := Measure.integral_comp_mul_left (fun s => Phi44Eps.reproducingKernel n s * (p.comp (Polynomial.C (1 / 200) * Polynomial.X)).eval s) (200 : ℝ)
    rw [h4] at h5
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, smul_eq_mul, abs_inv] at h5
    have h6 : ∀ t : ℝ, weight n t * p.eval t = 200 * (Phi44Eps.reproducingKernel n (200 * t) * p.eval (1 / 200 * (200 * t))) := fun t => by
      rw [weight, show 1 / 200 * (200 * t) = t by ring]
      ring
    simp only [h6]
    rw [integral_const_mul, h5, abs_of_pos (by norm_num : (0 : ℝ) < 200)]
    ring

variable {C : ℝ} {n : ℕ}

namespace IsWeight

theorem continuous (h : IsWeight C n) : Continuous (weight n) := h.contDiff.continuous

theorem abs_le (h : IsWeight C n) (t : ℝ) : |weight n t| ≤ C * (1 + n) := by simpa using h.bound 0 (by norm_num) t

theorem abs_deriv_le (h : IsWeight C n) (t : ℝ) : |deriv (weight n) t| ≤ C * (1 + n) ^ 2 := by simpa using h.bound 1 (by norm_num) t

theorem integrable (h : IsWeight C n) : Integrable (weight n) :=
  h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun t ht => h.zero t (by
    by_contra hc
    exact ht (_root_.abs_le.1 (by linarith [not_le.1 hc]))))

theorem integral_abs_le (h : IsWeight C n) : ∫ t, |weight n t| ≤ C * (1 + n) := by
  have h0 := h.one_le
  have e : ∫ t, |weight n t| = ∫ t in Icc (-(1 / 200) : ℝ) (1 / 200), |weight n t| := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
    rw [h.zero t ?_, abs_zero]
    by_contra hc
    exact ht (_root_.abs_le.1 (not_le.1 hc).le)
  rw [e]
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (-(1 / 200) : ℝ) (1 / 200)) (f := fun t => |weight n t|) (C := C * (1 + n))
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) fun t _ => by simpa using h.abs_le t
  refine (le_abs_self _).trans (h1.trans ?_)
  rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
  have : 0 ≤ C * (1 + n) := by positivity
  linarith

end IsWeight

end Phi44Eps.Proofs.PointRate
