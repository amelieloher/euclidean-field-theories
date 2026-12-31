module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import YMFlow.M2.Proofs.LocalExp.Lim

/-!
# p.local: the numerical facts of Steps 3-5 (12:356-366)

Powers of `log β` are absorbed by any positive power of `β`; the tails `Σ_{i ≥ I} (1+i)^p e^{-ci}` are
`O((1+I)^p e^{-cI})`; with `i_* = ⌈(a/c) log β⌉` the factor `e^{-c i_*}` is at most `β^{-a}`.
-/

public section

open Filter

namespace YMFlow.M2.Proofs.LocalExp

/-- `(1 + log β)^K ≤ C β^r` for `β ≥ 1`. -/
theorem log_pow_le (K : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 1 ≤ β → (1 + Real.log β) ^ K ≤ C * β ^ r := by
  set e : ℝ := r / (K + 1) with he
  have he0 : 0 < e := by positivity
  refine ⟨(1 + 1 / e) ^ K, by positivity, fun β hβ => ?_⟩
  have hβ0 : 0 < β := by linarith
  have hl0 : 0 ≤ Real.log β := Real.log_nonneg hβ
  have h1 : Real.log β ≤ β ^ e / e := Real.log_le_rpow_div hβ0.le he0
  have hβe : 1 ≤ β ^ e := Real.one_le_rpow hβ he0.le
  have h2 : 1 + Real.log β ≤ (1 + 1 / e) * β ^ e := by
    have : β ^ e / e = 1 / e * β ^ e := by ring
    nlinarith
  calc (1 + Real.log β) ^ K ≤ ((1 + 1 / e) * β ^ e) ^ K := by gcongr
    _ = (1 + 1 / e) ^ K * β ^ (e * K) := by
        rw [mul_pow, ← Real.rpow_natCast (β ^ e), ← Real.rpow_mul hβ0.le]
    _ ≤ (1 + 1 / e) ^ K * β ^ r := by
        have hK : e * K ≤ r := by
          rw [he, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
        gcongr

/-- `1 + (I + k) ≤ (1 + I)(1 + k)`. -/
theorem one_add_add_le (I k : ℝ) (hI : 0 ≤ I) (hk : 0 ≤ k) : 1 + (I + k) ≤ (1 + I) * (1 + k) := by
  nlinarith

/-- The tails of `(1+i)^p e^{-ci}`. -/
theorem tail_le (p : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ I : ℕ, ∑' k : ℕ, (1 + ((I + k : ℕ) : ℝ)) ^ p * Real.exp (-(c * ((I + k : ℕ) : ℝ))) ≤
      C * (1 + (I : ℝ)) ^ p * Real.exp (-(c * I)) := by
  have hs := summable_pow_exp p hc 1
  simp only [one_mul] at hs
  refine ⟨∑' k : ℕ, (1 + (k : ℝ)) ^ p * Real.exp (-(c * k)), tsum_nonneg fun k => by positivity,
    fun I => ?_⟩
  have hb : ∀ k : ℕ, (1 + ((I + k : ℕ) : ℝ)) ^ p * Real.exp (-(c * ((I + k : ℕ) : ℝ))) ≤
      (1 + (I : ℝ)) ^ p * Real.exp (-(c * I)) * ((1 + (k : ℝ)) ^ p * Real.exp (-(c * k))) := by
    intro k
    push_cast
    have h1 : (1 + ((I : ℝ) + k)) ^ p ≤ ((1 + I) * (1 + k)) ^ p :=
      pow_le_pow_left₀ (by positivity) (one_add_add_le I k (by positivity) (by positivity)) p
    have h2 : Real.exp (-(c * ((I : ℝ) + k))) = Real.exp (-(c * I)) * Real.exp (-(c * k)) := by
      rw [← Real.exp_add]; ring_nf
    rw [h2]
    have := Real.exp_pos (-(c * I))
    have := Real.exp_pos (-(c * k))
    calc (1 + ((I : ℝ) + k)) ^ p * (Real.exp (-(c * I)) * Real.exp (-(c * k)))
        ≤ ((1 + I) ^ p * (1 + k) ^ p) * (Real.exp (-(c * I)) * Real.exp (-(c * k))) := by
          rw [← mul_pow]; gcongr
      _ = _ := by ring
  have hs2 : Summable fun k : ℕ => (1 + ((I + k : ℕ) : ℝ)) ^ p * Real.exp (-(c * ((I + k : ℕ) : ℝ))) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hb (hs.mul_left _)
  calc ∑' k : ℕ, (1 + ((I + k : ℕ) : ℝ)) ^ p * Real.exp (-(c * ((I + k : ℕ) : ℝ)))
      ≤ ∑' k : ℕ, (1 + (I : ℝ)) ^ p * Real.exp (-(c * I)) * ((1 + (k : ℝ)) ^ p * Real.exp (-(c * k))) :=
        hs2.tsum_le_tsum hb (hs.mul_left _)
    _ = _ := by rw [tsum_mul_left]; ring

/-- With `I ≥ (a/c) log β`, `e^{-cI} ≤ β^{-a}`. -/
theorem exp_steps_le {a c β : ℝ} (hc : 0 < c) (hβ : 0 < β) {I : ℝ} (hI : a / c * Real.log β ≤ I) :
    Real.exp (-(c * I)) ≤ β ^ (-a) := by
  rw [Real.rpow_def_of_pos hβ]
  apply Real.exp_le_exp.2
  have : a * Real.log β ≤ c * I := by
    have := mul_le_mul_of_nonneg_left hI hc.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at this
  linarith

end YMFlow.M2.Proofs.LocalExp
