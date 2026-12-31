module

public import YMFlow.M1.Proofs.Sbar.Bound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
import YMFlow.Lib.Misc.Misc13

@[expose] public section

noncomputable section

namespace YMFlow.M1.Sbar

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {L : ℕ+}

theorem card_link : Fintype.card (Link (Torus L)) = (L : ℕ) ^ 4 * 4 := by
  simp [Link, Pt, Torus, Fintype.card_prod, ZMod.card]

theorem one_le_log_sq {α : ℝ} (h : 3 ≤ α) : 1 ≤ Real.log α ^ 2 := by
  have h1 : (1 : ℝ) ≤ Real.log α := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  nlinarith

section
variable {c C : ℝ} {Cj : ℕ → ℝ} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
  (d : AdmissibleData N c C Cj L α H)

theorem weight_le (j : ℕ) (s s' : ℕ) (hs : s ≤ s' + 1) :
    ENNReal.ofReal (Real.exp (c * s / Real.log α ^ 2) * d.τ ^ j) ≤
      ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Real.exp (c * s' / Real.log α ^ 2) * d.τ ^ j) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc := d.W.c_pos
  have hl := one_le_log_sq d.three_le
  have hlp : 0 < Real.log α ^ 2 := by linarith
  have hτ := pow_pos (Lib.Misc.tau_pos d) j
  have h1 : c * (s : ℝ) / Real.log α ^ 2 ≤ c + c * (s' : ℝ) / Real.log α ^ 2 := by
    have h2 : (s : ℝ) ≤ s' + 1 := by exact_mod_cast hs
    have h3 : c * (s : ℝ) / Real.log α ^ 2 ≤ c * ((s' : ℝ) + 1) / Real.log α ^ 2 := by
      gcongr
    have h4 : c * ((s' : ℝ) + 1) / Real.log α ^ 2 = c / Real.log α ^ 2 + c * s' / Real.log α ^ 2 := by
      ring
    have h5 : c / Real.log α ^ 2 ≤ c := by
      rw [div_le_iff₀ hlp]; nlinarith
    linarith
  calc Real.exp (c * s / Real.log α ^ 2) * d.τ ^ j
      ≤ Real.exp (c + c * s' / Real.log α ^ 2) * d.τ ^ j := by gcongr
    _ = _ := by rw [Real.exp_add]; ring

end

end YMFlow.M1.Sbar
