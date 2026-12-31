module

public import SigmaModel.Statements.Drift.Coefficients
import SigmaModel.Proofs.Drift.Expansion.Expansion
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# DriftPeriodRecursion, L2472–2491

The integrated error gives coefficient identities at each of the two periods.
Taking four copies at the smaller period cancels the area term at the larger one.
Adapted from an earlier survey.

-/

public section

open Asymptotics

namespace SigmaModel

private theorem expansion_sub {f g : ℝ → ℝ} {l c a b l' c' a' b' : ℝ}
    (hf : DriftExpansion f l c a b) (hg : DriftExpansion g l' c' a' b') :
    DriftExpansion (fun t => f t - g t) (l - l') (c - c') (a - a') (b - b') := by
  refine (IsBigO.sub hf hg).congr_left fun t => ?_
  ring

private theorem two_period_error {e₁ e₂ e₁' e₂' R : ℝ}
    (h : |e₁| + |e₂| ≤ R) (h' : |e₁'| + |e₂'| ≤ R) :
    |4 * e₁ - e₁'| + |4 * e₂ - e₂'| ≤ 5 * R := by
  have h₁ := abs_sub (4 * e₁) e₁'
  have h₂ := abs_sub (4 * e₂) e₂'
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at h₁ h₂
  linarith

theorem DriftPeriodRecursion.proof : DriftPeriodRecursion.Stmt := by
  intro d L α ζ Z a b E c _hd hL hE hc hexp hstep A B d₀ i s hs
  obtain ⟨ℓ, f₁, f₂, hstep⟩ := hstep i
  have hmatch (m : ℕ) (hm : 3 ≤ m) :
      ∃ e₁ e₂ : ℝ, |e₁| + |e₂| ≤ E * Real.exp (-c * m) ∧
        a i (L * m) - a (i + 1) m + (d * ((m : ℝ) ^ 2 - 1) / 2) * α i =
          (m : ℝ) ^ 2 * f₁ + e₁ ∧
        b i (L * m) - b (i + 1) m + α i * a (i + 1) m +
            (d * ((m : ℝ) ^ 2 - 1) / 2) * (ζ i - α i ^ 2 / 2) =
          (m : ℝ) ^ 2 * f₂ + e₂ := by
    have hLm : 3 ≤ L * m := hm.trans (Nat.le_mul_of_pos_left _ (by omega))
    obtain ⟨cFine, hFine⟩ := hexp i (L * m) hLm
    obtain ⟨cCoarse, hCoarse⟩ := hexp (i + 1) m hm
    obtain ⟨cStep, e₁, e₂, herr, hStep⟩ := hstep m hm
    have hSub := DriftExpansion.proof.2 _ _ _ _ _ (α i) (ζ i) hCoarse
    obtain ⟨-, -, h₁, h₂⟩ := DriftExpansion.proof.1 _ _ _ _ _ _ _ _ _
      (expansion_sub hFine hSub) hStep
    exact ⟨e₁, e₂, herr, by linear_combination h₁, by linear_combination h₂⟩
  have hs₂ : 3 ≤ 2 * s := by omega
  obtain ⟨e₁, e₂, he, h₁, h₂⟩ := hmatch s hs
  obtain ⟨e₁', e₂', he', h₁', h₂'⟩ := hmatch (2 * s) hs₂
  have hfirst : A i (L * s) - A (i + 1) s - d₀ * α i = 4 * e₁ - e₁' := by
    dsimp [A, d₀, driftTwoPeriods]
    rw [show 2 * (L * s) = L * (2 * s) by ring]
    push_cast at h₁'
    linear_combination 4 * h₁ - h₁'
  have hsecond : B i (L * s) - B (i + 1) s + α i * A (i + 1) s -
      d₀ * (ζ i - α i ^ 2 / 2) = 4 * e₂ - e₂' := by
    dsimp [A, B, d₀, driftTwoPeriods]
    rw [show 2 * (L * s) = L * (2 * s) by ring]
    push_cast at h₂'
    linear_combination 4 * h₂ - h₂'
  have hdecay : Real.exp (-c * (↑(2 * s) : ℝ)) ≤ Real.exp (-c * (s : ℝ)) := by
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith [mul_nonneg hc.le (Nat.cast_nonneg s : 0 ≤ (s : ℝ))]
  rw [hfirst, hsecond]
  simpa only [mul_assoc] using two_period_error he (he'.trans (mul_le_mul_of_nonneg_left hdecay hE))

end SigmaModel
