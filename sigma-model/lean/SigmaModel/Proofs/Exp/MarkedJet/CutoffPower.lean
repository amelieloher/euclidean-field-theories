module

public import SigmaModel.Proofs.Exp.MarkedJet.CutoffJets
public import SigmaModel.Proofs.Exp.MarkedJet.JetAlgebra
public import SigmaModel.Proofs.Bg.Gauss.Jets.Composition

/-! # MarkedJet: polynomial budgets for cutoffs (L1576) -/

public section

namespace SigmaModel.MarkedJets

open Bg

theorem cutoff_power :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (x : E) (B : ℝ) (d e : ℕ) (f : E → ℝ) (a b : ℝ),
      C ≤ B → a < b → (b - a)⁻¹ ≤ B ^ e → JetPower 8 x B d f →
      JetPower 8 x B (2 + 8 * (e + 1) + 8 * (d + 2)) (fun y => Bg.descendingCutoff a b (f y)) := by
  obtain ⟨C, hC, hd⟩ := cutoff_derivatives 8
  obtain ⟨K, hK, hcomp⟩ := JetNormComp.proof 8
  refine ⟨max 2 (max (9 * C) K), le_max_left _ _, ?_⟩
  intro E _ _ x B d e f a b hB hab hwidth hf
  have hB₂ : 2 ≤ B := (le_max_left _ _).trans hB
  have hB₁ : 1 ≤ B := by linarith
  have hB₀ : 0 ≤ B := by linarith
  have hC' : 9 * C ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hB)
  have hK' : K ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans hB)
  have hs : ContDiff ℝ 8 (Bg.descendingCutoff a b) :=
    ((RescaledCutoff.proof 8).choose_spec.2 a b hab).1.of_le (by simp)
  refine ⟨hs.comp hf.smooth, ?_⟩
  have hcut : jetNorm 8 (Bg.descendingCutoff a b) (f x) ≤ B ^ (1 + 8 * (e + 1)) := by
    have h₁ : 1 + (b - a)⁻¹ ≤ B ^ (e + 1) := by
      rw [pow_succ]
      have hp : 1 ≤ B ^ e := one_le_pow₀ hB₁
      nlinarith [mul_le_mul_of_nonneg_left hB₂ (pow_nonneg hB₀ e)]
    calc
      _ ≤ (8 + 1 : ℝ) * (C * (1 + (b - a)⁻¹) ^ 8) :=
        jet_of_derivative_bound 8 _ _ _ (fun j hj => hd a b (f x) hab j hj)
      _ ≤ B ^ (1 + 8 * (e + 1)) := by
        rw [pow_add, pow_one, Nat.mul_comm 8 (e + 1), pow_mul]
        rw [show (8 + 1 : ℝ) = 9 by norm_num]
        rw [← mul_assoc]
        exact mul_le_mul hC' (pow_le_pow_left₀ (by
          have : 0 ≤ (b - a)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hab).le
          positivity) h₁ _) (by positivity) hB₀
  have hc : 1 + jetNorm 8 (fun y => f y - f x) x ≤ B ^ (d + 2) := by
    have h₁ := (jet_centered 8 x f hf.smooth).trans (mul_le_mul_of_nonneg_left hf.bound zero_le_two)
    have hp : 1 ≤ B ^ d := one_le_pow₀ hB₁
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left hB₂ (pow_nonneg hB₀ d),
      mul_le_mul_of_nonneg_right (show 4 ≤ B ^ 2 by nlinarith) (pow_nonneg hB₀ d)]
  refine (hcomp f (Bg.descendingCutoff a b) x hf.smooth.contDiffAt hs.contDiffAt).trans ?_
  have h₁ := pow_le_pow_left₀
    (show 0 ≤ 1 + jetNorm 8 (fun y => f y - f x) x from
      add_nonneg zero_le_one (JetNormNonneg.proof _ _ _)) hc 8
  calc
    _ ≤ B * B ^ (1 + 8 * (e + 1)) * (B ^ (d + 2)) ^ 8 :=
      mul_le_mul (mul_le_mul hK' hcut (JetNormNonneg.proof _ _ _) hB₀)
        h₁ (by positivity) (by positivity)
    _ = _ := by
      rw [← pow_mul, ← pow_succ', ← pow_add]
      congr 1
      omega

end SigmaModel.MarkedJets
