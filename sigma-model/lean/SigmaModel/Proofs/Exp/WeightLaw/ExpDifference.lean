module

public import SigmaModel.Proofs.Bg.Gauss.Charts.Difference
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Exponential jet differences with a common logarithmic upper bound (L7087–L7092). -/

public section

namespace SigmaModel.WeightLaw

open Bg

private theorem exp_jet_le (r : ℕ) (z : ℝ) :
    jetNorm r Real.exp z ≤ (r + 1 : ℝ) * Real.exp z := by
  have he : ∀ k : ℕ, iteratedDeriv k Real.exp = Real.exp := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      exact Real.deriv_exp
  unfold jetNorm jetNormOver
  calc
    _ ≤ ∑ _ ∈ Finset.range (r+1), Real.exp z := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      rw [he k, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (Real.exp_pos _).le
        (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos k))
    _ = _ := by simp

/-- Comparing exponentials costs one scalar derivative, with the exponential evaluated at
a common upper bound for the two log values. This preserves a common Gaussian tail. -/
theorem exponential_difference_jet (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f g : E → ℝ) (x : E) (b : ℝ),
      ContDiffAt ℝ r f x → ContDiffAt ℝ r g x → f x ≤ b → g x ≤ b →
      jetNorm r (fun z => Real.exp (f z) - Real.exp (g z)) x ≤
        C * Real.exp b *
          (1 + jetNorm r (fun z => f z - f x) x + jetNorm r (fun z => g z - g x) x) ^ r *
          jetNorm r (fun z => f z - g z) x := by
  obtain ⟨C, hC, h⟩ := JetNormCompDifference.proof r
  refine ⟨C * (r + 2 : ℝ), by positivity, ?_⟩
  intro E _ _ f g x b hf hg hfb hgb
  have hb : ∀ z ∈ segment ℝ (f x) (g x), ContDiffAt ℝ (r+1 : ℕ) Real.exp z ∧
      jetNorm (r+1) Real.exp z ≤ (r + 2 : ℝ) * Real.exp b := by
    intro z hz
    refine ⟨Real.contDiff_exp.contDiffAt, (exp_jet_le (r+1) z).trans ?_⟩
    have hz' : z ≤ b := by
      rw [segment_eq_uIcc] at hz
      exact hz.2.trans (max_le hfb hgb)
    push_cast
    rw [show (r : ℝ) + 1 + 1 = r + 2 by ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz') (by positivity)
  have hh := h Real.exp f g x ((r + 2 : ℝ) * Real.exp b) hf hg hb
  dsimp only at hh
  convert hh using 1
  ring

end SigmaModel.WeightLaw
