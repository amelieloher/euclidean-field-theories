module

public import Phi44Eps.Defs.S15.Good
import Phi44Eps.Proofs.S5.Comparison.Interaction
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S16.Laws.Joint

/-!
# A cutoff lowers the correlations on a torus

Paper `paper/phi44eps.tex`, lines 5525–5526: "A cutoff lowers the correlations, so the bound in (iii) holds for every cutoff, and `𝔼_r[φ(0)²] ≤ C`." The second bound is the first one at `ℓ = 1`, since the
two-point function is nonnegative.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.GoodBounds

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam s : ℝ}

theorem twoPoint_cut_nonneg (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hs : 0 < s) (x : TorusSite N) : 0 ≤ twoPoint (torusCutLaw N ε g lam s 0) x := by
  have hF := ((interactionIncreases ε hε lam).2.2 N).1 _ (ENNReal.ofReal_pos.2 hs)
  have h := (((correlationInequalitiesGriffiths (TorusSite N) g).1 (-lam) _ hgb hF).2 2 0 ![0, x] ![]).1
  rw [spinMoment_pair] at h
  rw [← ObsLaws.cutLawTop_ofReal hs]
  exact h

theorem twoPoint_cut_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hs : 0 < s) (x : TorusSite N) :
    twoPoint (torusCutLaw N ε g lam s 0) x ≤ twoPoint (torusLaw N ε g lam 0 0) x := by
  obtain ⟨hF, hle⟩ := (interactionIncreases ε hε lam).2.2 N
  have h := ((interactionComparison (TorusSite N) g (-lam) _ _ hgb (hF ⊤ ENNReal.zero_lt_top) (hF _ (ENNReal.ofReal_pos.2 hs))
    (hle _ ⊤ (ENNReal.ofReal_pos.2 hs) le_top)).2.2 0 x).1
  have e : torusLaw N ε g lam 0 0 = torusCutLawTop N ε g lam ⊤ 0 := by rw [torusCutLawTop, torusCutKernelTop, ite_eq_left rfl]
  rw [← ObsLaws.cutLawTop_ofReal hs, e]
  exact sub_nonneg.1 h

/-- The bound (iii) for every cutoff `s`, and the bound of the second moment. -/
theorem infrared_cut (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) {C : ℝ}
    (h : ∀ ℓ : ℝ, 1 ≤ ℓ → ∑ x : TorusSite N with torusNorm x ≤ ℓ, twoPoint (torusLaw N ε g lam 0 0) x ≤ C * ℓ ^ alphaExp ε) (hs : 0 < s) :
    (∀ ℓ : ℝ, 1 ≤ ℓ → ∑ x : TorusSite N with torusNorm x ≤ ℓ, twoPoint (torusCutLaw N ε g lam s 0) x ≤ C * ℓ ^ alphaExp ε) ∧
      twoPoint (torusCutLaw N ε g lam s 0) 0 ≤ C := by
  have h1 (ℓ : ℝ) (hℓ : 1 ≤ ℓ) : ∑ x : TorusSite N with torusNorm x ≤ ℓ, twoPoint (torusCutLaw N ε g lam s 0) x ≤ C * ℓ ^ alphaExp ε :=
    (sum_le_sum fun x _ => twoPoint_cut_le hε hgb hs x).trans (h ℓ hℓ)
  refine ⟨h1, ?_⟩
  have h2 := h1 1 le_rfl
  rw [Real.one_rpow, mul_one] at h2
  refine le_trans ?_ h2
  exact single_le_sum (f := fun x => twoPoint (torusCutLaw N ε g lam s 0) x) (fun x _ => twoPoint_cut_nonneg hε hgb hs x)
    (mem_filter.2 ⟨mem_univ _, by rw [FiniteSet.torusNorm_zero]; exact zero_le_one⟩)

end Phi44Eps.Proofs.GoodBounds
