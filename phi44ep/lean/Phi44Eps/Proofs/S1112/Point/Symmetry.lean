module

public import Phi44Eps.Statements.S1112.ScalingFacts
import Phi44Eps.Proofs.S1112.Analytic.Critical
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Threshold.Divergence

/-!
# Signed permutations of the coordinates

Paper `paper/phi44eps.tex`, line 4163: "By symmetry we may assume that all coordinates of `x` are nonnegative and that `x₁` is the largest." `exists_sorted` gives such a site `x'` with the same norm and
the same value of the two-point function of the critical field.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.PointRate

variable {ε : ℝ} {g : ℝ≥0∞}

private theorem twoPoint_signedPermutation (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) (x : Site) :
    twoPoint (criticalLaw ε g) (signedPermutation σ s x) = twoPoint (criticalLaw ε g) x := by
  have hu (k : Fin 3) : ((s k : ℤˣ) : ℤ) * (s k : ℤ) = 1 := by rcases Int.units_eq_one_or (s k) with h | h <;> simp [h]
  let e : Site ≃ Site := ⟨signedPermutation σ s, fun y k => (s (σ.symm k) : ℤ) * y (σ.symm k),
    fun y => by funext k; simp [signedPermutation, ← mul_assoc, hu], fun y => by funext k; simp [signedPermutation, ← mul_assoc, hu]⟩
  have hsub (u v : Site) : signedPermutation σ s u - signedPermutation σ s v = signedPermutation σ s (u - v) := by
    funext k
    simp [signedPermutation, mul_sub]
  have hcut (lam : ℝ) : cutInteraction ε lam ⊤ = interactionKernel ε lam 0 := by simp [cutInteraction, cutKernelTop]
  have hker : IsInteractionKernel (interactionKernel ε (criticalMass ε g) 0) := by
    rw [← hcut]
    exact ((interactionIncreases ε hε _).1 ⊤ ENNReal.zero_lt_top).1
  have hinv := FreeInequalities.freeState_map_equiv (susceptibilityThresholdDivergence ε hε g hg).1 hker (le_refl (0 : ℝ)) e fun u v => by
    change interactionKernel ε _ 0 (signedPermutation σ s u - signedPermutation σ s v) = _
    rw [hsub, ← hcut, ((interactionIncreases ε hε _).1 ⊤ ENNReal.zero_lt_top).2.2]
  have hm : Measurable fun (φ : Field) y => φ (e y) := by fun_prop
  have h0 : e 0 = 0 := by
    funext k
    simp [e, signedPermutation]
  have h1 : (criticalLaw ε g).map (fun φ y => φ (e y)) = criticalLaw ε g := hinv
  have h2 : ∫ φ : Field, φ 0 * φ x ∂((criticalLaw ε g).map fun φ y => φ (e y)) = ∫ φ : Field, φ (e 0) * φ (e x) ∂criticalLaw ε g :=
    integral_map hm.aemeasurable (by fun_prop : Measurable fun φ : Field => φ 0 * φ x).aestronglyMeasurable
  rw [h1, h0] at h2
  exact h2.symm

/-- Line 4163. -/
theorem exists_sorted (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) (x : Site) : ∃ x' : Site, siteNorm x' = siteNorm x ∧ twoPoint (criticalLaw ε g) x' = twoPoint (criticalLaw ε g) x ∧
    (∀ k, 0 ≤ x' k) ∧ ∀ k, x' k ≤ x' 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun k => |x k|) Finset.univ_nonempty
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 i
  let s : Fin 3 → ℤˣ := fun k => if x (σ k) < 0 then -1 else 1
  have hx (k : Fin 3) : signedPermutation σ s x k = |x (σ k)| := by
    by_cases h : x (σ k) < 0
    · simp [signedPermutation, s, h, abs_of_neg h]
    · simp [signedPermutation, s, h, abs_of_nonneg (not_lt.1 h)]
  refine ⟨signedPermutation σ s x, ?_, twoPoint_signedPermutation hε hg σ s x, fun k => ?_, fun k => ?_⟩
  · rw [siteNorm, siteNorm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [← Equiv.sum_comp σ fun k => ‖siteToSpace x k‖ ^ 2]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [siteToSpace, hx, Real.norm_eq_abs, Int.cast_abs, abs_abs]
  · rw [hx]
    exact abs_nonneg _
  · rw [hx, hx, show σ 0 = i from Equiv.swap_apply_left 0 i]
    exact hi _ (Finset.mem_univ _)

end Phi44Eps.Proofs.PointRate
