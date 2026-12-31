module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Extracting different homogeneous orders at the origin, L2264–2271.
-/

public section

namespace SigmaModel.DriftFoldedJets

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A scaling identity alone forces every derivative at the origin of a
different order to vanish. -/
theorem homogeneous_derivative_zero (f : E → ℝ) {m n : ℕ} (hmn : m ≠ n)
    (h : ∀ x, f ((2:ℝ) • x) = (2:ℝ)^n * f x) (w : Fin m → E) :
    iteratedFDeriv ℝ m f 0 w = 0 := by
  let L : E ≃L[ℝ] E := (LinearEquiv.smulOfNeZero ℝ E (2:ℝ) (by norm_num)).toContinuousLinearEquiv
  let S : ℝ ≃L[ℝ] ℝ :=
    (LinearEquiv.smulOfNeZero ℝ ℝ ((2:ℝ)^n) (by positivity)).toContinuousLinearEquiv
  have he : f ∘ L = S ∘ f := funext fun x => h x
  have h₁ := L.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
    (Set.mem_univ (L 0)) m
  simp only [Set.preimage_univ,iteratedFDerivWithin_univ,map_zero] at h₁
  rw [he,S.iteratedFDeriv_comp_left] at h₁
  have h₂ := congrArg (fun A : (E [×m]→L[ℝ] ℝ) => A w) h₁
  change (2:ℝ)^n * iteratedFDeriv ℝ m f 0 w =
    iteratedFDeriv ℝ m f 0 (fun i => (2:ℝ) • w i) at h₂
  rw [ContinuousMultilinearMap.map_smul_univ] at h₂
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h₂
  have hp : (2:ℝ)^n ≠ (2:ℝ)^m := fun h =>
    hmn ((pow_right_injective₀ (by norm_num : 0 < (2:ℝ)) (by norm_num : (2:ℝ) ≠ 1)) h).symm
  exact (mul_left_cancel₀ (sub_ne_zero.mpr hp) (by linear_combination h₂ : ((2:ℝ)^n-(2:ℝ)^m) *
    iteratedFDeriv ℝ m f 0 w = ((2:ℝ)^n-(2:ℝ)^m)*0))

end

end SigmaModel.DriftFoldedJets
