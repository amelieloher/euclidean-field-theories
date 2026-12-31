module

public import Phi44Eps.Statements.Foundations.FndB.GaussianFields
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The maximum of finitely many linear functions

The target is `maximumOfLinear` (`paper/phi44eps.tex`, lines 7632 and 9257). Two different linear functions agree only on a proper subspace, which is a null set. Off these
finitely many subspaces the maximum is attained once, and it agrees with one linear function in a neighbourhood.
-/

public section

open MeasureTheory Filter
open scoped Matrix Topology

namespace Phi44Eps.Proofs

variable {X : Type} [Fintype X]

/-- The linear function `φ ↦ ⟨b, φ⟩`. -/
private noncomputable def maxLinDot (b : X → ℝ) : (X → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun φ => b ⬝ᵥ φ
      map_add' := fun φ ψ => dotProduct_add b φ ψ
      map_smul' := fun c φ => dotProduct_smul c b φ }

private theorem maxLinDot_apply (b φ : X → ℝ) : maxLinDot b φ = b ⬝ᵥ φ := rfl

/-- A linear function that is not zero is almost everywhere not zero. -/
private theorem maxLin_ae_ne_zero {b : X → ℝ} (hb : b ≠ 0) : ∀ᵐ φ : X → ℝ, b ⬝ᵥ φ ≠ 0 := by
  have hs : (maxLinDot b).ker ≠ ⊤ := by
    intro h
    have hm : b ∈ (maxLinDot b).ker := h ▸ Submodule.mem_top
    exact hb (dotProduct_self_eq_zero.mp hm)
  have h₀ := Measure.addHaar_submodule (volume : Measure (X → ℝ)) (maxLinDot b).ker hs
  rw [ae_iff]
  refine measure_mono_null (fun φ hφ => ?_) h₀
  exact not_not.mp hφ

theorem maximumOfLinear : Phi44Eps.MaximumOfLinear.Stmt := by
  intro X ι _ _ _ _ a ha
  have hne : ∀ᵐ φ : X → ℝ, ∀ i j, i ≠ j → a i ⬝ᵥ φ ≠ a j ⬝ᵥ φ := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun φ h => absurd hij h
    · filter_upwards [maxLin_ae_ne_zero (sub_ne_zero.mpr (ha.ne hij))] with φ hφ _ h
      exact hφ (by rw [sub_dotProduct, h, sub_self])
  filter_upwards [hne] with φ hφ
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => a j ⬝ᵥ φ
  have hlt : ∀ j, j ≠ i → a j ⬝ᵥ φ < a i ⬝ᵥ φ := fun j hj => lt_of_le_of_ne (hi j) (hφ j i hj)
  have hc (j : ι) : Continuous fun ψ : X → ℝ => a j ⬝ᵥ ψ := (maxLinDot (a j)).continuous
  have hnear : ∀ᶠ ψ in 𝓝 φ, ∀ j, a j ⬝ᵥ ψ ≤ a i ⬝ᵥ ψ := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j = i
    · exact Eventually.of_forall fun ψ => le_of_eq (by rw [hj])
    · exact ((hc j).continuousAt.eventually_lt (hc i).continuousAt (hlt j hj)).mono fun ψ h => h.le
  have heq : (fun ψ : X → ℝ => ⨆ j, a j ⬝ᵥ ψ) =ᶠ[𝓝 φ] maxLinDot (a i) :=
    hnear.mono fun ψ h => le_antisymm (ciSup_le h) (le_ciSup (f := fun j => a j ⬝ᵥ ψ) (Set.finite_range _).bddAbove i)
  have hd := (maxLinDot (a i)).hasFDerivAt.congr_of_eventuallyEq heq
  refine ⟨i, hlt, hd.differentiableAt, ?_⟩
  funext x
  rw [spinGradient, hd.fderiv, maxLinDot_apply, dotProduct_single, mul_one]

end Phi44Eps.Proofs
