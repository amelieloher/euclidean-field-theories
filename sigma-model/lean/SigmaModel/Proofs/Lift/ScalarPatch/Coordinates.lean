module

public import SigmaModel.Statements.Lift.InverseLocal
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Scalar

/-!
# Coordinate restriction for LiftScalarPatch (L3917, L3950)
Coordinate derivatives preserve argument dependence and commute with restriction.
-/

public section

namespace SigmaModel.LiftScalarPatch

open Bg
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Zero extension as a continuous linear map. -/
def extendCLM (U : Finset I) : (U → ℝ) →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.pi fun i => if hi : i ∈ U then ContinuousLinearMap.proj ⟨i, hi⟩ else 0

omit [Fintype I] in
theorem extendCLM_apply (U : Finset I) (z : U → ℝ) :
    extendCLM U z = liftZeroExtend U z := by
  ext i
  by_cases hi : i ∈ U <;> simp [extendCLM, liftZeroExtend, hi]

theorem extendCLM_norm_le (U : Finset I) : ‖extendCLM U‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul, extendCLM_apply, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  by_cases hi : i ∈ U
  · simpa [liftZeroExtend, hi] using norm_le_pi_norm z ⟨i, hi⟩
  · simp [liftZeroExtend, hi]

/-- Polynomial jets survive zero extension of the domain. -/
theorem jets_extend {f : (I → ℝ) → ℝ} (hf : HasPolynomialJets f) (U : Finset I) :
    HasPolynomialJets (f ∘ liftZeroExtend U) := by
  let L := extendCLM U
  have he : f ∘ liftZeroExtend U = f ∘ L := by
    funext z
    rw [Function.comp_apply, Function.comp_apply, extendCLM_apply]
  rw [he]
  refine ⟨hf.1.comp L.contDiff, fun r => ?_⟩
  obtain ⟨C, k, hc, hb⟩ := hf.2 r
  refine ⟨C, k, hc, fun z => ?_⟩
  rw [L.iteratedFDeriv_comp_right hf.1 z (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hL : ‖L‖ ≤ 1 := extendCLM_norm_le U
  calc
    _ ≤ ‖iteratedFDeriv ℝ r f (L z)‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)
    _ ≤ C * (1 + ‖L z‖) ^ k := hb _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hc
      apply pow_le_pow_left₀ (by positivity)
      exact add_le_add_right ((L.le_opNorm z).trans
        (mul_le_of_le_one_left (norm_nonneg _) hL)) 1

private theorem coord_line {f : (I → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (z : I → ℝ) (i : I) :
    HasDerivAt (fun t : ℝ => f (z + t • Pi.single i 1)) (coordDeriv i f z) 0 := by
  have h := (hasDerivAt_const (0 : ℝ) z).add
    ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ)))
  simp only [one_smul, zero_add] at h
  exact (hf z).hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)

/-- Differentiating in a coordinate preserves dependence on the same set of arguments. -/
theorem coord_depends {f : (I → ℝ) → ℝ} {A : Set I}
    (hf : Differentiable ℝ f) (hA : DependsOn f A) (i : I) :
    DependsOn (coordDeriv i f) A := by
  intro x y hxy
  have he : (fun t : ℝ => f (x + t • Pi.single i 1)) =
      fun t : ℝ => f (y + t • Pi.single i 1) := by
    funext t
    exact hA fun j hj => by simp [hxy j hj]
  exact (coord_line hf x i).unique (he ▸ coord_line hf y i)

/-- A coordinate derivative vanishes if the coordinate is absent from the argument set. -/
theorem coord_eq_zero {f : (I → ℝ) → ℝ} {A : Set I}
    (hf : Differentiable ℝ f) (hA : DependsOn f A) {i : I} (hi : i ∉ A) (z : I → ℝ) :
    coordDeriv i f z = 0 := by
  have he : (fun t : ℝ => f (z + t • Pi.single i 1)) = fun _ : ℝ => f z := by
    funext t
    exact hA fun j hj => by
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [hji]
  exact (coord_line hf z i).unique (he.symm ▸ hasDerivAt_const 0 (f z))

/-- Coordinate derivatives of a zero-extended function agree with the full derivative. -/
theorem coord_extend {U : Finset I} {f : (I → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (z : U → ℝ) (i : U) :
    coordDeriv i (f ∘ liftZeroExtend U) z = coordDeriv (i : I) f (liftZeroExtend U z) := by
  let L := extendCLM U
  have he : f ∘ liftZeroExtend U = f ∘ L := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, extendCLM_apply]
  have hs : L (Pi.single i 1) = Pi.single (i : I) 1 := by
    rw [show L (Pi.single i 1) = liftZeroExtend U (Pi.single i 1) from extendCLM_apply _ _]
    ext j
    by_cases hj : j ∈ U
    · simp [liftZeroExtend, hj, Pi.single_apply, Subtype.ext_iff]
    · have hji : j ≠ (i : I) := fun h => hj (h ▸ i.property)
      simp [liftZeroExtend, hj, hji]
  rw [he, coordDeriv, fderiv_comp z (hf _) L.differentiableAt, ContinuousLinearMap.comp_apply,
    L.fderiv, hs]
  change fderiv ℝ f (extendCLM U z) _ = _
  rw [extendCLM_apply]
  rfl

end
end SigmaModel.LiftScalarPatch

