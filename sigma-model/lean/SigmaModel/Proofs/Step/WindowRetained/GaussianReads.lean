module

public import SigmaModel.Proofs.Exp.WeightSplit.Integration

/-! Independence of measurable functions of separated Gaussian read coordinates,
for LowWindowRetainedBound, L2012 and L2040–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical MeasureTheory Bg

variable {I : Type*} [DecidableEq I]
  {𝕜 : Type*} [RCLike 𝕜]

/-- Extend coordinates on a finite read set by zero. -/
noncomputable def extendCoordinates (A : Finset I) (z : A → ℝ) (i : I) : ℝ :=
  if h : i ∈ A then z ⟨i,h⟩ else 0

theorem measurable_extendCoordinates (A : Finset I) :
    Measurable (extendCoordinates A) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i ∈ A
  · simpa only [extendCoordinates, dite_eq_left h] using
      (measurable_pi_apply (⟨i,h⟩ : A))
  · simp only [extendCoordinates, dite_eq_right h]
    exact measurable_const

theorem extendCoordinates_restrict (A : Finset I) (z : I → ℝ) {i : I} (hi : i ∈ A) :
    extendCoordinates A (fun j : A => z j.1) i = z i := by
  simp [extendCoordinates, hi]

/-- Exact factorization for measurable functions that depend on two finite read sets
with zero cross covariance. No bound on the functions is required for the identity. -/
theorem gaussian_read_factorization [Fintype I] (P : Matrix I I ℝ) (hP : P.PosSemidef)
    (A B : Finset I) (hcross : ∀ i ∈ A, ∀ j ∈ B, P i j = 0)
    (F G : (I → ℝ) → 𝕜) (hF : Measurable F) (hG : Measurable G)
    (hFA : ∀ x y, (∀ i ∈ A, x i = y i) → F x = F y)
    (hGB : ∀ x y, (∀ i ∈ B, x i = y i) → G x = G y) :
    (∫ z, F z * G z ∂gaussianCoords 0 P) =
      (∫ z, F z ∂gaussianCoords 0 P) * ∫ z, G z ∂gaussianCoords 0 P := by
  let p (z : I → ℝ) : A → ℝ := fun i => z i.1
  let q (z : I → ℝ) : B → ℝ := fun i => z i.1
  let f := F ∘ extendCoordinates A
  let g := G ∘ extendCoordinates B
  have hf : Measurable f := hF.comp (measurable_extendCoordinates A)
  have hg : Measurable g := hG.comp (measurable_extendCoordinates B)
  have hp : Measurable p := Measurable.of_eval fun i => measurable_pi_apply i.1
  have hq : Measurable q := Measurable.of_eval fun i => measurable_pi_apply i.1
  have hFp (z : I → ℝ) : F z = f (p z) :=
    hFA _ _ fun i hi => (extendCoordinates_restrict A z hi).symm
  have hGq (z : I → ℝ) : G z = g (q z) :=
    hGB _ _ fun i hi => (extendCoordinates_restrict B z hi).symm
  let μ := gaussianCoords 0 P
  let μA := gaussianCoords 0 (P.submatrix (fun i : A => i.1) (fun i : A => i.1))
  let μB := gaussianCoords 0 (P.submatrix (fun i : B => i.1) (fun i : B => i.1))
  let : IsProbabilityMeasure μA := by
    unfold μA gaussianCoords
    infer_instance
  let : IsProbabilityMeasure μB := by
    unfold μB gaussianCoords
    infer_instance
  have hj : μ.map (fun z => (p z,q z)) = μA.prod μB :=
    ExpWeightSplit.gaussian_restrict_indep P hP _ _
      (fun i j => hcross i.1 i.2 j.1 j.2)
  have hmapA : μ.map p = μA := SpinContraction.centered_gaussian_marginal _ P hP
  have hmapB : μ.map q = μB := SpinContraction.centered_gaussian_marginal _ P hP
  change (∫ z, F z * G z ∂μ) = (∫ z, F z ∂μ) * ∫ z, G z ∂μ
  simp only [hFp, hGq]
  rw [ExpWeightSplit.integral_split_of_map μ μA μB p q hp hq hj f g hf hg]
  rw [← hmapA, ← hmapB, integral_map hp.aemeasurable hf.aestronglyMeasurable,
    integral_map hq.aemeasurable hg.aestronglyMeasurable]

end SigmaModel.WindowRetained
