module

public import SigmaModel.Proofs.Lift.VectorPatch.LocalAngle
public import SigmaModel.Proofs.Bg.Lattice.InverseSqrt.Local
public import SigmaModel.Proofs.Lift.Gaussian.Covariance

/-!
# Local covariance and mean (L3917, L3950)

The square of the degree-N inverse root has range 2NR.
-/

public section

namespace SigmaModel.LiftVectorPatchTools

open Bg Matrix Finset
open scoped Matrix

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- A finite sum with zero terms outside the patch can be indexed by the patch subtype. -/
theorem sum_patch {A : Type*} [AddCommMonoid A] (U : Finset I) (f : I → A)
    (hf : ∀ i, i ∉ U → f i = 0) : ∑ i, f i = ∑ i : U, f i := by
  rw [← Finset.sum_subtype U (fun _ => Iff.rfl)]
  exact (Finset.sum_subset (subset_univ _) (fun i _ hi => hf i hi)).symm

/-- The spectral interval of a real matrix survives principal restriction. -/
theorem spectral_submatrix (U : Finset I) {c C : ℝ} {H : Matrix I I ℝ}
    (h : MatrixInSpectralInterval c C H) :
    MatrixInSpectralInterval c C (H.submatrix (Subtype.val : U → I) Subtype.val) := by
  refine ⟨h.1.submatrix _, fun v => ?_⟩
  let x := liftZeroExtend U v
  have hx (i : U) : x i = v i := by simp [x, liftZeroExtend, i.property]
  have hx0 (i : I) (hi : i ∉ U) : x i = 0 := by simp [x, liftZeroExtend, hi]
  have hs : ∑ i, x i ^ 2 = ∑ i : U, v i ^ 2 := by
    rw [sum_patch U _ (fun i hi => by simp [hx0 i hi])]
    exact sum_congr rfl fun i _ => by rw [hx i]
  have hmul (i : U) :
      (H *ᵥ x) i = (H.submatrix (Subtype.val : U → I) Subtype.val *ᵥ v) i := by
    simp only [mulVec, dotProduct, submatrix_apply]
    rw [sum_patch U _ (fun j hj => by simp [hx0 j hj])]
    exact sum_congr rfl fun j _ => by rw [hx j]
  have hq : ∑ i, x i * (H *ᵥ x) i =
      ∑ i : U, v i * (H.submatrix (Subtype.val : U → I) Subtype.val *ᵥ v) i := by
    rw [sum_patch U _ (fun i hi => by simp [hx0 i hi])]
    exact sum_congr rfl fun i _ => by rw [hx i, hmul i]
  simpa only [hs, hq] using h.2 x

private theorem root_local (d : I → I → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hd : ∀ i, d i i = 0) (ht : ∀ i j k, d i k ≤ d i j + d j k)
    (H : Matrix I I ℝ) (hH : ∀ i j, R < d i j → H i j = 0) (C : ℝ) (N : ℕ) :
    (∀ i j, (N : ℝ) * R < d i j → invSqrtMatrix C N H i j = 0) ∧
    ∀ (U : Finset I) (i j : U), (∀ k, d i k ≤ (N : ℝ) * R → k ∈ U) →
      invSqrtMatrix C N H i j =
        invSqrtMatrix C N (H.submatrix (Subtype.val : U → I) Subtype.val) i j := by
  let A := 1 - C⁻¹ • H
  have hA (i j : I) (hij : R < d i j) : A i j = 0 := by
    have hne : i ≠ j := by
      rintro rfl
      linarith [hd i]
    simp [A, Matrix.one_apply_ne hne, hH i j hij]
  have h := MatrixPolynomialLocal.proof I d R hR hd ht A hA
    (fun k => (Real.sqrt C)⁻¹ * invSqrtCoeff k) N
  refine ⟨h.1, fun U i j hU => ?_⟩
  have he : A.submatrix (Subtype.val : U → I) (Subtype.val : U → I) =
      (1 : Matrix U U ℝ) - C⁻¹ • H.submatrix (Subtype.val : U → I)
        (Subtype.val : U → I) := by
    ext i j
    simp only [A, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      simp
    · have hne : (i : I) ≠ (j : I) := fun heq => hij (Subtype.ext heq)
      simp [hij, hne]
  simpa only [invSqrtMatrix, he] using h.2 U i j hU

/-- The squared root polynomial has double range and agrees on interior rows. -/
theorem covariance_local (d : I → I → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hd : ∀ i, d i i = 0) (ht : ∀ i j k, d i k ≤ d i j + d j k)
    (H : Matrix I I ℝ) (hH : ∀ i j, R < d i j → H i j = 0) (s C : ℝ) :
    let p := 2 * (⌈s ^ 2⌉₊ : ℝ) * R
    let P := liftGaussianCov s C H
    (∀ i j, p < d i j → P i j = 0) ∧
    ∀ (U : Finset I) (i j : U), (∀ k, d i k ≤ p → k ∈ U) →
      P i j = liftGaussianCov s C
        (H.submatrix (Subtype.val : U → I) Subtype.val) i j := by
  intro p P
  let N := ⌈s ^ 2⌉₊
  let A := invSqrtMatrix C N H
  have h := root_local d R hR hd ht H hH C N
  constructor
  · intro i j hij
    change (A * A) i j = 0
    simp only [A, Matrix.mul_apply]
    apply sum_eq_zero
    intro k _
    by_cases hk : (N : ℝ) * R < d i k
    · rw [h.1 i k hk, zero_mul]
    · have hk' : (N : ℝ) * R < d k j := by
        dsimp [p, N] at hij ⊢ hk
        linarith [ht i k j]
      rw [h.1 k j hk', mul_zero]
  · intro U i j hU
    let A' := invSqrtMatrix C N (H.submatrix (Subtype.val : U → I) Subtype.val)
    have h' := root_local (fun i j : U => d i j) R hR
      (fun i => hd i) (fun i j k => ht i j k) _ (fun i j hij => hH i j hij) C N
    have hn : 0 ≤ (N : ℝ) * R := by positivity
    have hrow : ∀ k, d i k ≤ (N : ℝ) * R → k ∈ U := by
      intro k hk
      apply hU
      dsimp [p, N] at *
      linarith
    change (A * A) i j = (A' * A') i j
    simp only [A, A', Matrix.mul_apply]
    rw [sum_patch U _ (fun k hk => by rw [h.1 i k (lt_of_not_ge (fun hl =>
      hk (hrow k hl))), zero_mul])]
    apply sum_congr rfl
    intro k _
    rw [h.2 U i k hrow]
    by_cases hk : d i k ≤ (N : ℝ) * R
    · have hkU : ∀ l, d k l ≤ (N : ℝ) * R → l ∈ U := by
        intro l hl
        apply hU
        dsimp [p, N] at *
        linarith [ht i k l]
      rw [h.2 U k j hkU]
    · have hz : invSqrtMatrix C N (H.submatrix (Subtype.val : U → I)
          Subtype.val) i k = 0 := h'.1 i k (lt_of_not_ge hk)
      rw [hz, zero_mul, zero_mul]

omit [DecidableEq I] in
/-- Interior mean coordinates agree if all entries in their covariance row agree. -/
theorem mean_local (P : Matrix I I ℝ) (U : Finset I) (Q : Matrix U U ℝ)
    (linear : I → ℝ) (i : U) (hzero : ∀ j, j ∉ U → P i j = 0)
    (hrow : ∀ j : U, P i j = Q i j) :
    liftGaussianMean P linear i = liftGaussianMean Q (fun j : U => linear j) i := by
  change -(∑ j, P i j * linear j) = -(∑ j : U, Q i j * linear j)
  rw [sum_patch U _ (fun j hj => by rw [hzero j hj, zero_mul])]
  simp_rw [hrow]

end
end SigmaModel.LiftVectorPatchTools
