module

public import SigmaModel.Statements.Lift.InverseLocal
public import SigmaModel.Proofs.Bg.Lattice.InverseSqrt.Local
public import SigmaModel.Proofs.Lift.Gaussian.Covariance

/-!
# Local covariance rows for LiftScalarPatch
The squared inverse-root polynomial and its mean restrict on interior rows (L3917, L3950).
-/

public section

open scoped Matrix
namespace SigmaModel.LiftScalarPatch

open Bg Matrix
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A principal matrix retains both bounds of a spectral interval. -/
theorem spectral_submatrix {c C : ℝ} {H : Matrix I I ℝ}
    (h : MatrixInSpectralInterval c C H) (U : Finset I) :
    MatrixInSpectralInterval c C (H.submatrix (Subtype.val : U → I) Subtype.val) := by
  have low : (H - c • 1).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨h.1.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all c)), fun v => ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul]
    simpa [star_trivial, dotProduct, pow_two, sub_nonneg] using (h.2 v).1
  have high : (C • 1 - H).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨(Matrix.isHermitian_one.smul (IsSelfAdjoint.all C)).sub h.1, fun v => ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul]
    simpa [star_trivial, dotProduct, pow_two, sub_nonneg] using (h.2 v).2
  have h1 := low.submatrix (Subtype.val : U → I)
  have h2 := high.submatrix (Subtype.val : U → I)
  change (H.submatrix (Subtype.val : U → I) Subtype.val -
    c • (1 : Matrix I I ℝ).submatrix (Subtype.val : U → I) Subtype.val).PosSemidef at h1
  change (C • (1 : Matrix I I ℝ).submatrix (Subtype.val : U → I) Subtype.val -
    H.submatrix (Subtype.val : U → I) Subtype.val).PosSemidef at h2
  rw [Matrix.submatrix_one _ Subtype.val_injective] at h1 h2
  refine ⟨h.1.submatrix _, fun v => ⟨?_, ?_⟩⟩
  · have hv := h1.dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul] at hv
    simpa [star_trivial, dotProduct, pow_two, sub_nonneg] using hv
  · have hv := h2.dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul] at hv
    simpa [star_trivial, dotProduct, pow_two, sub_nonneg] using hv

private theorem root_local (d : I → I → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hd : ∀ i, d i i = 0) (ht : ∀ i j k, d i k ≤ d i j + d j k)
    (H : Matrix I I ℝ) (hH : ∀ i j, R < d i j → H i j = 0)
    (C : ℝ) (N : ℕ) :
    (∀ i j, (N : ℝ) * R < d i j → invSqrtMatrix C N H i j = 0) ∧
    ∀ (U : Finset I) (i j : U), (∀ k, d i k ≤ (N : ℝ) * R → k ∈ U) →
      invSqrtMatrix C N H i j =
        invSqrtMatrix C N (H.submatrix (Subtype.val : U → I) Subtype.val) i j := by
  let M : Matrix I I ℝ := 1 - C⁻¹ • H
  have hM (i j : I) (hij : R < d i j) : M i j = 0 := by
    have hn : i ≠ j := by
      rintro rfl
      rw [hd] at hij
      linarith
    simp [M, Matrix.one_apply_ne hn, hH i j hij]
  have h := MatrixPolynomialLocal.proof I d R hR hd ht M hM
    (fun k => (Real.sqrt C)⁻¹ * invSqrtCoeff k) N
  refine ⟨h.1, fun U i j hi => ?_⟩
  have hm : M.submatrix (Subtype.val : U → I) Subtype.val =
      (1 : Matrix U U ℝ) - C⁻¹ • H.submatrix (Subtype.val : U → I) Subtype.val := by
    change (1 : Matrix I I ℝ).submatrix (Subtype.val : U → I) Subtype.val -
      C⁻¹ • H.submatrix (Subtype.val : U → I) Subtype.val = _
    rw [Matrix.submatrix_one _ Subtype.val_injective]
  simpa only [invSqrtMatrix, hm] using h.2 U i j hi

/-- Finite range and interior-row restriction for the lift covariance (L3950). -/
theorem covariance_local (d : I → I → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hd : ∀ i, d i i = 0) (ht : ∀ i j k, d i k ≤ d i j + d j k)
    (H : Matrix I I ℝ) (hH : ∀ i j, R < d i j → H i j = 0)
    (s C : ℝ) :
    let D := 2 * (⌈s ^ 2⌉₊ : ℝ) * R
    (∀ i j, D < d i j → liftGaussianCov s C H i j = 0) ∧
    ∀ (U : Finset I) (i j : U), (∀ k, d i k ≤ D → k ∈ U) →
      liftGaussianCov s C H i j =
        liftGaussianCov s C (H.submatrix (Subtype.val : U → I) Subtype.val) i j := by
  intro D
  let N := ⌈s ^ 2⌉₊
  let r := (N : ℝ) * R
  have hr : 0 ≤ r := by positivity
  have hD : D = r + r := by dsimp [D, r, N]; ring
  obtain ⟨hzero, hrow⟩ := root_local d R hR hd ht H hH C N
  constructor
  · intro i j hij
    unfold liftGaussianCov
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : r < d i k
    · rw [hzero i k hk, zero_mul]
    · have hkj : r < d k j := by linarith [ht i k j, le_of_not_gt hk]
      rw [hzero k j hkj, mul_zero]
  · intro U i j hi
    unfold liftGaussianCov
    rw [Matrix.mul_apply, Matrix.mul_apply]
    let A := invSqrtMatrix C N H
    let B := invSqrtMatrix C N (H.submatrix (Subtype.val : U → I) Subtype.val)
    change ∑ k, A i k * A k j = ∑ k : U, B i k * B k j
    -- Restrict the intermediate index to the interior patch.
    have hs : ∑ k, A i k * A k j = ∑ k ∈ U, A i k * A k j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      exact mul_eq_zero_of_left (hzero i k (lt_of_not_ge fun h =>
        hk (hi k (h.trans (by linarith))))) _
    rw [hs, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hi' (l : I) (hl : d i l ≤ r) : l ∈ U := hi l (by linarith)
    have hik : A i k = B i k := hrow U i k hi'
    rw [← hik]
    by_cases hk : r < d i k
    · have hz : A i k = 0 := hzero i k hk
      rw [hz, zero_mul, zero_mul]
    · have hk' (l : I) (hl : d k l ≤ r) : l ∈ U :=
        hi l (by linarith [ht i k l, le_of_not_gt hk])
      have he : A k j = B k j := hrow U k j hk'
      rw [he]

omit [DecidableEq I] in
/-- An interior row of a finite-range matrix reads the same restricted mean. -/
theorem mean_eq_of_row {U : Finset I} {P : Matrix I I ℝ} {Q : Matrix U U ℝ}
    (linear : I → ℝ) (i : U)
    (hzero : ∀ k, k ∉ U → P i k = 0) (hrow : ∀ k : U, P i k = Q i k) :
    liftGaussianMean P linear i = liftGaussianMean Q (fun k : U => linear k) i := by
  simp only [liftGaussianMean, Pi.neg_apply, Matrix.mulVec, dotProduct]
  congr 1
  have h : ∑ k, P i k * linear k = ∑ k ∈ U, P i k * linear k := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk => by rw [hzero k hk, zero_mul]
  rw [h, ← Finset.sum_attach]
  exact Finset.sum_congr rfl fun k _ => by rw [hrow]

end
end SigmaModel.LiftScalarPatch



