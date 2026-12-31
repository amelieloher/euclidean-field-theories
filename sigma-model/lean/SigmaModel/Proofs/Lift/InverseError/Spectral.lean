module

public import SigmaModel.Proofs.Lift.Gaussian.Covariance

/-!
# Spectral bounds for the covariance in the finite scalar inverse
L3952–L3956, L3981 (LiftInverseScalarError and LiftInverseScalarParamError).
-/

public section

namespace SigmaModel.LiftInverseError

open Bg Matrix
open scoped Matrix.Norms.L2Operator

private theorem poly_map {I : Type} [Fintype I] [DecidableEq I]
    (ψ : (I → ℝ) →ₐ[ℝ] Matrix I I ℝ) (f : I → ℝ) (C : ℝ) (N : ℕ) :
    invSqrtMatrix C N (ψ f) = ψ (fun i => invSqrtPolynomial C N (f i)) := by
  have hbase : 1 - C⁻¹ • ψ f = ψ (1 - C⁻¹ • f) := by
    rw [map_sub, map_one, map_smul]
  calc
    _ = ψ (∑ k ∈ Finset.range (N + 1), ((Real.sqrt C)⁻¹ * invSqrtCoeff k) •
        (1 - C⁻¹ • f) ^ k) := by
      rw [invSqrtMatrix, map_sum, hbase]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, map_pow]
    _ = _ := by
      congr 1
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, Pi.sub_apply, Pi.one_apply,
        smul_eq_mul, invSqrtPolynomial, div_eq_inv_mul, Finset.mul_sum, mul_assoc]

private theorem scalar_lower {c C x : ℝ} (hc : 0 < c) (hx : c ≤ x) (hxC : x ≤ C)
    (N : ℕ) : (Real.sqrt C)⁻¹ ≤ invSqrtPolynomial C N x := by
  have hC := hc.trans_le (hx.trans hxC)
  unfold invSqrtPolynomial
  conv_lhs => rw [← mul_one ((Real.sqrt C)⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h : 0 ≤ 1 - x / C := sub_nonneg.mpr ((div_le_one hC).2 hxC)
  simpa [invSqrtCoeff] using
    (Finset.single_le_sum (fun k (_ : k ∈ Finset.range (N + 1)) =>
      mul_nonneg (InverseSqrtPolynomial.proof.1 k).1.le (pow_nonneg h k))
      (Finset.mem_range.mpr (Nat.zero_lt_succ N)))

/-- An entry is controlled by the Euclidean operator norm (cf. InverseSqrt/Weighted). -/
theorem entry_le_operator {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (i j : I) : |M i j| ≤ ‖M‖ := by
  let x : EuclideanSpace ℝ I := PiLp.single 2 j 1
  have hx : ‖x‖ = 1 := by simp [x, PiLp.norm_single]
  have hcol : M *ᵥ x = M.col j := by
    rw [show x.ofLp = Pi.single j 1 from PiLp.ofLp_single 2 j 1, Matrix.mulVec_single_one]
  have h := M.l2_opNorm_mulVec x
  rw [hx, mul_one, hcol] at h
  exact (PiLp.norm_apply_le ((EuclideanSpace.equiv I ℝ).symm (M.col j)) i).trans h

/-- The polynomial covariance has bounded norm and exponentially small precision error. -/
theorem covariance_error (c C : ℝ) (hc : 0 < c) (hcC : c ≤ C) :
    ∃ K ρ : ℝ, 0 < K ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (H : Matrix I I ℝ)
        (s : ℝ), MatrixInSpectralInterval c C H →
        let P := liftGaussianCov s C H
        P.PosDef ∧ (∀ i, P i i ≤ c⁻¹) ∧
          ∀ i j, |(H - P⁻¹) i j| ≤ K * ρ ^ (⌈s ^ 2⌉₊ + 1) := by
  obtain ⟨K, ρ, hK, hρ, hρ', hb⟩ := InverseSqrtPolynomial.proof.2 c C hc hcC
  have hC := hc.trans_le hcC
  refine ⟨K * C, ρ, by positivity, hρ, hρ', ?_⟩
  intro I _ _ H s hH P
  let N := ⌈s ^ 2⌉₊
  let U := hH.1.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ _ U
  let ψ := φ.toAlgEquiv.toAlgHom.comp (Matrix.diagonalAlgHom (n := I) ℝ)
  let x := hH.1.eigenvalues
  let r := fun i => invSqrtPolynomial C N (x i)
  have hψ (f : I → ℝ) : ψ f = φ (diagonal f) := rfl
  have hx : H = ψ x := by
    simpa [hψ, φ, U, x, Function.comp_def] using hH.1.spectral_theorem
  have hR : invSqrtMatrix C N H = ψ r := by
    rw [hx]
    exact poly_map ψ x C N
  have hP : P = ψ (fun i => r i ^ 2) := by
    change invSqrtMatrix C N H * invSqrtMatrix C N H = _
    rw [hR, ← map_mul]
    congr 1
    ext i
    simp [pow_two]
  have hpos : P.PosDef := (LiftGaussian.proof c C hc hcC H s hH).1
  have hp (i : I) := hb N (x i)
    (InverseSqrtEstimates.eigenvalue_bounds hH i).1
    (InverseSqrtEstimates.eigenvalue_bounds hH i).2
  have hr (i : I) : C⁻¹ ≤ r i ^ 2 := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (Real.sqrt C)⁻¹)
      (scalar_lower hc (InverseSqrtEstimates.eigenvalue_bounds hH i).1
        (InverseSqrtEstimates.eigenvalue_bounds hH i).2 N) 2
    rwa [inv_pow, Real.sq_sqrt hC.le] at hh
  have hinv : P⁻¹ = ψ (fun i => (r i ^ 2)⁻¹) := by
    have hmul : P * ψ (fun i => (r i ^ 2)⁻¹) = 1 := by
      rw [hP, ← map_mul, ← map_one ψ]
      congr 1
      ext i
      exact mul_inv_cancel₀ (pow_ne_zero _ (hp i).1.ne')
    calc
      P⁻¹ = P⁻¹ * 1 := by rw [mul_one]
      _ = _ := by rw [← hmul, ← mul_assoc, Matrix.nonsing_inv_mul _ hpos.det_pos.ne'.isUnit,
        one_mul]
  refine ⟨hpos, ?_, ?_⟩
  · intro i
    have hn : ‖P‖ ≤ c⁻¹ := by
      rw [hP, hψ]
      apply InverseSqrtEstimates.norm_conj_diagonal_le U _ (by positivity)
      intro j
      rw [abs_of_nonneg (sq_nonneg _)]
      calc
        r j ^ 2 ≤ ((Real.sqrt (x j))⁻¹) ^ 2 :=
          pow_le_pow_left₀ (hp j).1.le (hp j).2.1 2
        _ = (x j)⁻¹ := by rw [inv_pow, Real.sq_sqrt
          (hc.le.trans (InverseSqrtEstimates.eigenvalue_bounds hH j).1)]
        _ ≤ c⁻¹ := inv_anti₀ hc (InverseSqrtEstimates.eigenvalue_bounds hH j).1
    exact (le_abs_self _).trans ((entry_le_operator P i i).trans hn)
  · intro i j
    have hn : ‖H - P⁻¹‖ ≤ K * C * ρ ^ (N + 1) := by
      rw [hx, hinv, ← map_sub, hψ]
      apply InverseSqrtEstimates.norm_conj_diagonal_le U _ (by positivity)
      intro k
      change |x k - (r k ^ 2)⁻¹| ≤ _
      have he : x k - (r k ^ 2)⁻¹ = (x k * r k ^ 2 - 1) * (r k ^ 2)⁻¹ := by
        have hr0 : r k ≠ 0 := (hp k).1.ne'
        field_simp [hr0]
      rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r k ^ 2)⁻¹)]
      calc
        _ ≤ (K * ρ ^ (N + 1)) * C := by
          apply mul_le_mul (hp k).2.2 _ (by positivity) (by positivity)
          have hh := inv_anti₀ (inv_pos.mpr hC) (hr k)
          simpa only [inv_inv] using hh
        _ = _ := by ring
    exact (entry_le_operator (H - P⁻¹) i j).trans hn

/-- The inverse of the polynomial covariance has bounded Euclidean operator norm. -/
theorem covariance_inverse_norm {I : Type} [Fintype I] [DecidableEq I]
    {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) (H : Matrix I I ℝ)
    (s : ℝ) (hH : MatrixInSpectralInterval c C H) :
    ‖(liftGaussianCov s C H)⁻¹‖ ≤ C := by
  have hC := hc.trans_le hcC
  let P := liftGaussianCov s C H
  let N := ⌈s ^ 2⌉₊
  let U := hH.1.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ _ U
  let ψ := φ.toAlgEquiv.toAlgHom.comp (Matrix.diagonalAlgHom (n := I) ℝ)
  let x := hH.1.eigenvalues
  let r := fun i => invSqrtPolynomial C N (x i)
  have hx : H = ψ x := by
    simpa [φ, ψ, U, x, Function.comp_def] using hH.1.spectral_theorem
  have hR : invSqrtMatrix C N H = ψ r := by rw [hx]; exact poly_map ψ x C N
  have hP : P = ψ (fun i => r i ^ 2) := by
    change invSqrtMatrix C N H * invSqrtMatrix C N H = _
    rw [hR, ← map_mul]
    congr 1
    ext i
    simp [pow_two]
  have hp (i : I) : C⁻¹ ≤ r i ^ 2 := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (Real.sqrt C)⁻¹)
      (scalar_lower hc (InverseSqrtEstimates.eigenvalue_bounds hH i).1
        (InverseSqrtEstimates.eigenvalue_bounds hH i).2 N) 2
    rwa [inv_pow, Real.sq_sqrt hC.le] at hh
  have hpos := (LiftGaussian.proof c C hc hcC H s hH).1
  have hinv : P⁻¹ = ψ (fun i => (r i ^ 2)⁻¹) := by
    have hmul : P * ψ (fun i => (r i ^ 2)⁻¹) = 1 := by
      rw [hP, ← map_mul, ← map_one ψ]
      congr 1
      ext i
      exact mul_inv_cancel₀ ((inv_pos.mpr hC).trans_le (hp i)).ne'
    calc
      P⁻¹ = P⁻¹ * 1 := by rw [mul_one]
      _ = _ := by rw [← hmul, ← mul_assoc, Matrix.nonsing_inv_mul _ hpos.det_pos.ne'.isUnit,
        one_mul]
  change ‖P⁻¹‖ ≤ C
  rw [hinv]
  apply InverseSqrtEstimates.norm_conj_diagonal_le U _ hC.le
  intro i
  rw [abs_of_nonneg (by positivity : 0 ≤ (r i ^ 2)⁻¹)]
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hC) (hp i)

end SigmaModel.LiftInverseError
