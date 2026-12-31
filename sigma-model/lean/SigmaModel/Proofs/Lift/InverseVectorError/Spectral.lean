module

public import SigmaModel.Proofs.Lift.Gaussian.Covariance

/-!
# Spectral data for LiftInverseVectorError
L3952–L3956, L3981. The polynomial covariance has bounded precision, and
its precision differs from the original matrix by a Gaussian-scale error.
-/

public section

namespace SigmaModel.LiftInverseVectorError

open Bg Matrix
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Convert an L² operator norm bound to an entry bound. -/
theorem entry_le_operatorNorm (H : Matrix I I ℝ) (i j : I) : |H i j| ≤ ‖H‖ := by
  let v : EuclideanSpace ℝ I := WithLp.toLp 2 (Pi.single j 1)
  have hv : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg v) zero_le_one, PiLp.norm_sq_eq_of_L2]
    simp [v, Real.norm_eq_abs, sq_abs, Pi.single_apply]
  have h := H.l2_opNorm_mulVec v
  rw [hv, mul_one] at h
  have hi := PiLp.norm_apply_le ((EuclideanSpace.equiv I ℝ).symm (H *ᵥ v.ofLp)) i
  have hij : |H i j| ≤ ‖(EuclideanSpace.equiv I ℝ).symm (H *ᵥ v.ofLp)‖ := by
    simpa [v, Matrix.mulVec_single_one, Matrix.col_apply, Real.norm_eq_abs] using hi
  exact hij.trans h

private theorem poly_map (ψ : (I → ℝ) →ₐ[ℝ] Matrix I I ℝ)
    (f : I → ℝ) (C : ℝ) (N : ℕ) :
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

/-- Uniform spectral estimates with no hypothesis on the period or dimension. -/
theorem covariance_precision_bounds (c C : ℝ) (hc : 0 < c) (hcC : c ≤ C) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (H : Matrix I I ℝ) (s : ℝ),
      MatrixInSpectralInterval c C H →
      let P := liftGaussianCov s C H
      P.PosDef ∧ ‖P‖ ≤ c⁻¹ ∧ ‖P⁻¹‖ ≤ C ∧
        ‖H - P⁻¹‖ ≤ K * Real.exp (-δ * s ^ 2) := by
  obtain ⟨K, ρ, hK, hρ, hρ', hscalar⟩ := InverseSqrtPolynomial.proof.2 c C hc hcC
  have hC := hc.trans_le hcC
  refine ⟨K * C, -Real.log ρ, by positivity, neg_pos.mpr (Real.log_neg hρ hρ'), ?_⟩
  intro I _ _ H s hH P
  let U := hH.1.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ _ U
  let ψ := φ.toAlgEquiv.toAlgHom.comp (Matrix.diagonalAlgHom (n := I) ℝ)
  let e := hH.1.eigenvalues
  let N := ⌈s ^ 2⌉₊
  let p := fun i => invSqrtPolynomial C N (e i)
  let q := fun i => p i ^ 2
  have hH' : H = ψ e := by
    simpa [ψ, φ, U, e, Function.comp_def] using hH.1.spectral_theorem
  have hP' : P = ψ q := by
    change invSqrtMatrix C N H * invSqrtMatrix C N H = _
    rw [hH', poly_map, ← map_mul]
    congr 1
    ext i
    simp [q, p, pow_two]
  have hp (i : I) := hscalar N (e i)
    (InverseSqrtEstimates.eigenvalue_bounds hH i).1
    (InverseSqrtEstimates.eigenvalue_bounds hH i).2
  have hq (i : I) : 0 < q i := by dsimp [q]; positivity [(hp i).1]
  have hqL (i : I) : C⁻¹ ≤ q i := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (Real.sqrt C)⁻¹)
      (scalar_lower hc (InverseSqrtEstimates.eigenvalue_bounds hH i).1
        (InverseSqrtEstimates.eigenvalue_bounds hH i).2 N) 2
    rwa [inv_pow, Real.sq_sqrt hC.le] at hh
  have hqU (i : I) : q i ≤ c⁻¹ := by
    have hh := pow_le_pow_left₀ (hp i).1.le (hp i).2.1 2
    rw [inv_pow, Real.sq_sqrt ((InverseSqrtEstimates.eigenvalue_bounds hH i).1.trans'
      hc.le)] at hh
    exact hh.trans ((inv_le_inv₀ (hc.trans_le
      (InverseSqrtEstimates.eigenvalue_bounds hH i).1) hc).2
      (InverseSqrtEstimates.eigenvalue_bounds hH i).1)
  have hPos := (LiftGaussian.proof c C hc hcC H s hH).1
  have hInv : P⁻¹ = ψ (fun i => (q i)⁻¹) := by
    have hmul : P * ψ (fun i => (q i)⁻¹) = 1 := by
      rw [hP', ← map_mul, ← map_one ψ]
      congr 1
      ext i
      simp [Pi.mul_apply, (hq i).ne']
    have hd := (Matrix.isUnit_iff_isUnit_det (A := P)).mp hPos.isUnit
    calc
      P⁻¹ = P⁻¹ * (P * ψ (fun i => (q i)⁻¹)) := by rw [hmul, mul_one]
      _ = _ := Matrix.nonsing_inv_mul_cancel_left _ _ hd
  have hQi (i : I) : (q i)⁻¹ ≤ C := by
    rw [inv_le_comm₀ (hq i) hC]
    exact hqL i
  refine ⟨hPos, ?_, ?_, ?_⟩
  · rw [hP']
    exact InverseSqrtEstimates.norm_conj_diagonal_le U q (by positivity)
      fun i => (abs_of_pos (hq i)).trans_le (hqU i)
  · rw [hInv]
    exact InverseSqrtEstimates.norm_conj_diagonal_le U _ hC.le fun i => by
      rw [abs_of_pos (inv_pos.mpr (hq i))]
      exact hQi i
  · rw [hH', hInv, ← map_sub]
    refine InverseSqrtEstimates.norm_conj_diagonal_le U _ (by positivity) fun i => ?_
    change |e i - (q i)⁻¹| ≤ _
    have he : e i - (q i)⁻¹ = (e i * q i - 1) * (q i)⁻¹ := by
      field_simp [(hq i).ne']
    rw [he, abs_mul, abs_of_pos (inv_pos.mpr (hq i)), neg_neg]
    have hceil : ρ ^ (N + 1) ≤ Real.exp (Real.log ρ * s ^ 2) := by
      rw [← Real.exp_log hρ, ← Real.exp_nat_mul, Real.exp_le_exp,
        Real.log_exp, mul_comm (Real.log ρ)]
      apply mul_le_mul_of_nonpos_right _ (Real.log_neg hρ hρ').le
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
    calc
      _ ≤ (K * ρ ^ (N + 1)) * C :=
        mul_le_mul (hp i).2.2 (hQi i) (by positivity) (by positivity)
      _ ≤ (K * Real.exp (Real.log ρ * s ^ 2)) * C := by gcongr
      _ = _ := by ring

end SigmaModel.LiftInverseVectorError
