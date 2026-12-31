module

public import SigmaModel.Proofs.Bg.Lattice.InverseSqrt.Scalar
public import SigmaModel.Proofs.Bg.Lattice.InverseSqrt.Spectral
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Matrix.Order

/-!
# A smooth covariance factor for LiftGaussianCompare and LiftGaussianVectorCompare

L3958–L3967 compare Gaussian arguments with a common noise. On a fixed spectral interval the
binomial series gives a smooth covariance factor, with derivative bounds uniform in dimension.
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator MatrixOrder

namespace SigmaModel.LiftGaussianCompareAnalysis

noncomputable section

private theorem seriesRadius {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A]
    (b : ℕ → ℝ) (hb : ∀ k, ‖b k‖ ≤ 1) :
    1 ≤ (FormalMultilinearSeries.ofScalars A b).radius := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro ρ hρ
  apply FormalMultilinearSeries.le_radius_of_summable_norm
  refine (summable_geometric_of_lt_one ρ.coe_nonneg (by exact_mod_cast hρ)).of_nonneg_of_le
    (fun _ => by positivity) ?_
  intro n
  rw [FormalMultilinearSeries.ofScalars_norm]
  simpa using mul_le_mul_of_nonneg_right (hb n) (pow_nonneg ρ.coe_nonneg n)

theorem boundedScalarSeriesJets (ρ : ℝ≥0) (hρ : ρ < 1) (r : ℕ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A] [CompleteSpace A]
        (b : ℕ → ℝ) (_hb : ∀ k, ‖b k‖ ≤ 1) (x : A), ‖x‖₊ ≤ ρ →
      let p := FormalMultilinearSeries.ofScalars A b
      ContDiffAt ℝ (↑(⊤ : ℕ∞)) p.sum x ∧ ∀ k ≤ r, ‖iteratedFDeriv ℝ k p.sum x‖ ≤ K := by
  let g := FormalMultilinearSeries.ofScalars ℝ (fun _ => (1 : ℝ))
  have hg : (ρ : ℝ≥0∞) < g.radius :=
    (by exact_mod_cast hρ : (ρ : ℝ≥0∞) < 1).trans_le (seriesRadius _ (by simp))
  let M (k : ℕ) : ℝ≥0 :=
    ∑' s : (l : ℕ) × {t : Finset (Fin (k + l)) // t.card = l}, ρ ^ s.1
  have hm (k : ℕ) :
      Summable (fun s : (l : ℕ) × {t : Finset (Fin (k + l)) // t.card = l} => ρ ^ s.1) := by
    have hgNorm (n : ℕ) : ‖g n‖₊ = 1 := by
      apply NNReal.eq
      change ‖g n‖ = (1 : ℝ)
      rw [FormalMultilinearSeries.ofScalars_norm, norm_one]
    simpa only [hgNorm, one_mul] using g.changeOriginSeries_summable_aux₂ hg k
  refine ⟨1 + r.factorial * ∑ k ∈ Finset.range (r + 1), (M k : ℝ), by positivity, ?_⟩
  intro A _ _ _ _ b hb x hx p
  have hx' : (‖x‖₊ : ℝ≥0∞) < p.radius :=
    (ENNReal.coe_le_coe.mpr hx).trans_lt
      ((by exact_mod_cast hρ : (ρ : ℝ≥0∞) < 1).trans_le (seriesRadius b hb))
  have hp := (p.hasFPowerSeriesOnBall (zero_le.trans_lt hx')).changeOrigin hx'
  rw [zero_add] at hp
  refine ⟨hp.analyticAt.contDiffAt, fun k hk => ?_⟩
  have hc : ‖p.changeOrigin x k‖₊ ≤ M k := by
    refine (p.nnnorm_changeOrigin_le k hx').trans ?_
    apply Summable.tsum_le_tsum _ (p.changeOriginSeries_summable_aux₂ hx' k) (hm k)
    intro s
    have hpk : ‖p (k + s.1)‖₊ ≤ 1 := by
      change ‖p (k + s.1)‖ ≤ (1 : ℝ)
      rw [FormalMultilinearSeries.ofScalars_norm]
      exact hb _
    simpa using mul_le_mul' hpk (pow_le_pow_left' hx s.1)
  have hd : ‖iteratedFDeriv ℝ k p.sum x‖ ≤ k.factorial * (M k : ℝ) := by
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro v
    rw [hp.iteratedFDeriv_eq_sum_of_completeSpace]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _σ : Equiv.Perm (Fin k), (M k : ℝ) * ∏ i, ‖v i‖ := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [← Equiv.prod_comp σ (fun i => ‖v i‖)]
        exact ((p.changeOrigin x k).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hc) (by positivity))
      _ = _ := by simp [Fintype.card_perm, mul_assoc]
  exact hd.trans (le_add_of_nonneg_of_le zero_le_one
    (mul_le_mul (by exact_mod_cast Nat.factorial_le hk)
      (Finset.single_le_sum (f := fun j => (M j : ℝ)) (fun j _ => (M j).coe_nonneg)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hk))) (M k).coe_nonneg (by positivity)))


private theorem coeffNorm (k : ℕ) : ‖Bg.invSqrtCoeff k‖ ≤ 1 :=
  (Real.norm_of_nonneg (Bg.InverseSqrtPolynomial.proof.1 k).1.le).trans_le
    (Bg.InverseSqrtPolynomial.proof.1 k).2

/-- Binomial covariance factor, extended to all operators by the total series. -/
@[expose] def covarianceFactor {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (C : ℝ) (A₀ : A) : A :=
  (Real.sqrt C)⁻¹ • (A₀ * FormalMultilinearSeries.ofScalarsSum Bg.invSqrtCoeff
    (1 - C⁻¹ • A₀))

private theorem scalarFactor (c C x : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hx : c ≤ x) (hxC : x ≤ C) : covarianceFactor C x = √x := by
  have hC := hc.trans_le hcC
  have hx0 := hc.trans_le hx
  let y : ℝ := 1 - C⁻¹ * x
  have hy : 0 ≤ y := sub_nonneg.mpr (by rw [← div_eq_inv_mul]; exact (div_le_one hC).2 hxC)
  have hy' : y < 1 := sub_lt_self _ (mul_pos (inv_pos.2 hC) hx0)
  let p := FormalMultilinearSeries.ofScalars ℝ Bg.invSqrtCoeff
  have hp : (‖y‖₊ : ℝ≥0∞) < p.radius := by
    apply lt_of_lt_of_le _ (seriesRadius Bg.invSqrtCoeff coeffNorm)
    have : ‖y‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hy] using hy'
    exact_mod_cast this
  have hs := (p.hasSum (mem_eball_zero_iff.2 hp)).tendsto_sum_nat
  let a := (√C)⁻¹ * p.sum y
  have ht : Tendsto (fun N => Bg.invSqrtPolynomial C N x) atTop (𝓝 a) := by
    have hs' := (tendsto_add_atTop_iff_nat 1).2 hs
    simpa only [a, p, y, Function.comp_apply, Bg.invSqrtPolynomial,
      FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, div_eq_inv_mul] using
      hs'.const_mul (√C)⁻¹
  obtain ⟨K, ρ, _, hρ, hρ', hpoly⟩ := Bg.InverseSqrtPolynomial.proof.2 c C hc hcC
  have ha : 0 ≤ a :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds ht fun N => (hpoly N x hx hxC).1.le
  have hlim : Tendsto (fun N => |x * Bg.invSqrtPolynomial C N x ^ 2 - 1|) atTop (𝓝 0) :=
    squeeze_zero (fun _ => abs_nonneg _) (fun N => (hpoly N x hx hxC).2.2) (by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ').const_mul K
      simpa [Function.comp_def] using h.comp (tendsto_add_atTop_nat 1))
  have he : |x * a ^ 2 - 1| = 0 :=
    tendsto_nhds_unique (((ht.pow 2).const_mul x).sub_const 1).abs hlim
  have hmul := congrArg (fun v => x * v) (sub_eq_zero.mp (abs_eq_zero.mp he))
  have hsq : (x * a) ^ 2 = x := by nlinarith only [hmul]
  have hval : covarianceFactor C x = x * a := by
    change (√C)⁻¹ * (x * p.sum y) = x * ((√C)⁻¹ * p.sum y)
    ring
  rw [hval]
  exact (Real.sqrt_sq (mul_nonneg hx0.le ha)).symm.trans (congrArg Real.sqrt hsq)

open Matrix in
/-- On a spectral interval the series is the factor in Mathlib's multivariate Gaussian. -/
theorem covarianceFactor_toEuclideanCLM {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) {P : Matrix I I ℝ}
    (hP : Bg.MatrixInSpectralInterval c C P) :
    covarianceFactor C (toEuclideanCLM (𝕜 := ℝ) (n := I) P) =
      toEuclideanCLM (𝕜 := ℝ) (n := I) (CFC.sqrt P) := by
  let φ := Unitary.conjStarAlgAut ℝ _ hP.1.eigenvectorUnitary
  let ψ := (toEuclideanCLM (𝕜 := ℝ) (n := I)).toAlgEquiv.toAlgHom.comp
    (φ.toAlgEquiv.toAlgHom.comp (diagonalAlgHom (n := I) ℝ))
  let eig := hP.1.eigenvalues
  have hψ (a : I → ℝ) : ψ a = toEuclideanCLM (𝕜 := ℝ) (n := I) (φ (diagonal a)) := rfl
  have hP' : ψ eig = toEuclideanCLM (𝕜 := ℝ) (n := I) P := by
    rw [hψ]
    congr 1
    simpa [φ, eig, Function.comp_def] using hP.1.spectral_theorem.symm
  have heig := Bg.InverseSqrtEstimates.eigenvalue_bounds hP
  have hC := hc.trans_le hcC
  have hpsd : P.PosSemidef :=
    (hP.1.posSemidef_iff_eigenvalues_nonneg.2 (fun i => hc.le.trans (heig i).1))
  have hsqrt : ψ (fun i => √(eig i)) = toEuclideanCLM (𝕜 := ℝ) (n := I) (CFC.sqrt P) := by
    rw [hψ, CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ _ hpsd.nonneg, hP.1.cfc_eq]
    congr 1
    simp [Matrix.IsHermitian.cfc, φ, eig, Function.comp_def, Real.coe_toNNReal',
      max_eq_left (hc.le.trans (heig _).1)]
  let y : I → ℝ := 1 - C⁻¹ • eig
  have hy₀ (i : I) : 0 ≤ y i := by
    change 0 ≤ 1 - C⁻¹ * eig i
    rw [← div_eq_inv_mul]
    exact sub_nonneg.mpr ((div_le_one hC).2 (heig i).2)
  have hy : ‖y‖ < 1 := by
    apply (pi_norm_lt_iff one_pos).2
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hy₀ i)]
    exact sub_lt_self _ (mul_pos (inv_pos.2 hC) (hc.trans_le (heig i).1))
  have hb : (‖y‖₊ : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars (I → ℝ) Bg.invSqrtCoeff).radius :=
    (by exact_mod_cast hy : (‖y‖₊ : ℝ≥0∞) < 1).trans_le
      (seriesRadius Bg.invSqrtCoeff coeffNorm)
  have hs := (FormalMultilinearSeries.ofScalars (I → ℝ) Bg.invSqrtCoeff).hasSum
    (mem_eball_zero_iff.2 hb)
  simp only [FormalMultilinearSeries.ofScalars_apply_eq] at hs
  have hm : HasSum (fun n => Bg.invSqrtCoeff n • ψ y ^ n)
      (ψ (FormalMultilinearSeries.ofScalarsSum Bg.invSqrtCoeff y)) := by
    simpa only [FormalMultilinearSeries.ofScalarsSum, Function.comp_def, map_smul, map_pow] using
      hs.map ψ ψ.toLinearMap.continuous_of_finiteDimensional
  have hsum (i : I) :
      (FormalMultilinearSeries.ofScalarsSum Bg.invSqrtCoeff y) i =
        FormalMultilinearSeries.ofScalarsSum Bg.invSqrtCoeff (y i) := by
    have he := hs.map (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).continuous
    rw [FormalMultilinearSeries.ofScalars_sum_eq Bg.invSqrtCoeff (y i)]
    simpa [FormalMultilinearSeries.ofScalarsSum] using he.tsum_eq.symm
  have he : covarianceFactor C (ψ eig) = ψ (fun i => covarianceFactor C (eig i)) := by
    have hψy : ψ y = 1 - C⁻¹ • ψ eig := by simp [y]
    unfold covarianceFactor
    rw [← hψy, FormalMultilinearSeries.ofScalars_sum_eq, hm.tsum_eq, ← map_mul, ← map_smul]
    congr 1
    funext i
    simp only [Pi.smul_apply, Pi.mul_apply, hsum, y, Pi.sub_apply, Pi.one_apply]
  rw [← hP', he, ← hsqrt]
  congr 1
  funext i
  exact scalarFactor c C (eig i) hc hcC (heig i).1 (heig i).2

end

end SigmaModel.LiftGaussianCompareAnalysis


