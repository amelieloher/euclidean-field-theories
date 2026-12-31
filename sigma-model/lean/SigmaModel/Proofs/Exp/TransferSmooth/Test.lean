module

public import SigmaModel.Proofs.Exp.TransferSmooth.Orbit
public import SigmaModel.Proofs.Exp.TransferSmooth.Jet
public import SigmaModel.Statements.Exp.Weights

/-! Uniform local rotation derivatives of the tests in `DensityTransferSmooth` (L1487, L1514). -/

public section

namespace SigmaModel.TransferSmooth

open ObsJets Filter NormedSpace
open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section

variable {ι : Type} [Fintype ι] {n r : ℕ} {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem euclidean_norm_le (a : Fin n → ℝ) :
    ‖WithLp.toLp 2 a‖ ≤ (n + 1 : ℝ) * ‖a‖ := by
  have hs : ∑ i, a i ^ 2 ≤ (n : ℝ) * ‖a‖ ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin n, ‖a‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        simpa only [Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (norm_nonneg (a i)) (norm_le_pi_norm a i) 2
      _ = _ := by simp [nsmul_eq_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  rw [mul_pow]
  nlinarith only [hs, mul_nonneg
    (show 0 ≤ (n + 1 : ℝ) ^ 2 - n by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    (sq_nonneg ‖a‖)]

private theorem skew_action_le (A : Skew n) (v : Amb n) :
    ‖Matrix.toEuclideanLin (A : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ (n + 1 : ℝ) * ‖A‖ * ‖v‖ := by
  have hv : ‖v.ofLp‖ ≤ ‖v‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
    exact fun i => PiLp.norm_apply_le v i
  have h := Matrix.linfty_opNorm_mulVec (A : Matrix (Fin n) (Fin n) ℝ) v.ofLp
  change ‖WithLp.toLp 2 ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ v.ofLp)‖ ≤ _
  calc
    _ ≤ (n + 1 : ℝ) * ‖(A : Matrix (Fin n) (Fin n) ℝ) *ᵥ v.ofLp‖ :=
      euclidean_norm_le _
    _ ≤ (n + 1 : ℝ) * (‖A‖ * ‖v‖) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact h.trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
    _ = _ := by ring

@[expose] def skewScale (n : ℕ) (u : ℝ) : ℝ := u / (n + 1)

/-- Bound the full jet in the finite-dimensional space of skew fields by mixed tests. -/
theorem finite_skew_jet (u C : ℝ) (hu : 0 < u) (hC : 0 ≤ C)
    (F : (ι → Skew n) → W)
    (hs : ∀ j (A : Fin j → ι → Skew n),
      ContDiffAt ℝ r (fun z : Fin j → ℝ => F (∑ i, z i • A i)) 0)
    (hb : ∀ j ≤ r, ∀ A : Fin j → ι → Skew n,
      (∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖) →
      ‖iteratedFDeriv ℝ j (fun z : Fin j → ℝ => F (∑ i, z i • A i)) 0
        (fun i => Pi.single i 1)‖ ≤ C) :
    ContDiffAt ℝ r F 0 ∧ ∀ j ≤ r, ‖iteratedFDeriv ℝ j F 0‖ ≤ C * max 1 (skewScale n u)⁻¹ ^ r := by
  let b := skewScale n u
  have hbpos : 0 < b := div_pos hu (by positivity)
  have hbm : b * (n + 1 : ℝ) = u := div_mul_cancel₀ _ (by positivity)
  have hf := smooth_of_linear_tests r F hs
  refine ⟨hf, fun j hj => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  have hscaled : ContDiffAt ℝ j (fun z : ι → Skew n => F (b • z)) 0 := by
    apply (show ContDiffAt ℝ j F (b • (0 : ι → Skew n)) from by simpa using hf.of_le hj').comp
    exact contDiffAt_id.const_smul _
  have hbound : ‖iteratedFDeriv ℝ j (fun z : ι → Skew n => F (b • z)) 0‖ ≤ C := by
    apply norm_iteratedFDeriv_of_mixed hscaled hC
    intro v hv
    have he (z : Fin j → ℝ) : b • (∑ i, z i • v i) = ∑ i, z i • (b • v i) := by
      simp only [Finset.smul_sum, smul_comm b (z _)]
    have hh := hb j hj (fun i => b • v i) (by
      intro i y w
      have hnorm : ‖v i y‖ ≤ 1 := (norm_le_pi_norm (v i) y).trans (hv i)
      have hm := skew_action_le (v i y) w
      rw [Pi.smul_apply, Submodule.coe_smul, map_smul, LinearMap.smul_apply, norm_smul,
        Real.norm_of_nonneg hbpos.le]
      calc
        _ ≤ b * ((n + 1 : ℝ) * ‖v i y‖ * ‖w‖) := mul_le_mul_of_nonneg_left hm hbpos.le
        _ = u * ‖v i y‖ * ‖w‖ := by rw [← mul_assoc, ← mul_assoc, hbm]
        _ ≤ _ := by gcongr; exact mul_le_of_le_one_right hu.le hnorm)
    simpa only [he] using hh
  apply multilinear_norm_le (by positivity)
  intro v hv
  have hp : ∏ i, ‖v i‖ ≤ 1 := by
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg (v i)) (fun i _ => hv i)
  have h := (ContinuousMultilinearMap.le_opNorm
    (iteratedFDeriv ℝ j (fun z : ι → Skew n => F (b • z)) 0) v).trans
      (mul_le_mul hbound hp
        (by positivity) hC)
  rw [mul_one, iterated_smul_precomp b (hf.of_le hj') v, norm_smul,
    Real.norm_of_nonneg (pow_nonneg hbpos.le _)] at h
  have h' : ‖iteratedFDeriv ℝ j F 0 v‖ ≤ C * b⁻¹ ^ j := by
    calc
      _ ≤ C / b ^ j := (le_div_iff₀ (pow_pos hbpos _)).mpr (by simpa [mul_comm] using h)
      _ = _ := by rw [div_eq_mul_inv, inv_pow]
  refine h'.trans (mul_le_mul_of_nonneg_left ?_ hC)
  calc
    b⁻¹ ^ j ≤ max 1 b⁻¹ ^ j := by gcongr; exact le_max_right _ _
    _ ≤ _ := pow_le_pow_right₀ (le_max_left _ _) hj

end

end SigmaModel.TransferSmooth


