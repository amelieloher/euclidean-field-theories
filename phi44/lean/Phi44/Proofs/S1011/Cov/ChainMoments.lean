module

public import Phi44.Proofs.S1011.Cov.LevelMoments
import Phi44.Proofs.Foundations.S7.RefMat.BlockAverage

/-! The covariance matrix after iterating the finite-torus observation chain (paper lines 3065–3070). -/

namespace Phi44.Proofs

open Matrix MeasureTheory
open scoped Matrix

/-- The composite block map from level zero to level `m` on a torus of depth `M`. -/
@[expose] public noncomputable def covariance_blockProduct (b Q M : ℕ) [NeZero b] [NeZero Q] :
    (m : ℕ) → m ≤ M → Matrix (TorusSite (levelSide Q b M m)) (TorusSite (levelSide Q b M 0)) ℝ
  | 0, _ => 1
  | m + 1, hm =>
    blockAvg b (levelSide Q b M (m + 1)) *
      (covariance_blockProduct b Q M m (Nat.le_of_succ_le hm)).submatrix
        (siteCast (levelSide_succ Q b M m hm).symm) id

private theorem tau_succ (b m : ℕ) : tau b (m + 1) = ((b : ℝ) ^ 2)⁻¹ * tau b m + 1 := by
  simp only [tau, Finset.sum_range_succ', pow_zero, pow_succ', Finset.mul_sum]

/-- At every level the propagated first-observation covariance receives the isotropic
contribution `τ_m I` from all later noises. -/
public theorem covariance_chain_moments (h : LevelLawChain.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (ho : Odd b)
    (hI : ∀ m ≤ M, ∀ x : TorusSite (levelSide Q b M m),
      MemLp (fun φ => φ x) 2 (levelLaw b Q M mass g m))
    (hspin : ∀ x : TorusSite (levelSide Q b M 0), MemLp (fun φ => φ x) 2 (spinLaw b Q M mass g))
    (m : ℕ) (hm : m ≤ M) :
    let T := covariance_blockProduct b Q M m hm
    let B := smoothing (levelSide Q b M 0)
    covariance_secondMoments (levelLaw b Q M mass g m) =
      T * (B * covariance_secondMoments (spinLaw b Q M mass g) * Bᵀ + (64 : ℝ)⁻¹ • B) * Tᵀ +
        tau b m • 1 := by
  induction m with
  | zero =>
    simp only [covariance_blockProduct, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
      tau, Finset.range_zero, Finset.sum_empty, zero_smul, add_zero]
    exact covariance_level_zero_moments h hg hspin
  | succ m ih =>
    let N := levelSide Q b M (m + 1)
    let e := siteCast (levelSide_succ Q b M m hm).symm
    let A := blockAvg b N
    let P := covariance_blockProduct b Q M m (Nat.le_of_succ_le hm)
    let B := smoothing (levelSide Q b M 0)
    let S := B * covariance_secondMoments (spinLaw b Q M mass g) * Bᵀ + (64 : ℝ)⁻¹ • B
    change covariance_secondMoments (levelLaw b Q M mass g (m + 1)) =
      (A * P.submatrix e id) * S * (A * P.submatrix e id)ᵀ + tau b (m + 1) • 1
    have hprev : covariance_secondMoments (levelLaw b Q M mass g m) =
        P * S * Pᵀ + tau b m • 1 := ih (Nat.le_of_succ_le hm)
    have hnext : covariance_secondMoments (levelLaw b Q M mass g (m + 1)) =
        A * (covariance_secondMoments (levelLaw b Q M mass g m)).submatrix e e * Aᵀ + 1 :=
      covariance_level_succ_moments h hg hm (hI m (Nat.le_of_succ_le hm))
    have hdet : (P * S * Pᵀ).submatrix e e = P.submatrix e id * S * (P.submatrix e id)ᵀ := by
      rw [Matrix.transpose_submatrix]
      change _ = (P.submatrix e (Equiv.refl _) * S.submatrix (Equiv.refl _) (Equiv.refl _)) *
        Pᵀ.submatrix (Equiv.refl _) e
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rw [hnext, hprev]
    change A * ((P * S * Pᵀ).submatrix e e +
        tau b m • (1 : Matrix (TorusSite (levelSide Q b M m)) _ ℝ).submatrix e e) * Aᵀ + 1 = _
    rw [Matrix.submatrix_one_equiv, hdet, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul,
      add_assoc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      show A * Aᵀ = ((b : ℝ) ^ 2)⁻¹ • 1 from blockAvgMulTranspose b ho N, smul_smul, tau_succ]
    simp only [Matrix.mul_assoc, add_smul, one_smul, mul_comm (tau b m)]

end Phi44.Proofs
