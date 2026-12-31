module

public import Phi44.Proofs.P1.Couple.CarryRecursion
public import Phi44.Proofs.P1.Couple.LevelPositive
public import Phi44.Proofs.S1011.Cov.ChainMoments
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible

/-! The products of the actual regression matrices telescope to the
covariance-weighted carry of paper line 3306. -/

namespace Phi44.Proofs

open Matrix MeasureTheory

/-- Matrix carrying a spin pairing to level (m), after all regressions up
to that level have been applied. -/
@[expose] public noncomputable def couplingLevelCarry (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (m : ℕ) (hm : m ≤ M) :
    Matrix (TorusSite (levelSide Q b M m)) (TorusSite (levelSide Q b M 0)) ℝ :=
  (covariance_secondMoments (levelLaw b Q M mass g m))⁻¹ *
    (covariance_blockProduct b Q M m hm *
      (smoothing (levelSide Q b M 0) * covariance_secondMoments (spinLaw b Q M mass g)))

/-- The first Gaussian regression gives the initialization of the carry. -/
public theorem coupling_actual_carry_zero (hChain : LevelLawChain.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {C mass g : ℝ} (hg : 0 < g)
    (hmom : SubGaussianMoments b Q M C mass g M)
    (hC : (covariance_secondMoments (spinLaw b Q M mass g)).PosDef) :
    let N := levelSide Q b M 0
    let B := smoothing N
    let S := ((covariance_secondMoments (spinLaw b Q M mass g))⁻¹ + (64 : ℝ) • B)⁻¹
    ((64 : ℝ) • S)ᵀ = couplingLevelCarry b Q M mass g 0 (Nat.zero_le M) := by
  intro N B S
  let C₀ := covariance_secondMoments (spinLaw b Q M mass g)
  have hB : B.PosDef := (referenceMatricesPosDef N).1
  have hS : S.PosDef := (hC.inv.add (hB.smul (by norm_num : (0 : ℝ) < 64))).inv
  have hSsym : Sᵀ = S := hS.isHermitian.isSymm.eq
  have h := coupling_first_carry_matrix C₀ B hC hB
  have h₀ := covariance_level_zero_moments hChain hg (covariance_subGaussian_L2 hmom).2
  change covariance_secondMoments (levelLaw b Q M mass g 0) = B * C₀ * Bᵀ + (64 : ℝ)⁻¹ • B at h₀
  rw [hB.isHermitian.isSymm.eq] at h₀
  rw [Matrix.transpose_smul, hSsym, couplingLevelCarry, h₀, covariance_blockProduct, Matrix.one_mul]
  exact h

end Phi44.Proofs
