module

public import Phi44.Proofs.P1.Couple.ActualCarry
public import Phi44.Proofs.P1.Couple.ObservationLinks
import Phi44.Proofs.P1.Couple.BackwardStep

/-! Block observations written on the original fine coordinate type,
as used to compose the links in paper lines 3287–3306. -/

namespace Phi44.Proofs

open Matrix MeasureTheory

private theorem cast_symm {N N' : ℕ} (h : N = N') :
    (siteCast h).symm = siteCast h.symm := by subst N'; rfl

/-- Block matrix on the native site types of the two neighboring levels. -/
@[expose] public noncomputable def couplingLevelBlock (b Q M : ℕ) [NeZero b] [NeZero Q]
    (m : ℕ) (hm : m + 1 ≤ M) :
    Matrix (TorusSite (levelSide Q b M (m + 1))) (TorusSite (levelSide Q b M m)) ℝ :=
  (blockAvg b (levelSide Q b M (m + 1))).submatrix id (siteCast (levelSide_succ Q b M m hm))

/-- The coordinate law of the next observation with the block acting
directly on the original fine coordinate type. -/
public theorem coupling_level_observation_law (hChain : LevelLawChain.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (m : ℕ) (hm : m + 1 ≤ M) :
    let T := couplingLevelBlock b Q M m hm
    let N := levelSide Q b M (m + 1)
    levelLaw b Q M mass g (m + 1) =
      ((levelLaw b Q M mass g m).prod (stdGaussianField (TorusSite N))).map
        (fun p => T *ᵥ p.1 + p.2) := by
  intro T N
  let e := siteCast (levelSide_succ Q b M m hm)
  let f (z : TorusField (levelSide Q b M m)) := z ∘ e.symm
  let obs (p : TorusField (b * N) × TorusField N) := blockAvg b N *ᵥ p.1 + p.2
  have hf : Measurable f := Measurable.of_eval fun i => measurable_pi_apply (e.symm i)
  have ho : Measurable obs := ((coupling_mulVec_measurable (blockAvg b N)).comp measurable_fst).add measurable_snd
  rw [(hChain b Q M mass g hg).2.2.2.2 m hm]
  change (((levelLaw b Q M mass g m).map f).prod (stdGaussianField (TorusSite N))).map obs = _
  have hμ : IsProbabilityMeasure (levelLaw b Q M mass g m) :=
    ((hChain b Q M mass g hg).2.1.1 m (Nat.le_of_succ_le hm)).isProbabilityMeasure
  have hξ : IsProbabilityMeasure (stdGaussianField (TorusSite N)) := by
    unfold stdGaussianField
    infer_instance
  have hProd := Measure.map_prod_map (levelLaw b Q M mass g m)
    (stdGaussianField (TorusSite N)) hf (measurable_id (α := TorusField N))
  simp only [Measure.map_id] at hProd
  rw [hProd, Measure.map_map ho (hf.prodMap measurable_id)]
  congr 1
  funext p
  change blockAvg b N *ᵥ f p.1 + p.2 = T *ᵥ p.1 + p.2
  rw [show T = (blockAvg b N).submatrix id e from rfl, Matrix.submatrix_mulVec_equiv]
  rfl

/-- The covariance recursion uses the same matrix on native coordinate types. -/
public theorem coupling_level_observation_covariance (hChain : LevelLawChain.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {C mass g : ℝ} (hg : 0 < g)
    (hmom : SubGaussianMoments b Q M C mass g M) (m : ℕ) (hm : m + 1 ≤ M) :
    let T := couplingLevelBlock b Q M m hm
    let S := covariance_secondMoments (levelLaw b Q M mass g m)
    covariance_secondMoments (levelLaw b Q M mass g (m + 1)) = T * S * Tᵀ + 1 := by
  intro T S
  let e := siteCast (levelSide_succ Q b M m hm)
  let A := blockAvg b (levelSide Q b M (m + 1))
  have h := covariance_level_succ_moments hChain hg hm ((covariance_subGaussian_L2 hmom).1 m
    (Nat.le_of_succ_le hm))
  change _ = A * S.submatrix (siteCast (levelSide_succ Q b M m hm).symm)
    (siteCast (levelSide_succ Q b M m hm).symm) * Aᵀ + 1 at h
  rw [show siteCast (levelSide_succ Q b M m hm).symm = e.symm from (cast_symm _).symm] at h
  rw [h, show T = A.submatrix id e from rfl, Matrix.transpose_submatrix]
  have h₁ : A.submatrix id e * S = (A * S.submatrix e.symm e.symm).submatrix id e := by
    rw [← Matrix.submatrix_mul_equiv A (S.submatrix e.symm e.symm) id e e]
    congr 1
    ext x y
    simp [Matrix.submatrix_apply]
  rw [h₁, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

private theorem block_product_succ {b Q M : ℕ} [NeZero b] [NeZero Q] {m : ℕ} (hm : m + 1 ≤ M) :
    covariance_blockProduct b Q M (m + 1) hm = couplingLevelBlock b Q M m hm *
      covariance_blockProduct b Q M m (Nat.le_of_succ_le hm) := by
  let e := siteCast (levelSide_succ Q b M m hm)
  let A := blockAvg b (levelSide Q b M (m + 1))
  let F := covariance_blockProduct b Q M m (Nat.le_of_succ_le hm)
  change A * F.submatrix (siteCast (levelSide_succ Q b M m hm).symm) id = A.submatrix id e * F
  rw [show siteCast (levelSide_succ Q b M m hm).symm = e.symm from (cast_symm _).symm]
  have hh := Matrix.submatrix_mul_equiv A (F.submatrix e.symm id) id e id
  rw [Matrix.submatrix_id_id] at hh
  rw [← hh]
  congr 1
  ext x y
  simp [Matrix.submatrix_apply]

/-- Covariance-weighted carry recursion on the native level coordinates. -/
public theorem coupling_level_block_carry (hChain : LevelLawChain.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {C mass g : ℝ} (hg : 0 < g)
    (hmom : SubGaussianMoments b Q M C mass g M) (m : ℕ) (hm : m + 1 ≤ M) :
    let T := couplingLevelBlock b Q M m hm
    let S := covariance_secondMoments (levelLaw b Q M mass g m)
    let A := (S⁻¹ + Tᵀ * T)⁻¹ * Tᵀ
    Aᵀ * couplingLevelCarry b Q M mass g m (Nat.le_of_succ_le hm) =
      couplingLevelCarry b Q M mass g (m + 1) hm := by
  intro T S A
  let F := covariance_blockProduct b Q M m (Nat.le_of_succ_le hm) *
    (smoothing (levelSide Q b M 0) * covariance_secondMoments (spinLaw b Q M mass g))
  have hS := coupling_level_secondMoments_posDef hChain hg hmom m (Nat.le_of_succ_le hm)
  change Aᵀ * (S⁻¹ * F) = _
  refine (coupling_extend_carry_matrix S T F hS).trans ?_
  have h := coupling_level_observation_covariance hChain hg hmom m hm
  change covariance_secondMoments (levelLaw b Q M mass g (m + 1)) = T * S * Tᵀ + 1 at h
  rw [couplingLevelCarry, h, block_product_succ]
  change _ = (T * S * Tᵀ + 1)⁻¹ * ((T * covariance_blockProduct b Q M m _) * _)
  congr 1
  exact (Matrix.mul_assoc T _ _).symm

end Phi44.Proofs
