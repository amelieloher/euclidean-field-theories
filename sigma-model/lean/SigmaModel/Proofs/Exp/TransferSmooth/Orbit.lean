module

public import SigmaModel.Proofs.Exp.TransferSmooth.Rotation
public import SigmaModel.Proofs.Exp.TransferSmooth.Jet

/-! Uniform local bounds for the rotating tests in `DensityTransferSmooth` (L1487, L1514). -/

public section

namespace SigmaModel.TransferSmooth

open Filter NormedSpace ObsJets
open scoped Matrix Matrix.Norms.Operator Topology

noncomputable section

variable {ι : Type} [Fintype ι] {n j r : ℕ}

@[expose] def rotationParam (A : Fin j → ι → Skew n) (z : Fin j → ℝ) (i : ι) : SpinEnd n :=
  exp (∑ k, z k • matrixEnd n (A k i))

omit [Fintype ι] in
theorem rotationParam_smooth (A : Fin j → ι → Skew n) (i : ι) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun z => rotationParam A z i) := by
  apply (contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic
    (𝕂 := ℝ) (x : SpinEnd n)).contDiffAt).comp
  exact ContDiff.sum fun k _ =>
    ((ContinuousLinearMap.proj k : (Fin j → ℝ) →L[ℝ] ℝ).contDiff).smul contDiff_const

omit [Fintype ι] in
theorem rotationParam_zero (A : Fin j → ι → Skew n) (i : ι) :
    rotationParam A 0 i = 1 := by
  unfold rotationParam
  have h : (∑ k : Fin j, (0 : ℝ) • matrixEnd n (A k i)) = 0 :=
    Finset.sum_eq_zero fun k _ => by
      exact zero_smul ℝ (matrixEnd n (A k i : Matrix (Fin n) (Fin n) ℝ))
  change exp (∑ k : Fin j, (0 : ℝ) • matrixEnd n (A k i)) = 1
  rw [h, exp_zero]

omit [Fintype ι] in
theorem rotationParam_unitary (A : Fin j → ι → Skew n) (z : Fin j → ℝ) (i : ι) :
    rotationParam A z i ∈ unitary (SpinEnd n) := by
  let S : SpinEnd n := matrixEnd n (↑(∑ k, z k • A k i) : Matrix (Fin n) (Fin n) ℝ)
  have hs : star S = -S := by
    rw [← matrixEnd_star, ← map_neg]
    congr 1
    exact skewAdjoint.mem_iff.mp (∑ k, z k • A k i).property
  let : NormedAlgebra ℚ (SpinEnd n) := NormedAlgebra.restrictScalars ℚ ℝ _
  have he : rotationParam A z i = exp S := by
    simp only [rotationParam, S, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]
  rw [he]
  exact exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr hs)

omit [Fintype ι] in
private theorem rotationParam_unitary_right (A : Fin j → ι → Skew n)
    (z : Fin j → ℝ) (i : ι) : rotationParam A z i * star (rotationParam A z i) = 1 := by
  exact (Unitary.mem_iff.mp (rotationParam_unitary A z i)).2

/-- Recenter the rotation parameters by a smooth logarithm of the relative rotations. -/
theorem exists_relative_rotation (A : Fin j → ι → Skew n) :
    ∃ L : ((Fin j → ℝ) × (Fin j → ℝ)) → (ι → Skew n),
      ContDiffAt ℝ (⊤ : WithTop ℕ∞) L (0, 0) ∧
      (∀ᶠ p in 𝓝 ((0 : Fin j → ℝ), (0 : Fin j → ℝ)), ∀ i,
        exp (matrixEnd n (L p i : Matrix (Fin n) (Fin n) ℝ)) * rotationParam A p.1 i =
          rotationParam A p.2 i) ∧
      ∀ x, L (x, x) = 0 := by
  obtain ⟨log, hl0, hls, hlog⟩ := exists_skewLog n
  let R (p : (Fin j → ℝ) × (Fin j → ℝ)) (i : ι) :=
    rotationParam A p.2 i * star (rotationParam A p.1 i)
  have hR (i : ι) : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p => R p i) := by
    have hstar : ContDiff ℝ (⊤ : WithTop ℕ∞) (star : SpinEnd n → SpinEnd n) := by
      let e := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Amb n) (F := Amb n)
      exact e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
    exact ((rotationParam_smooth A i).comp contDiff_snd).mul
      (hstar.comp ((rotationParam_smooth A i).comp contDiff_fst))
  have hR0 (i : ι) : R (0, 0) i = 1 := by simp [R, rotationParam_zero]
  refine ⟨fun p i => log (R p i), ?_, ?_, ?_⟩
  · apply contDiffAt_pi.mpr
    intro i
    have hls' : ContDiffAt ℝ (⊤ : WithTop ℕ∞) log (R (0, 0) i) := by
      rw [hR0]; exact hls
    exact hls'.comp (0, 0) (hR i).contDiffAt
  · have h (i : ι) : ∀ᶠ p in 𝓝 ((0 : Fin j → ℝ), (0 : Fin j → ℝ)),
        star (R p i) * R p i = 1 →
          exp (matrixEnd n (log (R p i) : Matrix (Fin n) (Fin n) ℝ)) = R p i := by
      have ht : Tendsto (fun p => R p i) (𝓝 (0, 0)) (𝓝 1) :=
        hR0 i ▸ (hR i).continuous.continuousAt
      exact ht.eventually hlog
    filter_upwards [Filter.eventually_all.2 h] with p hp i
    have hr : star (R p i) * R p i = 1 := by
      dsimp [R]
      rw [star_mul, star_star, mul_assoc, ← mul_assoc (star (rotationParam A p.2 i)),
        (Unitary.mem_iff.mp (rotationParam_unitary A p.2 i)).1, one_mul,
        rotationParam_unitary_right]
    rw [hp i hr]
    dsimp [R]
    rw [mul_assoc, (Unitary.mem_iff.mp (rotationParam_unitary A p.1 i)).1, mul_one]
  · intro x
    funext i
    rw [Pi.zero_apply]
    change log (R (x, x) i) = 0
    dsimp [R]
    rw [rotationParam_unitary_right, hl0]

/-- The rotation parameter represented as a linear isometry. -/
@[expose] def rotationIso (A : Fin j → ι → Skew n) (z : Fin j → ℝ) (i : ι) :
    Amb n ≃ₗᵢ[ℝ] Amb n :=
  let S := ∑ k, z k • matrixEnd n (A k i)
  Bg.rotationExpIso S (by
    have hs : star S = -S := by
      have hS : S = matrixEnd n (↑(∑ k, z k • A k i) :
          Matrix (Fin n) (Fin n) ℝ) := by
        simp only [S, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]
      rw [hS, ← matrixEnd_star, ← map_neg]
      congr 1
      exact skewAdjoint.mem_iff.mp (∑ k, z k • A k i).property
    intro u v
    have h := congrArg (fun L : SpinEnd n => inner ℝ u (L v)) hs
    simpa only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      neg_apply, inner_neg_right] using h) 1

omit [Fintype ι] in
theorem rotationIso_apply (A : Fin j → ι → Skew n) (z : Fin j → ℝ) (i : ι) (v : Amb n) :
    rotationIso A z i v = rotationParam A z i v := by
  rw [rotationIso, Bg.rotationExpIso_apply, one_smul]
  rfl

omit [Fintype ι] in
theorem rotationIso_symm_apply (A : Fin j → ι → Skew n) (z : Fin j → ℝ)
    (i : ι) (v : Amb n) :
    (rotationIso A z i).symm v =
      exp (- ∑ k, z k • matrixEnd n (A k i)) v := by
  change exp ((-(1 : ℝ)) • (∑ k, z k • matrixEnd n (A k i))) v = _
  have h : (-1 : ℝ) • (∑ k, z k • matrixEnd n (A k i)) =
      -(∑ k, z k • matrixEnd n (A k i)) :=
    neg_one_smul ℝ (∑ k, z k • matrixEnd n (A k i))
  rw [h]

omit [Fintype ι] in
theorem rotationIso_smooth (A : Fin j → ι → Skew n) (i : ι) (r : ℕ) :
    ContDiff ℝ r (fun z => (rotationIso A z i).toContinuousLinearEquiv.toContinuousLinearMap) := by
  have he : (fun z => (rotationIso A z i).toContinuousLinearEquiv.toContinuousLinearMap) =
      fun z => rotationParam A z i := by
    funext z
    apply ContinuousLinearMap.ext
    intro v
    exact rotationIso_apply A z i v
  rw [he]
  exact (rotationParam_smooth A i).of_le (by simp)

omit [Fintype ι] in
theorem rotationIso_symm_smooth (A : Fin j → ι → Skew n) (i : ι) (r : ℕ) :
    ContDiff ℝ r (fun z =>
      (rotationIso A z i).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  have he : (fun z => (rotationIso A z i).symm.toContinuousLinearEquiv.toContinuousLinearMap) =
      fun z => exp (-∑ k, z k • matrixEnd n (A k i)) := by
    funext z
    apply ContinuousLinearMap.ext
    intro v
    exact rotationIso_symm_apply A z i v
  rw [he]
  apply (contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic
    (𝕂 := ℝ) (x : SpinEnd n)).contDiffAt).comp
  exact (ContDiff.sum fun k _ =>
    ((ContinuousLinearMap.proj k : (Fin j → ℝ) →L[ℝ] ℝ).contDiff).smul contDiff_const).neg

omit [Fintype ι] in
theorem rotationIso_zero (A : Fin j → ι → Skew n) (i : ι) :
    rotationIso A 0 i = LinearIsometryEquiv.refl ℝ (Amb n) := by
  ext v
  rw [rotationIso_apply, rotationParam_zero]
  rfl

end

end SigmaModel.TransferSmooth



