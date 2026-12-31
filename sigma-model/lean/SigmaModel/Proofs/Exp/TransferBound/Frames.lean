module

public import SigmaModel.Proofs.Obs.Jets.RotationCoordinates
public import SigmaModel.Proofs.Obs.Gaussian.Coordinates
public import SigmaModel.Proofs.Bg.Gauss.Jets.Products
public import SigmaModel.Proofs.Bg.Gauss.Jets.Composition

/-!
# Moving tangent frames in DensityTransferBound (L1509–L1514)
-/

public section

namespace SigmaModel.DensityTransferBound

open Bg ObsJets GaussianCoordinates ContinuousLinearMap NormedSpace Matrix
open scoped Matrix Kronecker

noncomputable section

variable {n j : ℕ} {G : Type}

private theorem matrixEnd_skew (A : Skew n) : SpinSkew (matrixEnd n A) := by
  have hA := skewAdjoint.mem_iff.mp A.property
  intro u v
  have h : star (matrixEnd n A) = -matrixEnd n A := by
    rw [← matrixEnd_star, hA, map_neg]
  rw [star_eq_adjoint] at h
  rw [← adjoint_inner_right, h, _root_.neg_apply, inner_neg_right]

/-- The rotation in the moving frame, with the same action as `rotateSpins`. -/
def frameRotation (A : Fin j → G → Skew n) (z : Fin j → ℝ) (x : G) :
    Amb n ≃ₗᵢ[ℝ] Amb n :=
  rotationExpIso (matrixEnd n (∑ i, z i • A i x : Skew n)) (matrixEnd_skew _) 1

theorem frameRotation_apply (A : Fin j → G → Skew n) (z : Fin j → ℝ) (x : G) (q : Amb n) :
    frameRotation A z x q = exp (∑ i, z i • matrixEnd n (A i x)) q := by
  rw [frameRotation, rotationExpIso_apply, one_smul]
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]

theorem frameRotation_spin (A : Fin j → G → Skew n) (z : Fin j → ℝ) (V : Config G n) (x : G) :
    frameRotation A z x (V x : Amb n) = (rotateSpins A z V x : Amb n) := by
  rw [frameRotation_apply, rotateSpins_ambient]

@[simp] theorem frameRotation_zero (A : Fin j → G → Skew n) (x : G) (v : Amb n) :
    frameRotation A 0 x v = v := by
  rw [frameRotation_apply]
  have hz (i : Fin j) : (0 : Fin j → ℝ) i • matrixEnd n (A i x) = 0 := by
    change (0 : ℝ) • matrixEnd n (A i x) = 0
    exact zero_smul ℝ (matrixEnd n (A i x))
  simp only [hz, Finset.sum_const_zero, exp_zero]
  rfl

/-- The linear combination of the rotation directions in the finite parameter space. -/
def frameGenerator (A : Fin j → G → Skew n) (x : G) : (Fin j → ℝ) →L[ℝ] SpinEnd n :=
  ∑ i, (proj i).smulRight (matrixEnd n (A i x))

theorem frameGenerator_apply (A : Fin j → G → Skew n) (x : G) (z : Fin j → ℝ) :
    frameGenerator A x z = ∑ i, z i • matrixEnd n (A i x) := by
  simp [frameGenerator]

theorem frameGenerator_norm (A : Fin j → G → Skew n) (x : G) {u : ℝ} (hu : 0 ≤ u)
    (hA : ∀ i v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖) :
    ‖frameGenerator A x‖ ≤ j * u := by
  unfold frameGenerator
  refine (norm_sum_le (s := Finset.univ)
    (f := fun i : Fin j => (proj i : (Fin j → ℝ) →L[ℝ] ℝ).smulRight (matrixEnd n (A i x)))).trans ?_
  calc
    _ ≤ ∑ _ : Fin j, u := Finset.sum_le_sum fun i _ => by
      apply opNorm_le_bound _ hu
      intro z
      change ‖z i • matrixEnd n (A i x)‖ ≤ u * ‖z‖
      rw [norm_smul]
      have hi : ‖matrixEnd n (A i x)‖ ≤ u := opNorm_le_bound _ hu fun v => by
        simpa only [matrixEnd_apply] using hA i v
      calc
        _ ≤ ‖z i‖ * u := mul_le_mul_of_nonneg_left hi (norm_nonneg _)
        _ ≤ ‖z‖ * u := mul_le_mul_of_nonneg_right (norm_le_pi_norm z i) hu
        _ = _ := mul_comm _ _
    _ = _ := by simp

theorem frameRotation_smooth (A : Fin j → G → Skew n) (x : G) (v : Amb n)
    {r : WithTop ℕ∞} : ContDiff ℝ r (fun z => frameRotation A z x v) := by
  have hExp : ContDiff ℝ r (exp : SpinEnd n → SpinEnd n) :=
    contDiff_iff_contDiffAt.mpr fun y => (exp_analytic (𝕂 := ℝ) y).contDiffAt
  simp only [frameRotation_apply, ← frameGenerator_apply]
  exact (hExp.comp (frameGenerator A x).contDiff).clm_apply contDiff_const

/-- Derivatives of the moving frame, with a factor of the scaled rotation size at
each positive order. The constant depends on the ambient dimension and derivative order. -/
theorem frameRotation_derivative (n r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ} {G : Type} (A : Fin j → G → Skew n) (x : G)
      (v : Amb n) (u : ℝ), 0 ≤ u →
      (∀ i w, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) w‖ ≤ u * ‖w‖) →
      ∀ k ≤ r, ‖iteratedFDeriv ℝ k (fun z => frameRotation A z x v) 0‖ ≤
        C * ‖v‖ * (j * u) ^ k := by
  let C := 1 + ∑ k ∈ Finset.range (r + 1),
    ‖iteratedFDeriv ℝ k (exp : SpinEnd n → SpinEnd n) 0‖
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro j G A x v u hu hA k hk
  have hC : ‖iteratedFDeriv ℝ k (exp : SpinEnd n → SpinEnd n) 0‖ ≤ C :=
    (Finset.single_le_sum (f := fun k => ‖iteratedFDeriv ℝ k (exp : SpinEnd n → SpinEnd n) 0‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
      (le_add_of_nonneg_left zero_le_one)
  let L := frameGenerator A x
  have hL : ‖L‖ ≤ j * u := frameGenerator_norm A x hu hA
  have hExp : ContDiff ℝ k (exp : SpinEnd n → SpinEnd n) :=
    contDiff_iff_contDiffAt.mpr fun y => (exp_analytic (𝕂 := ℝ) y).contDiffAt
  let P : SpinEnd n →L[ℝ] Amb n := apply ℝ (Amb n) v
  have hP : ‖P‖ ≤ ‖v‖ := opNorm_le_bound _ (norm_nonneg _) fun M => by
    simpa only [P, apply_apply, mul_comm] using M.le_opNorm v
  have heq : (fun z => frameRotation A z x v) = P ∘ exp ∘ L := by
    funext z
    simp [frameRotation_apply, L, frameGenerator_apply, P]
  rw [heq]
  have hd := P.norm_iteratedFDeriv_comp_left (hExp.comp L.contDiff).contDiffAt
    (n := k) (x := 0) le_rfl
  refine hd.trans ?_
  rw [L.iteratedFDeriv_comp_right hExp 0 le_rfl, map_zero]
  have hb := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ k (exp : SpinEnd n → SpinEnd n) 0) (fun _ => L)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
  calc
    _ ≤ ‖v‖ * (C * (j * u) ^ k) := by
      apply mul_le_mul hP _ (norm_nonneg _) (norm_nonneg _)
      exact hb.trans (mul_le_mul hC (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity)
        (by dsimp [C]; positivity))
    _ = _ := by ring

/-- Smooth endomorphism coordinates also for the inverse moving frame. -/
theorem inverseFrame_eq_exp (A : Fin j → G → Skew n) (x : G) (z : Fin j → ℝ) :
    (frameRotation A z x).symm.toContinuousLinearEquiv.toContinuousLinearMap =
      exp (-(frameGenerator A x z)) := by
  ext1 v
  change exp ((- (1 : ℝ)) • matrixEnd n (∑ i, z i • A i x : Skew n)) v = _
  rw [show ((-1 : ℝ) • matrixEnd n (∑ i, z i • A i x : Skew n)) =
    -matrixEnd n (∑ i, z i • A i x : Skew n) by
      exact neg_one_smul ℝ (matrixEnd n (∑ i, z i • A i x : Skew n)),
    frameGenerator_apply]
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]

/-- The generator norm controls all inverse-frame derivatives, independently of the site count. -/
theorem inverseFrame_derivative (n r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {j : ℕ} {G : Type} (A : Fin j → G → Skew n) (x : G)
      (u : ℝ), 0 ≤ u →
      (∀ i w, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) w‖ ≤ u * ‖w‖) →
      ContDiff ℝ r
        (fun z => (frameRotation A z x).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      ∧ ∀ k ≤ r, ‖iteratedFDeriv ℝ k
        (fun z => (frameRotation A z x).symm.toContinuousLinearEquiv.toContinuousLinearMap) 0‖ ≤
        C * (j * u) ^ k := by
  let C := 1 + ∑ k ∈ Finset.range (r + 1),
    ‖iteratedFDeriv ℝ k (exp : SpinEnd n → SpinEnd n) 0‖
  refine ⟨C, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _), ?_⟩
  intro j G A x u hu hA
  let L := -frameGenerator A x
  have he : (fun z => (frameRotation A z x).symm.toContinuousLinearEquiv.toContinuousLinearMap) =
      exp ∘ L := by
    funext z
    exact inverseFrame_eq_exp A x z
  have hExp : ContDiff ℝ r (exp : SpinEnd n → SpinEnd n) :=
    contDiff_iff_contDiffAt.mpr fun y => (exp_analytic (𝕂 := ℝ) y).contDiffAt
  have hL : ‖L‖ ≤ j * u := by
    change ‖- frameGenerator A x‖ ≤ j * u
    have he : ‖-frameGenerator A x‖ = ‖frameGenerator A x‖ := opNorm_neg _
    exact he ▸ frameGenerator_norm A x hu hA
  rw [he]
  refine ⟨hExp.comp L.contDiff, fun k hk => ?_⟩
  have hC : ‖iteratedFDeriv ℝ k (exp : SpinEnd n → SpinEnd n) 0‖ ≤ C :=
    (Finset.single_le_sum (f := fun k => ‖iteratedFDeriv ℝ k (exp : SpinEnd n → SpinEnd n) 0‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
      (le_add_of_nonneg_left zero_le_one)
  rw [L.iteratedFDeriv_comp_right hExp 0 (by exact_mod_cast hk), map_zero]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul hC (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity)
    (by dsimp [C]; positivity)

end

end SigmaModel.DensityTransferBound

