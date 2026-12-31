module

public import Phi44.Proofs.S1011.Cov.LevelMoments
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible

/-! The Gaussian observational noise makes the level moment matrices strictly
positive, as needed for the inverses in paper lines 3285–3291. -/

namespace Phi44.Proofs

open Matrix MeasureTheory

private theorem secondMoments_posSemidef {X : Type*} [Fintype X]
    (μ : Measure (X → ℝ)) (h : ∀ i : X, MemLp (fun z => z i) 2 μ) :
    (covariance_secondMoments μ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w => ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, covariance_secondMoments,
      mul_comm]
  · have hi (i j : X) : Integrable (fun z => w i * (w j * (z i * z j))) μ :=
      (((h i).integrable_mul (h j)).const_mul _).const_mul _
    have hq : star w ⬝ᵥ (covariance_secondMoments μ *ᵥ w) = ∫ z, (w ⬝ᵥ z) ^ 2 ∂μ := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, covariance_secondMoments,
        Finset.mul_sum, pow_two, Finset.sum_mul]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
        (hi i j).congr (Filter.Eventually.of_forall fun z => by ring)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => (hi i j).congr
        (Filter.Eventually.of_forall fun z => by ring))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (fun z : X → ℝ => w j * z j * (w i * z i)) =
        (fun z => w i * (w j * (z i * z j))) by funext z; ring,
        integral_const_mul, integral_const_mul]
      ring
    rw [hq]
    exact integral_nonneg fun _ => sq_nonneg _

/-- At level zero the noise covariance is (B/64); at the later levels
the standard noise adds the identity. -/
public theorem coupling_level_secondMoments_posDef (h : LevelLawChain.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {C mass g : ℝ} (hg : 0 < g)
    (hmom : SubGaussianMoments b Q M C mass g M) (m : ℕ) (hm : m ≤ M) :
    (covariance_secondMoments (levelLaw b Q M mass g m)).PosDef := by
  obtain ⟨hl, hspin⟩ := covariance_subGaussian_L2 hmom
  cases m with
  | zero =>
    let B := smoothing (levelSide Q b M 0)
    have hB : B.PosDef := (referenceMatricesPosDef (levelSide Q b M 0)).1
    have hc : (covariance_secondMoments (spinLaw b Q M mass g)).PosSemidef :=
      secondMoments_posSemidef _ hspin
    rw [covariance_level_zero_moments h hg hspin]
    have hS := hc.mul_mul_conjTranspose_same B
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hS
    exact Matrix.PosDef.posSemidef_add hS (hB.smul (by norm_num : (0 : ℝ) < (64 : ℝ)⁻¹))
  | succ m =>
    rw [covariance_level_succ_moments h hg hm (hl m (Nat.le_of_succ_le hm))]
    have hc := (secondMoments_posSemidef _ (hl m (Nat.le_of_succ_le hm))).submatrix
      (siteCast (levelSide_succ Q b M m hm).symm)
    have hS := hc.mul_mul_conjTranspose_same (blockAvg b (levelSide Q b M (m + 1)))
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hS
    exact Matrix.PosDef.posSemidef_add hS Matrix.PosDef.one

end Phi44.Proofs
