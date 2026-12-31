module

public import Phi44.Defs.S7.Reference

/-!
# Level-zero covariance in the conditional mean

We use the fine covariance convention in paper line 647. The matrix calculation
uses the width-one block average from the proof of the reference mass derivative
in `Phi44/Proofs/S7/Ref/MassDerivative.lean`.
-/

open scoped Matrix

namespace Phi44.Proofs

private def refSiteEquiv {P Q : ℕ} (h : P = Q) : TorusSite P ≃ TorusSite Q := by
  subst Q
  exact Equiv.refl _

private theorem refSiteEquiv_apply_cast {P Q : ℕ} [NeZero P] (h : P = Q)
    (y : TorusSite P) (k : Fin 4) :
    refSiteEquiv h y k = ((y k).val : ZMod Q) := by
  subst Q
  exact (ZMod.natCast_zmod_val (y k)).symm

private theorem cdist_eq_zero {P : ℕ} {a b : ZMod P} : cdist a b = 0 ↔ a = b := by
  simp only [cdist, min_eq_zero, ZMod.val_eq_zero, sub_eq_zero, eq_comm (a := b), or_self]

private theorem blockAvg_one (N : ℕ) [NeZero N] :
    blockAvg 1 N = (1 : Matrix (TorusSite (1 * N)) (TorusSite (1 * N)) ℝ).submatrix
      (refSiteEquiv (Nat.one_mul N).symm) id := by
  classical
  ext y x
  have hs : scaleSite 1 y = refSiteEquiv (Nat.one_mul N).symm y := by
    funext k
    simp only [scaleSite, Nat.mul_one, refSiteEquiv_apply_cast]
  have hb : inBlock 1 y x ↔ x = scaleSite 1 y := by
    unfold inBlock torusDistInf
    norm_num only [Nat.cast_one]
    have hzero (n : ℕ) : (n : ℝ) < 1 / 2 ↔ n = 0 := by
      rcases n with _ | n
      · norm_num
      · have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        simp only [Nat.succ_ne_zero, iff_false]
        linarith
    rw [hzero]
    change Finset.univ.sup _ = ⊥ ↔ _
    rw [Finset.sup_eq_bot_iff]
    simp only [Finset.mem_univ, true_implies, Nat.bot_eq_zero, cdist_eq_zero, funext_iff]
  simp only [blockAvg, Matrix.of_apply, hb, hs, Nat.cast_one, one_pow, inv_one,
    Matrix.submatrix_apply, Matrix.one_apply, id_eq, eq_comm]

private theorem compress_one (s K : ℕ) [NeZero s] [NeZero K] (hs : s = 1) (ν u : ℝ) :
    blockAvg s K * (ν • (-laplacian (s * K) * (smoothing (s * K))⁻¹) +
      u • (1 : Matrix (TorusSite (s * K)) (TorusSite (s * K)) ℝ))⁻¹ * (blockAvg s K)ᵀ =
      (ν • (-laplacian K * (smoothing K)⁻¹) +
        u • (1 : Matrix (TorusSite K) (TorusSite K) ℝ))⁻¹ := by
  subst s
  let e := refSiteEquiv (Nat.one_mul K).symm
  have henergy (P Q : ℕ) [NeZero P] [NeZero Q] (h : P = Q) :
      (ν • (-laplacian Q * (smoothing Q)⁻¹) +
        u • (1 : Matrix (TorusSite Q) (TorusSite Q) ℝ)).submatrix
          (refSiteEquiv h) (refSiteEquiv h) =
        ν • (-laplacian P * (smoothing P)⁻¹) + u • 1 := by
    subst Q
    rfl
  rw [blockAvg_one, Matrix.transpose_submatrix, Matrix.transpose_one]
  let G := (ν • (-laplacian (1 * K) * (smoothing (1 * K))⁻¹) +
    u • (1 : Matrix (TorusSite (1 * K)) (TorusSite (1 * K)) ℝ))⁻¹
  change ((1 : Matrix (TorusSite (1 * K)) (TorusSite (1 * K)) ℝ).submatrix e id) * G *
    ((1 : Matrix (TorusSite (1 * K)) (TorusSite (1 * K)) ℝ).submatrix id e) = _
  have hleft := Matrix.one_submatrix_mul e (Equiv.refl _) G
  have hright := Matrix.mul_submatrix_one (Equiv.refl _) e (G.submatrix e id)
  simp only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] at hleft hright
  rw [hleft, hright]
  simp only [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp]
  dsimp only [G]
  rw [← Matrix.inv_submatrix_equiv, henergy]

private theorem refCov_zero_eq (b K : ℕ) [NeZero b] [NeZero K] (ν u : ℝ) :
    refCov b 0 K ν u =
      (ν • (-laplacian K * (smoothing K)⁻¹) +
        u • (1 : Matrix (TorusSite K) (TorusSite K) ℝ))⁻¹ := by
  unfold refCov refEnergy
  simp only [pow_zero, one_pow, div_one, tau, Finset.range_zero, Finset.sum_empty, zero_smul, add_zero]
  exact compress_one (b ^ 0) K (pow_zero b) ν u

/-- The level-zero conditional mean is the fine covariance times the adjoint
block average times the level-m precision (paper line 647). -/
public theorem levels_condMean_energy (b m N : ℕ) [NeZero b] [NeZero N] (ν t : ℝ) :
    condMean b 0 m N ν t =
      (refEnergy b m N ν t)⁻¹ * (blockAvg (b ^ m) N)ᵀ * (refCov b m N ν t)⁻¹ := by
  simp only [condMean, Nat.sub_zero, refCov_zero_eq, refEnergy]

end Phi44.Proofs
