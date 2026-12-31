module

public import Phi44.Proofs.S7.Ref.ProfileBlocks
public import Phi44.Proofs.S7.Ref.MassDerivative

/-!
# Splitting the conditional mean into a block average and a noise term

The identity in paper line 675, including the transport of fine tori
and the rescaled mass.
-/

open Matrix
open scoped Matrix

namespace Phi44.Proofs

/-- Site identification between the fine reference torus and the fine
torus reached by blocking through level `i`. -/
@[expose] public def profileFineSiteEquiv {b i m N : ℕ} (hi : i ≤ m) :
    TorusSite (b ^ i * (b ^ (m - i) * N)) ≃ TorusSite (b ^ m * N) :=
  profileSiteEquiv (by rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hi])

private noncomputable def profileEnergyAt (S : ℕ) [NeZero S] (ν μ : ℝ) :
    Matrix (TorusSite S) (TorusSite S) ℝ :=
  ν • (-laplacian S * (smoothing S)⁻¹) + μ • 1

private theorem profile_transport_inverse_mul {ι : Type*} [Fintype ι] {K L : ℕ}
    [NeZero K] [NeZero L] (h : K = L) (T : Matrix ι (TorusSite L) ℝ) (ν μ : ℝ) :
    (profileEnergyAt K ν μ)⁻¹ * (T.submatrix id (profileSiteEquiv h))ᵀ =
      ((profileEnergyAt L ν μ)⁻¹ * Tᵀ).submatrix (profileSiteEquiv h) id := by
  subst L
  simp [profileSiteEquiv, submatrix_id_id]

/-- The block matrix for the whole chain is the product of the two block
matrices at any intermediate level. -/
public theorem profile_blockAvg_pow_composition {b N i m : ℕ} [NeZero b] [NeZero N]
    (hodd : Odd b) (hi : i ≤ m) :
    blockAvg (b ^ (m - i)) N * blockAvg (b ^ i) (b ^ (m - i) * N) =
      (blockAvg (b ^ m) N).submatrix id (profileFineSiteEquiv hi) := by
  have hp : b ^ i * b ^ (m - i) = b ^ m := by rw [← pow_add, Nat.add_sub_of_le hi]
  have h (a : ℕ) (he : b ^ i * b ^ (m - i) = a) :
      (blockAvg (b ^ i * b ^ (m - i)) N).submatrix id
        (profileSiteEquiv (Nat.mul_assoc (b ^ i) (b ^ (m - i)) N).symm) =
      (blockAvg a N).submatrix id (profileSiteEquiv (by rw [← Nat.mul_assoc, he])) := by
    subst a
    rfl
  exact (profile_blockAvg_composition (Odd.pow hodd) (Odd.pow hodd)).trans (h (b ^ m) hp)

/-- Formula for the multilevel conditional mean in terms of the level-zero
kernel and the precision at the coarser end. -/
public theorem condMean_split (b i m N : ℕ) [NeZero b] [NeZero N] (hodd : Odd b) (hi : i ≤ m)
    (ν t : ℝ) :
    condMean b i m N ν t =
      blockAvg (b ^ i) (b ^ (m - i) * N) *
        (condMean b 0 m N ν t).submatrix (profileFineSiteEquiv hi) id +
      tau b i • ((blockAvg (b ^ (m - i)) N)ᵀ * (refCov b m N ν t)⁻¹) := by
  let a := b ^ i
  let s := b ^ (m - i)
  let A := blockAvg a (s * N)
  let T := blockAvg s N
  let U := blockAvg (b ^ m) N
  let P := (refCov b m N ν t)⁻¹
  let μ : ℝ := t / ((b : ℝ) ^ m) ^ 2
  let e := profileFineSiteEquiv (b := b) (N := N) hi
  let G := (profileEnergyAt (a * (s * N)) ν μ)⁻¹
  let G' := (profileEnergyAt (b ^ m * N) ν μ)⁻¹
  have hw : (b : ℝ) ^ i * (b : ℝ) ^ (m - i) = (b : ℝ) ^ m := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  have ht : t / ((b : ℝ) ^ (m - i)) ^ 2 / ((b : ℝ) ^ i) ^ 2 = μ := by
    dsimp only [μ]
    rw [← hw, mul_pow]
    ring
  have he : T * A = U.submatrix id e := profile_blockAvg_pow_composition hodd hi
  have hG : G * (U.submatrix id e)ᵀ = (G' * Uᵀ).submatrix e id :=
    profile_transport_inverse_mul _ U ν μ
  have hP : (G' * Uᵀ * P).submatrix e id = (G' * Uᵀ).submatrix e id * P := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  have hJ : condMean b 0 m N ν t = G' * Uᵀ * P := condMean_zero_eq b m N ν t
  change (A * (refEnergy b i (s * N) ν (t / ((b : ℝ) ^ (m - i)) ^ 2))⁻¹ * Aᵀ + tau b i • 1) *
      Tᵀ * P = A * (condMean b 0 m N ν t).submatrix e id + tau b i • (Tᵀ * P)
  have heG : (refEnergy b i (s * N) ν (t / ((b : ℝ) ^ (m - i)) ^ 2))⁻¹ = G := by
    rw [refEnergy, ht]
    rfl
  rw [hJ, hP, heG]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
  congr 1
  rw [Matrix.mul_assoc (A * G) Aᵀ Tᵀ, ← transpose_mul, he, ← hG]
  simp only [Matrix.mul_assoc]

end Phi44.Proofs
