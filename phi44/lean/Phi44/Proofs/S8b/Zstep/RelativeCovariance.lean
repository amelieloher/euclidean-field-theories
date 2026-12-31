module

public import Phi44.Defs.S7.Reference
public import Mathlib.Analysis.Matrix.Order
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible

/-!
# Relative covariance bounds for the change of stiffness (paper line 2241)

The comparison follows directly from the initial massive precision matrix.
It uses the same relative control as the modewise estimate in the paper.
-/

open Filter Matrix
open scoped MatrixOrder Topology

namespace Phi44.Proofs

private theorem zstep_base_precision_nonneg (b N : ℕ) [NeZero b] [NeZero N] :
    (-laplacian N * (smoothing N)⁻¹).PosSemidef := by
  let L := -laplacian N * (smoothing N)⁻¹
  have hc : Continuous (fun t : ℝ => L + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) := by
    fun_prop
  have hlim : Tendsto (fun t : ℝ => L + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ))
      (𝓝[>] 0) (𝓝 L) := by
    have hh := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [zero_smul, add_zero] using hh
  apply Matrix.posSemidef_is_closed.mem_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hh := ((referenceMatricesPosDef N).2 b 0 1 t zero_lt_one ht).1.posSemidef
  have htransport (K K' : ℕ) [NeZero K] [NeZero K'] (e : K = K')
      (h : (-laplacian K * (smoothing K)⁻¹ + t • 1).PosSemidef) :
      (-laplacian K' * (smoothing K')⁻¹ + t • 1).PosSemidef := by
    subst K'
    exact h
  apply htransport (b ^ 0 * N) N (by simp)
  simpa only [refEnergy, pow_zero, one_pow, div_one, one_smul] using hh

private theorem zstep_inverse_order {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) (h : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  apply Matrix.le_iff.mpr
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hA.inv.isHermitian.sub hB.inv.isHermitian)
  intro x
  let y := B⁻¹ *ᵥ x
  let z := A⁻¹ *ᵥ x
  have hAx : A *ᵥ z = x := by
    change A *ᵥ (A⁻¹ *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
      Matrix.one_mulVec]
  have hBy : B *ᵥ y = x := by
    change B *ᵥ (B⁻¹ *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit),
      Matrix.one_mulVec]
  have hAy : z ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ x := by
    rw [← hAx, ← dotProduct_transpose_mulVec A z y]
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hA.isHermitian.eq]
  have h₁ := hA.posSemidef.dotProduct_mulVec_nonneg (z - y)
  have h₂ := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg y
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hAx, hBy, hAy] at h₁ h₂ ⊢
  change 0 ≤ x ⬝ᵥ z - x ⬝ᵥ y
  rw [dotProduct_comm x z, dotProduct_comm x y]
  linarith only [h₁, h₂]

/-- Congruence preserves matrix order, including for rectangular matrices. -/
public theorem zstep_push_cov_order {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (T : Matrix κ ι ℝ) {A B : Matrix ι ι ℝ} (h : A ≤ B) :
    T * A * Tᵀ ≤ T * B * Tᵀ := by
  rw [Matrix.le_iff] at h ⊢
  have hh := h.mul_mul_conjTranspose_same T
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul] using hh

/-- Between two stiffnesses in ([1/2,2]), there is a uniform relative
covariance bound independent of side, depth and mass. -/
public theorem zstep_reference_covariance_order (b N : ℕ) [NeZero b] [NeZero N] (m : ℕ)
    {t a c : ℝ} (ht : 0 < t) (ha : a ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hac : a ≤ c) :
    ((1 + 2 * (c - a))⁻¹ : ℝ) • refCov b m N a t ≤ refCov b m N c t ∧
      refCov b m N c t ≤ refCov b m N a t := by
  let I := TorusSite (b ^ m * N)
  let L : Matrix I I ℝ := -laplacian (b ^ m * N) * (smoothing (b ^ m * N))⁻¹
  let s := t / ((b : ℝ) ^ m) ^ 2
  let q := 1 + 2 * (c - a)
  let T := blockAvg (b ^ m) N
  let A := refEnergy b m N a t
  let B := refEnergy b m N c t
  have hq : 1 ≤ q := by dsimp [q]; linarith
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hai : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  have haP := (referenceMatricesPosDef N).2 b m a t hai ht
  have hcP := (referenceMatricesPosDef N).2 b m c t (hai.trans_le hac) ht
  have hL : L.PosSemidef := zstep_base_precision_nonneg b _
  have hs : 0 ≤ s := div_nonneg ht.le (sq_nonneg _)
  have hlo : A ≤ B := by
    rw [Matrix.le_iff]
    have he : B - A = (c - a) • L := by
      change c • L + s • (1 : Matrix I I ℝ) - (a • L + s • 1) = _
      module
    rw [he]
    exact hL.smul (sub_nonneg.mpr hac)
  have hhi : B ≤ q • A := by
    rw [Matrix.le_iff]
    have he : q • A - B = (q * a - c) • L + ((q - 1) * s) • (1 : Matrix I I ℝ) := by
      change q • (a • L + s • (1 : Matrix I I ℝ)) - (c • L + s • 1) = _
      module
    rw [he]
    have hcoeff : 0 ≤ q * a - c := by
      dsimp [q]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hac)
        (show 0 ≤ 2 * a - 1 by linarith [ha.1])]
    exact (hL.smul hcoeff).add (Matrix.PosSemidef.one.smul (mul_nonneg (sub_nonneg.mpr hq) hs))
  have hiLo : q⁻¹ • A⁻¹ ≤ B⁻¹ := by
    have hh := zstep_inverse_order hcP.1 (haP.1.smul hq₀) hhi
    let : Invertible q := invertibleOfNonzero hq₀.ne'
    rw [Matrix.inv_smul A q ((Matrix.isUnit_iff_isUnit_det A).mp haP.1.isUnit), invOf_eq_inv] at hh
    exact hh
  have hτ : 0 ≤ tau b m := Finset.sum_nonneg fun _ _ => by positivity
  have hτ' : q⁻¹ * tau b m ≤ tau b m :=
    mul_le_of_le_one_left hτ (inv_le_one_of_one_le₀ hq)
  have hn : (q⁻¹ * tau b m) • (1 : Matrix (TorusSite N) (TorusSite N) ℝ) ≤ tau b m • 1 := by
    rw [Matrix.le_iff, ← sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hτ')
  constructor
  · have hh := add_le_add (zstep_push_cov_order T hiLo) hn
    simpa only [refCov, T, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul] using hh
  · have hh := zstep_push_cov_order T (zstep_inverse_order haP.1 hcP.1 hlo)
    exact add_le_add hh le_rfl

end Phi44.Proofs
