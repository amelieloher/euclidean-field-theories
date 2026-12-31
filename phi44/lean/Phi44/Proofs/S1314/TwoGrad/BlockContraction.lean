module

public import Phi44.Defs.S12.Setup
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
import Phi44.Proofs.S1314.TwoGrad.BlockEnergy
import Phi44.Proofs.S1314.TwoGrad.ForwardCov
import Phi44.Proofs.S1314.TwoGrad.MeanMap

/-!
# Norms of the normalized block sums

The normalized coarse-to-coarse block sum is a coisometry.
For the spin-to-level sum, the Gram matrix is bounded above
by the identity, which still gives a contraction.
-/

open Matrix MeasureTheory Filter
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace Phi44.Proofs.TwoGrad

private theorem stepMean_gram_nonzero (C : ObservationChain) (hb : Odd C.b)
    (n : ℕ) (hn : 0 < n) (h : n ≤ C.M) :
    C.stepMean n h * (C.stepMean n h)ᵀ = ((C.b : ℝ) ^ 2)⁻¹ • 1 := by
  cases n with
  | zero => omega
  | succ n => exact stepMean_mul_transpose C hb n h

private theorem mean_gram (C : ObservationChain) (hb : Odd C.b)
    (e : ℕ) (d : ℕ) (h : (e + 1) + d ≤ C.M + 1) :
    C.meanMap (e + 1) d h * (C.meanMap (e + 1) d h)ᵀ =
      ((C.b : ℝ) ^ d)⁻¹ ^ 2 • 1 := by
  induction d with
  | zero => simp [ObservationChain.meanMap]
  | succ d ih =>
    have hd : (e + 1) + d ≤ C.M := by omega
    let T := C.stepMean ((e + 1) + d) hd
    let S := C.meanMap (e + 1) d (by omega)
    have hT : T * Tᵀ = ((C.b : ℝ) ^ 2)⁻¹ • 1 :=
      stepMean_gram_nonzero C hb _ (by omega) hd
    have hS : S * Sᵀ = ((C.b : ℝ) ^ d)⁻¹ ^ 2 • 1 := ih (by omega)
    change (T * S) * (T * S)ᵀ = _
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc S, hS,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hT, smul_smul]
    congr 1
    have hb' : (C.b : ℝ) ≠ 0 := by exact_mod_cast C.b_pos.ne'
    rw [pow_succ]
    field_simp [hb', pow_ne_zero]
    ring

/-- The normalized average between observation levels has an identity
row Gram matrix, also for the empty chain. -/
public theorem blockSum_gram_eq (C : ObservationChain) (hb : Odd C.b)
    (e d : ℕ) (h : (e + 1) + d ≤ C.M + 1) :
    C.blockSum (e + 1) d h * (C.blockSum (e + 1) d h)ᵀ = 1 := by
  have hb₀ : (0 : ℝ) < C.b := by exact_mod_cast C.b_pos
  have hscale : C.extEll ((e + 1) + d) / C.extEll (e + 1) = ((C.b : ℝ) ^ d) := by
    have he : e + 1 + d = (e + d) + 1 := by omega
    rw [he]
    change (C.b : ℝ) ^ (e + d) / (C.b : ℝ) ^ e = (C.b : ℝ) ^ d
    rw [pow_add, mul_comm, mul_div_cancel_right₀ _ (pow_pos hb₀ _).ne']
  rw [ObservationChain.blockSum, hscale, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    mean_gram C hb, smul_smul, smul_smul]
  rw [show (C.b : ℝ)^d * (C.b : ℝ)^d * (((C.b : ℝ)^d)⁻¹ ^ 2) = 1 from by
    field_simp [(pow_pos hb₀ d).ne'], one_smul]

private theorem cast_spinBlockSum_gram_nonneg {s N L : ℕ} [NeZero s] [NeZero N] [NeZero L]
    (hs : Odd s) (hN : 1 < N) (hL : L = s * N) :
    let B := (s : ℝ) • ((blockAvg s N).submatrix id (castSite hL) * smoothing L)
    0 ≤ 1 - B * Bᵀ := by
  subst L
  dsimp only
  change 0 ≤ 1 - ((s : ℝ) • (blockAvg s N * smoothing (s * N))) *
      (((s : ℝ) • (blockAvg s N * smoothing (s * N)))ᵀ)
  obtain ⟨r, hr⟩ := hs
  have he : s = 2 * r + 1 := by omega
  subst s
  simpa only [Matrix.smul_mul] using (block_gram_order_le (k := 2 * r) hN r rfl).1

/-- Smoothing preserves the contraction bound on a block sum from
the spins. -/
public theorem spinBlockSum_gram_le (C : ObservationChain) (hb : Odd C.b)
    (i : ℕ) (hi : i ≤ C.M) (hN : 1 < C.side i) :
    C.spinBlockSum i hi * (C.spinBlockSum i hi)ᵀ ≤ 1 := by
  rw [← sub_nonneg]
  have he : C.spinBlockSum i hi = ((C.b : ℝ) ^ i) •
      (((blockAvg (C.b ^ i) (C.side i)).submatrix id (castSite (spinSide_eq C i hi))) * smoothing (C.side 0)) :=
    spin_blockSum_eq C hb i hi
  rw [he]
  simpa only [Nat.cast_pow] using cast_spinBlockSum_gram_nonneg (hb.pow (n := i)) hN (spinSide_eq C i hi)

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] in
private theorem square_norm_le (A : Matrix Y Y ℝ) (hA : 0 ≤ A) (hB : A ≤ 1) : ‖A‖ ≤ 1 := by
  have hmap : A ≤ algebraMap ℝ (Matrix Y Y ℝ) 1 := by rwa [map_one]
  exact norm_of_positive_le A 1 zero_le_one hA hmap

private theorem gram_norm_sq (B : Matrix Y X ℝ) : ‖B * Bᵀ‖ = ‖B‖ ^ 2 := by
  have hh : ‖B * Bᴴ‖ = ‖B‖ * ‖B‖ := by
    have hh := l2_opNorm_conjTranspose_mul_self Bᴴ
    rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] at hh
    exact hh
  simpa only [conjTranspose_eq_transpose_of_trivial, pow_two] using hh

/-- A real matrix with row Gram at most one is an (L²) contraction. -/
public theorem real_matrix_norm_le_one (B : Matrix Y X ℝ) (hB : B * Bᵀ ≤ 1) : ‖B‖ ≤ 1 := by
  have hp : (B * Bᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose B
  have hn := square_norm_le (B * Bᵀ) hp.nonneg hB
  rw [gram_norm_sq] at hn
  exact le_of_sq_le_sq (by simpa only [one_pow] using hn) zero_le_one

omit [DecidableEq Y] in
/-- A real Euclidean operator bound also applies to complex vectors,
by splitting into their real and imaginary parts. -/
public theorem matrix_complex_sq_le (B : Matrix Y X ℝ) (u : X → ℂ) {a : ℝ}
    (hB : ‖B‖ ≤ a) :
    (∑ y, ‖∑ x, (B y x : ℂ) * u x‖ ^ 2) ≤ a ^ 2 * ∑ x, ‖u x‖ ^ 2 := by
  have h (u : X → ℝ) :
      (∑ y, ((B *ᵥ u) y) ^ 2) ≤ a ^ 2 * ∑ x, u x ^ 2 := by
    have hOp := (l2_opNorm_mulVec B (WithLp.toLp 2 u)).trans
      (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
    have hb := pow_le_pow_left₀ (norm_nonneg _) hOp 2
    change ‖WithLp.toLp 2 (B *ᵥ u)‖ ^ 2 ≤ (a * ‖WithLp.toLp 2 u‖) ^ 2 at hb
    simpa only [mul_pow, PiLp.norm_sq_eq_of_L2,
      Real.norm_eq_abs, sq_abs] using hb
  have hRe (y : Y) : (∑ x, (B y x : ℂ) * u x).re = (B *ᵥ fun x => (u x).re) y := by
    simp [Complex.re_sum, Complex.mul_re, Matrix.mulVec, dotProduct]
  have hIm (y : Y) : (∑ x, (B y x : ℂ) * u x).im = (B *ᵥ fun x => (u x).im) y := by
    simp [Complex.im_sum, Complex.mul_im, Matrix.mulVec, dotProduct]
  simp only [Complex.sq_norm, Complex.normSq_apply, hRe, hIm, Finset.sum_add_distrib, mul_add, ← pow_two]
  exact add_le_add (h fun x => (u x).re) (h fun x => (u x).im)

end Phi44.Proofs.TwoGrad
