module

public import Phi44.Defs.S12.Setup
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Phi44.Proofs.S1314.TwoGrad.MeanMap
import Phi44.Proofs.S1314.TwoGrad.BlockEnergy

/-!
# Gram matrix of the spin-to-level block sum

This is the operator norm bound for the actual `B_i` of
(e.average2), used at paper line 5311.
-/

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace Phi44.Proofs.TwoGrad

private theorem cast_block_gram {s N L : ℕ} [NeZero s] [NeZero N] [NeZero L]
    (hs : Odd s) (hN : 1 < N) (hL : L = s * N) :
    let B := (s : ℝ) • ((blockAvg s N).submatrix id (castSite hL) * smoothing L)
    ‖B * Bᵀ - 1‖ ≤ (1 : ℝ) / (2 * s) := by
  subst L
  dsimp only
  change ‖((s : ℝ) • (blockAvg s N * smoothing (s * N))) *
      (((s : ℝ) • (blockAvg s N * smoothing (s * N)))ᵀ) - 1‖ ≤ _
  obtain ⟨r, hr⟩ := hs
  have he : s = 2 * r + 1 := by omega
  subst s
  simpa only [Matrix.smul_mul] using block_gram_norm_le (k := 2 * r) hN r rfl

/-- Smoothing changes the normalized spin block Gram matrix by at
most half the reciprocal of its width. -/
public theorem spinBlockSum_gram_norm_le (C : ObservationChain) (hb : Odd C.b)
    (i : ℕ) (hi : i ≤ C.M) (hN : 1 < C.side i) :
    ‖C.spinBlockSum i hi * (C.spinBlockSum i hi)ᵀ - 1‖ ≤
      (1 : ℝ) / (2 * (C.b : ℝ) ^ i) := by
  have he : C.spinBlockSum i hi =
      ((C.b : ℝ) ^ i) •
        (((blockAvg (C.b ^ i) (C.side i)).submatrix id (castSite (spinSide_eq C i hi))) *
          smoothing (C.side 0)) := spin_blockSum_eq C hb i hi
  rw [he]
  simpa only [Nat.cast_pow] using cast_block_gram (hb.pow (n := i)) hN (spinSide_eq C i hi)

end Phi44.Proofs.TwoGrad
