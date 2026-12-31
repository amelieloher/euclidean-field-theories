module

public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.Foundations.Fnd.Fourier.Block
import Mathlib.Tactic.FieldSimp

/-!
# The wave of a block-averaged field

The Fourier identity in paper line 643, normalized for the waves of
line 2476. This is the deterministic block part of `e.waves` (line 2618).
-/

open scoped Matrix

namespace Phi44.Proofs

/-- The fine grid index (j+Nk) of an alias over the coarse momentum (j). -/
@[expose] public def exportsAliasIndex {s N : ℕ} (j : TorusSite N)
    (k : Fin 4 → Fin s) : TorusSite (s * N) := fun c =>
  (((j c).val + N * (k c : ℕ) : ℕ) : ZMod (s * N))

private theorem exportsAliasIndex_val {s N : ℕ} [NeZero s] [NeZero N]
    (j : TorusSite N) (k : Fin 4 → Fin s) (c : Fin 4) :
    (exportsAliasIndex j k c).val = (j c).val + N * (k c : ℕ) := by
  have hj := (j c).val_lt
  have hk := (k c).isLt
  have h : (j c).val + N * (k c : ℕ) < s * N := calc
    _ < N * ((k c : ℕ) + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ s * N := by rw [Nat.mul_comm s]; exact Nat.mul_le_mul_left N hk
  unfold exportsAliasIndex
  exact ZMod.val_natCast_of_lt h

/-- Pulling a normalized wave back through one block matrix gives the normalized alias sum. -/
public theorem exports_wave_blockAvg {s N : ℕ} [NeZero s] [NeZero N] (hs : Odd s)
    (j : TorusSite N) (φ : TorusField (s * N)) :
    wave j (blockAvg s N *ᵥ φ) =
      (s : ℂ)⁻¹ * ∑ k : Fin 4 → Fin s, (aliasF s (torusMomentum j) k : ℂ) *
        wave (exportsAliasIndex j k) φ := by
  have hs₀ : (s : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne s
  have hN₀ : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hrow (x : TorusSite (s * N)) :
      ∑ y, (blockAvg s N y x : ℂ) * Complex.exp (wavePhase j y * Complex.I) =
      ((s : ℂ) ^ 3)⁻¹ * ∑ k : Fin 4 → Fin s, (aliasF s (torusMomentum j) k : ℂ) *
        Complex.exp (wavePhase (exportsAliasIndex j k) x * Complex.I) := by
    simpa only [wavePhase, exportsAliasIndex_val, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_natCast, Nat.cast_mul] using blockAverageAdjointPlaneWave s N hs j x
  calc
    _ = ((N : ℂ) ^ 2)⁻¹ *
        ∑ x, (∑ y, (blockAvg s N y x : ℂ) * Complex.exp (wavePhase j y * Complex.I)) * (φ x : ℂ) := by
      simp only [wave, waveCoeff, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ = _ := by
      simp only [hrow, wave, waveCoeff, Nat.cast_mul]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro x _
      field_simp

end Phi44.Proofs
