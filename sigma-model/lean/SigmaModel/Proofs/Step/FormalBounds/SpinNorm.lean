module

public import SigmaModel.Proofs.Step.FormalBounds.VectorNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bounds for the elementary square-root series (L1926, L1962)

The pole has weight one. The output vector has at most the sixth power of
the displaced leg weight in its truncated norm.
-/

public section

namespace SigmaModel.FormalBoundsEstimates

variable {X X' : Type}

theorem trunc_g_pow {ω : Leg X X' → ℝ} (hω : ∀ a, 0 ≤ ω a) (k : ℕ) :
    TruncatedNormLe ((formalG : Formal X X') ^ k) ω 1 := by
  rw [TruncatedNormLe]
  intro j _
  rw [formalG, PowerSeries.coeff_X_pow]
  split
  · exact normLe_one hω
  · exact normLe_mono (normLe_zero hω) zero_le_one

theorem trunc_sqrt {ω : Leg X X' → ℝ} {F : Formal X X'} {N : ℝ}
    (hF : TruncatedNormLe F ω N) :
    TruncatedNormLe (formalSqrt F) ω (1 + N / 2 + N ^ 2 + 4 * N ^ 3) := by
  have hω : ∀ a, 0 ≤ ω a := by
    have h := hF
    rw [TruncatedNormLe] at h
    exact (h 0 (by decide)).1
  unfold formalSqrt
  have h2 : TruncatedNormLe (F ^ 2) ω (8 * (N * N)) := by
    rw [pow_two]
    exact trunc_mul hF hF
  have h3 : TruncatedNormLe (F ^ 3) ω (8 * ((8 * (N * N)) * N)) := by
    rw [pow_succ]
    exact trunc_mul h2 hF
  have h := trunc_sub (trunc_sub (trunc_sub (trunc_one hω) (trunc_smul hF (1 / 2)))
    (trunc_smul h2 (1 / 8))) (trunc_smul h3 (1 / 16))
  apply trunc_mono h
  norm_num; ring_nf; exact le_rfl

theorem trunc_invSqrt {ω : Leg X X' → ℝ} {F : Formal X X'} {N : ℝ}
    (hF : TruncatedNormLe F ω N) :
    TruncatedNormLe (formalInvSqrt F) ω (1 + N / 2 + 3 * N ^ 2 + 20 * N ^ 3) := by
  have hω : ∀ a, 0 ≤ ω a := by
    have h := hF
    rw [TruncatedNormLe] at h
    exact (h 0 (by decide)).1
  unfold formalInvSqrt
  have h2 : TruncatedNormLe (F ^ 2) ω (8 * (N * N)) := by
    rw [pow_two]
    exact trunc_mul hF hF
  have h3 : TruncatedNormLe (F ^ 3) ω (8 * ((8 * (N * N)) * N)) := by
    rw [pow_succ]
    exact trunc_mul h2 hF
  have h := trunc_add (trunc_add (trunc_add (trunc_one hω) (trunc_smul hF (1 / 2)))
    (trunc_smul h2 (3 / 8))) (trunc_smul h3 (5 / 16))
  apply trunc_mono h
  norm_num; ring_nf; exact le_rfl

theorem outSpin_bound {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a) (hpole : ω .pole = 1)
    (Y : X') : VectorNormLe (outSpin Y) ω (17000 * (ω (.out Y)) ^ 6) := by
  let w := ω (.out Y)
  have hw : 1 ≤ w := hω _
  have hw0 : 0 ≤ w := zero_le_one.trans hw
  have hnon (a : Leg X X') := zero_le_one.trans (hω a)
  have ht := trunc_mul (trunc_g_pow hnon 2) (trunc_C (normLe_letter hω (.out Y) (.out Y)))
  have ht' : TruncatedNormLe
      ((formalG : Formal X X') ^ 2 * PowerSeries.C (letter (.out Y) (.out Y))) ω
      (8 * w ^ 2) := by simpa [w, pow_two] using ht
  have hs := vec_formal_smul (trunc_sqrt ht') (vec_leg hω (.pole : Leg X X'))
  rw [hpole] at hs
  have hg := vec_formal_smul (trunc_g hnon) (vec_leg hω (.out Y))
  have h := vec_add hω hs hg
  apply vec_mono h
  change _ ≤ 17000 * w ^ 6
  have h1 : w ≤ w ^ 6 := by
    simpa only [pow_one] using pow_le_pow_right₀ hw (by decide : 1 ≤ 6)
  have h2 : w ^ 2 ≤ w ^ 6 := pow_le_pow_right₀ hw (by decide)
  have h4 : w ^ 4 ≤ w ^ 6 := pow_le_pow_right₀ hw (by decide)
  have h6 : 1 ≤ w ^ 6 := one_le_pow₀ hw
  nlinarith [h1, h2, h4, h6]

end SigmaModel.FormalBoundsEstimates
