module

public import Phi44.Proofs.S7.Capacity.Alias
public import Phi44.Proofs.S7.Capacity.GridReindex
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Phase and offset identities on the Fourier grid

The fine plane wave on an alias factors into a coarse plane wave
at the block center and an offset phase, as in paper lines 1058–1060.
-/

open Complex Finset
open scoped BigOperators

namespace Phi44.Proofs

/-- The fine grid frequency on an unsigned alias of the coarse frequency. -/
@[expose] public def capacityFineIndex {b N : ℕ} (j : TorusSite N)
    (k : Fin 4 → Fin b) : TorusSite (b * N) :=
  fun i => (((j i).val + N * (k i : ℕ) : ℕ) : ZMod (b * N))

/-- The fine site displaced from the block center by an integer vector. -/
@[expose] public def capacityOffsetSite {N : ℕ} (b : ℕ) (x : TorusSite N) (v : Site) :
    TorusSite (b * N) :=
  scaleSite b x + fun i => (v i : ZMod (b * N))

private theorem capacity_fine_index_val {b N : ℕ} [NeZero b] [NeZero N]
    (j : TorusSite N) (k : Fin 4 → Fin b) (i : Fin 4) :
    (capacityFineIndex j k i).val = (j i).val + N * (k i : ℕ) := by
  apply ZMod.val_natCast_of_lt
  calc
    _ < N + N * (k i : ℕ) := Nat.add_lt_add_right (ZMod.val_lt (j i)) _
    _ = ((k i : ℕ) + 1) * N := by ring
    _ ≤ b * N := Nat.mul_le_mul_right _ (k i).isLt

/-- The continued fine momentum specializes to the fine grid point. -/
public theorem capacity_alias_momentum_grid {b N : ℕ} [NeZero b] [NeZero N]
    (j : TorusSite N) (k : Fin 4 → Fin b) :
    complexAliasMomentum b (fun i => (torusMomentum j i : ℂ)) (capacityUnsignedAlias k) =
      fun i => (torusMomentum (capacityFineIndex j k) i : ℂ) := by
  funext i
  simp only [complexAliasMomentum, capacityUnsignedAlias, torusMomentum, capacity_fine_index_val]
  push_cast
  have hb : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  field_simp

/-- Its block factor specializes to the real-grid alias factor. -/
public theorem capacity_alias_factor_grid {b N : ℕ} [NeZero b] [NeZero N] (hb : Odd b)
    (j : TorusSite N) (k : Fin 4 → Fin b) :
    complexAliasWeight b (fun i => (torusMomentum j i : ℂ)) (capacityUnsignedAlias k) =
      (aliasF b (torusMomentum j) k : ℂ) := by
  rw [complexAliasWeight, capacity_alias_momentum_grid]
  simp only [complexAliasFactor_ofReal b hb, aliasF, ofReal_prod]
  apply prod_congr rfl
  intro i _
  congr 2
  simp only [torusMomentum, aliasMomentum, capacity_fine_index_val]
  push_cast
  have hb₀ : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  field_simp

/-- The alias wave is the ordinary fine wave at the selected frequency. -/
public theorem capacity_alias_wave_standard {b N : ℕ} [NeZero b] [NeZero N]
    (j : TorusSite N) (k : Fin 4 → Fin b) (x : TorusSite (b * N)) :
    capacityAliasWave j k x = exp (wavePhase (capacityFineIndex j k) x * I) := by
  simp only [capacityAliasWave, wavePhase, capacity_fine_index_val, Nat.cast_mul]

/-- Character expression for the standard torus plane wave. -/
public theorem capacity_wave_char {N : ℕ} [NeZero N] (j x : TorusSite N) :
    exp (wavePhase j x * I) = ∏ i, ZMod.stdAddChar (j i * x i) := by
  rw [wavePhase, mul_sum, sum_div, ofReal_sum, sum_mul, exp_sum]
  apply prod_congr rfl
  intro i _
  have he : (((((j i).val * (x i).val : ℕ) : ℤ)) : ZMod N) = j i * x i := by
    rw [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← he, ZMod.stdAddChar_coe]
  push_cast
  ring_nf

private theorem capacity_index_scaledChar {b N : ℕ} [NeZero b] [NeZero N]
    (j x : TorusSite N) (k : Fin 4 → Fin b) (i : Fin 4) :
    ZMod.stdAddChar (capacityFineIndex j k i * scaleSite b x i) =
      ZMod.stdAddChar (j i * x i) := by
  simp only [capacityFineIndex, scaleSite]
  rw [← Nat.cast_mul, ← Int.cast_natCast, ZMod.stdAddChar_coe]
  conv_rhs => rw [← ZMod.natCast_zmod_val (j i), ← ZMod.natCast_zmod_val (x i), ← Nat.cast_mul,
    ← Int.cast_natCast, ZMod.stdAddChar_coe]
  push_cast
  have hb : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have he : 2 * Real.pi * I * ((((j i).val + (N : ℂ) * (k i : ℕ)) *
      ((x i).val * (b : ℂ)))) / ((b : ℂ) * N) =
      2 * Real.pi * I * ((j i).val * ((x i).val : ℂ)) / N +
      (((k i : ℕ) * (x i).val : ℕ) : ℂ) * (2 * Real.pi * I) := by
    push_cast
    field_simp
  rw [he, exp_add, ← Int.cast_natCast ((k i : ℕ) * (x i).val), exp_int_mul_two_pi_mul_I, mul_one]

private theorem capacity_fineWave_char {N : ℕ} [NeZero N] (j : TorusSite N) (v : Site) :
    capacityFineWave v (fun i => (torusMomentum j i : ℂ)) =
      ∏ i, ZMod.stdAddChar (j i * (v i : ZMod N)) := by
  rw [capacityFineWave, mul_sum, exp_sum]
  apply prod_congr rfl
  intro i _
  rw [← ZMod.natCast_zmod_val (j i), ← Int.cast_natCast, ← Int.cast_mul, ZMod.stdAddChar_coe]
  simp only [torusMomentum]
  push_cast
  ring_nf

/-- An offset-site wave splits into coarse and fine factors. -/
public theorem capacity_alias_wave_offset {b N : ℕ} [NeZero b] [NeZero N]
    (j x : TorusSite N) (k : Fin 4 → Fin b) (v : Site) :
    capacityAliasWave j k (capacityOffsetSite b x v) =
      exp (wavePhase j x * I) *
        capacityFineWave v (complexAliasMomentum b (fun i => (torusMomentum j i : ℂ))
          (capacityUnsignedAlias k)) := by
  rw [capacity_alias_wave_standard, capacity_alias_momentum_grid, capacity_wave_char, capacity_wave_char,
    capacity_fineWave_char, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  dsimp only [capacityOffsetSite, Pi.add_apply]
  rw [mul_add, AddChar.map_add_eq_mul, capacity_index_scaledChar]

end Phi44.Proofs
