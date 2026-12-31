module

public import Phi44.Proofs.S7.Ref.BlockGeometry
import Phi44.Proofs.S7.Ref.Periodization

/-!
# Comparing fine and coarse distances

An integer offset of size at most one block width lets us apply the
coarse-torus estimates at any fine site.
-/

namespace Phi44.Proofs

/-- A fine site has a nonnegative coordinate representative decomposed into
a coarse coordinate and a remainder smaller than the block width. -/
public theorem profileOffset_exists {s N : ℕ} [NeZero s] [NeZero N] (x : TorusSite (s * N)) :
    ∃ (u : TorusSite N) (d : Site),
      (∀ i, ((x i).val : ℤ) = (s : ℤ) * ((u i).val : ℤ) + d i) ∧ (∀ i, |(d i : ℝ)| ≤ s) ∧
        (torusDist1 x (scaleSite s u) : ℝ) ≤ 4 * (s : ℝ) := by
  let u (i : Fin 4) : ZMod N := (x i).val / s
  let d (i : Fin 4) : ℤ := ((x i).val % s : ℕ)
  have hu (i : Fin 4) : (u i).val = (x i).val / s := by
    have hh : (x i).val / s < N := Nat.div_lt_of_lt_mul (by
      simpa only [Nat.mul_comm] using ZMod.val_lt (x i))
    change (((x i).val / s : ℕ) : ZMod N).val = _
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hh]
  have hx (i : Fin 4) : ((x i).val : ℤ) = (s : ℤ) * ((u i).val : ℤ) + d i := by
    rw [hu]
    dsimp only [d]
    exact_mod_cast (Nat.div_add_mod ((x i).val) s).symm
  have hd (i : Fin 4) : |(d i : ℝ)| ≤ s := by
    simp only [d, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    exact_mod_cast (Nat.mod_lt ((x i).val) (NeZero.pos s)).le
  have hdist (i : Fin 4) : (cdist (x i) (scaleSite s u i) : ℝ) ≤ s := by
    apply (cdist_intCast_le (d i) ?_).trans (hd i)
    have hh := congrArg (Int.cast : ℤ → ZMod (s * N)) (hx i)
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_add, Int.cast_mul] at hh
    simp only [scaleSite, Nat.cast_mul]
    rw [hh]
    ring
  refine ⟨u, d, hx, hd, ?_⟩
  rw [torusDist1, Nat.cast_sum]
  exact (Finset.sum_le_sum fun i _ => hdist i).trans_eq (by simp)

/-- The upper distance comparison used to transfer a decay bound
from a coarse center to a neighboring fine site. -/
public theorem profileDistance_le {s N : ℕ} [NeZero s] [NeZero N] (x : TorusSite (s * N))
    (u y : TorusSite N) {R : ℝ} (hx : (torusDist1 x (scaleSite s u) : ℝ) ≤ R * (s : ℝ)) :
    torusDist x (scaleSite s y) / (s : ℝ) ≤ R + 2 * torusDist u y := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  apply (div_le_iff₀ hs).mpr
  have ht : (torusDist1 x (scaleSite s y) : ℝ) ≤
      (torusDist1 x (scaleSite s u) : ℝ) + (torusDist1 (scaleSite s u) (scaleSite s y) : ℝ) := by
    exact_mod_cast torusDist1_triangle x (scaleSite s u) (scaleSite s y)
  rw [torusDist1_scaleSite, Nat.cast_mul] at ht
  exact (torusDist_le_dist1 ..).trans (ht.trans (by
    linarith only [hx, mul_le_mul_of_nonneg_left (torusDist1_le_two_dist u y) hs.le]))

/-- The lower distance comparison used when summing a profile over all
coarse sites. -/
public theorem profileDistance_ge {s N : ℕ} [NeZero s] [NeZero N] (x : TorusSite (s * N))
    (u y : TorusSite N) {R : ℝ} (hx : (torusDist1 x (scaleSite s u) : ℝ) ≤ R * (s : ℝ)) :
    (torusDist1 u y : ℝ) ≤ R + 2 * (torusDist x (scaleSite s y) / (s : ℝ)) := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  apply le_of_mul_le_mul_left ?_ hs
  have ht : (torusDist1 (scaleSite s u) (scaleSite s y) : ℝ) ≤
      (torusDist1 (scaleSite s u) x : ℝ) + (torusDist1 x (scaleSite s y) : ℝ) := by
    exact_mod_cast torusDist1_triangle (scaleSite s u) x (scaleSite s y)
  rw [torusDist1_scaleSite, Nat.cast_mul, torusDist1_symm (scaleSite s u) x] at ht
  have hh : (s : ℝ) * (R + 2 * (torusDist x (scaleSite s y) / (s : ℝ))) =
      R * (s : ℝ) + 2 * torusDist x (scaleSite s y) := by field_simp
  rw [hh]
  linarith only [ht, hx, torusDist1_le_two_dist x (scaleSite s y)]

end Phi44.Proofs
