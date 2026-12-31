module

public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S7.Ref.BlockGeometry
import Phi44.Proofs.S7b.Cumul.Geometry

/-!
# Distances after placing each level on the original torus

The two sites in the weight comparison in Proposition 12.3, paper
line 4078, are the fine site and the center of the next block.
-/

open Matrix

namespace Phi44.Proofs.Transfers

/-- At each extended level the original side is the product of the
observation scale and the side of that level. -/
public theorem side_zero_eq (Ch : ObservationChain) (e : ℕ) (he : e ≤ Ch.M + 1) :
    Ch.side 0 = Ch.extEllNat e * Ch.extSide e := by
  cases e with
  | zero => simp [ObservationChain.extEllNat, ObservationChain.extSide]
  | succ j =>
    have hh : ∀ j ≤ Ch.M, Ch.side 0 = Ch.b ^ j * Ch.side j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        rw [ih (Nat.le_of_succ_le hj), Ch.side_step j (Nat.lt_of_succ_le hj), ← Nat.mul_assoc, ← pow_succ]
    exact hh j (Nat.le_of_succ_le_succ he)

private theorem levelEmbed_cast {s N L : ℕ} (h : L = s * N) (u : TorusSite N) :
    levelEmbed (N := L) s u = castSite h.symm (scaleSite s u) := by
  subst L
  funext k
  simp only [levelEmbed, scaleSite, castSite, Nat.mul_comm]

private theorem levelEmbed_cast_input {s N N' L : ℕ} (h : N = N') (u : TorusSite N) :
    levelEmbed (N := L) s (castSite h u) = levelEmbed (N := L) s u := by
  subst N'
  rfl

private theorem scale_levelEmbed {s b N L : ℕ} [NeZero b] [NeZero N] (u : TorusSite N) :
    levelEmbed (N := L) s (scaleSite b u) = levelEmbed (N := L) (s * b) u := by
  funext k
  simp only [levelEmbed, scaleSite, ZMod.val_natCast]
  rw [Nat.mod_eq_of_lt (by
    rw [Nat.mul_comm b N]
    exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt (u k)) (NeZero.pos b))]
  congr 1
  ac_rfl

private theorem torusDist_cast {N N' : ℕ} [NeZero N] [NeZero N'] (h : N = N')
    (u v : TorusSite N) :
    torusDist (castSite h u) (castSite h v) = torusDist u v := by
  subst N'
  rfl

private theorem scale_distance {s N L : ℕ} [NeZero s] [NeZero N] [NeZero L]
    (h : L = s * N) (u v : TorusSite N) :
    torusDist (levelEmbed s u : TorusSite L) (levelEmbed s v) ≤
      2 * (s : ℝ) * torusDist u v := by
  rw [levelEmbed_cast h, levelEmbed_cast h, torusDist_cast]
  calc
    _ ≤ (torusDist1 (scaleSite s u) (scaleSite s v) : ℝ) := torusDist_le_dist1 _ _
    _ = (s : ℝ) * torusDist1 u v := by rw [torusDist1_scaleSite, Nat.cast_mul]
    _ ≤ (s : ℝ) * (2 * torusDist u v) :=
      mul_le_mul_of_nonneg_left (torusDist1_le_two_dist u v) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- After embedding both levels at their own scale, their distance in the
original torus is bounded by the step distance times twice the fine scale. -/
public theorem adjacent_weight_distance (Ch : ObservationChain) (j : ℕ) (hj : j < Ch.M)
    (u : TorusSite (Ch.side j)) (v : TorusSite (Ch.side (j + 1))) :
    torusDist
      (levelEmbed (Ch.extEllNat (j + 1)) u : TorusSite (Ch.side 0))
      (levelEmbed (Ch.extEllNat (j + 2)) v) ≤
        2 * Ch.extEll (j + 1) * torusDist (castSite (Ch.side_step j hj) u) (scaleSite Ch.b v) := by
  let s := Ch.b ^ j
  let : NeZero s := ⟨pow_ne_zero _ Ch.b_pos.ne'⟩
  let h := Ch.side_step j hj
  have hn : Ch.side 0 = s * (Ch.b * Ch.side (j + 1)) := by
    have hh := side_zero_eq Ch (j + 1) (by omega)
    change Ch.side 0 = s * Ch.side j at hh
    rwa [h] at hh
  have hs : Ch.extEllNat (j + 2) = s * Ch.b := by
    change Ch.b ^ (j + 1) = _
    rw [pow_succ]
  rw [hs, ← scale_levelEmbed (s := s) (b := Ch.b), ← levelEmbed_cast_input h u]
  have hb : (s : ℝ) = Ch.extEll (j + 1) := by simp only [s, ObservationChain.extEll, Nat.cast_pow]
  rw [← hb]
  exact scale_distance hn (castSite h u) (scaleSite Ch.b v)

/-- Block centers at one step are a subset, without multiplicity, of the fine torus. -/
public theorem scaleSite_injective {b N : ℕ} [NeZero b] [NeZero N] :
    Function.Injective (scaleSite (N := N) b) := by
  intro u v huv
  funext k
  have hh := congrArg ZMod.val (congrFun huv k)
  simp only [scaleSite, ZMod.val_natCast] at hh
  have hb0 := NeZero.pos b
  have hu : (u k).val * b < b * N := by
    rw [Nat.mul_comm b N]
    exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt (u k)) hb0
  have hv : (v k).val * b < b * N := by
    rw [Nat.mul_comm b N]
    exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt (v k)) hb0
  rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at hh
  exact ZMod.val_injective N (Nat.eq_of_mul_eq_mul_right hb0 hh)

end Phi44.Proofs.Transfers
