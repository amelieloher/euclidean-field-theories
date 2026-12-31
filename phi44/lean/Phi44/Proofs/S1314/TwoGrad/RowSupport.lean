module

public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S1314.TwoGrad.MeanMap
import Phi44.Proofs.S1314.TwoGrad.ShiftLaws
import Phi44.Proofs.S7.Ref.TorusDistance
import Phi44.Proofs.S7.Ref.ProfileTranslation

/-!
# Support of a normalized block-sum row

The two rows in (5184) only see sites within a constant times
the width of the final block from its center. The spin row has
one additional nearest-neighbor bond from the smoothing.
-/

open Matrix
open scoped Matrix

namespace Phi44.Proofs.TwoGrad

private theorem scaleSite_zero {s N : ℕ} [NeZero s] [NeZero N] :
    scaleSite s (0 : TorusSite N) = 0 := by
  ext i
  simp [scaleSite]

private theorem scaleSite_sub {s N : ℕ} [NeZero s] [NeZero N] (x y : TorusSite N) :
    scaleSite s (x - y) = scaleSite s x - scaleSite s y := by
  let F : TorusSite N →+ TorusSite (s * N) := ⟨⟨scaleSite s, scaleSite_zero⟩, scaleSite_add⟩
  exact F.map_sub x y

private theorem scaleSite_coord_val {s N : ℕ} [NeZero s] [NeZero N]
    (x : TorusSite N) (i : Fin 4) :
    (scaleSite s x i).val = (x i).val * s := by
  unfold scaleSite
  apply ZMod.val_natCast_of_lt
  rw [Nat.mul_comm s N]
  exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt (x i)) (NeZero.pos _)

/-- Embedding two sites by a scale factor multiplies their graph
distance by that factor. -/
public theorem scaleSite_dist1 {s N : ℕ} [NeZero s] [NeZero N] (x y : TorusSite N) :
    torusDist1 (scaleSite s x) (scaleSite s y) = s * torusDist1 x y := by
  unfold torusDist1 cdist
  simp only [← Pi.sub_apply, ← scaleSite_sub, scaleSite_coord_val, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.mul_min_mul_right, Nat.mul_comm]

private theorem cast_embed_eq_scale {L s N : ℕ} (h : L = s * N) (y : TorusSite N) :
    castSite h (levelEmbed (N := L) s y) = scaleSite s y := by
  subst L
  funext i
  simp [castSite, levelEmbed, scaleSite, mul_comm]

private theorem levelEmbed_mod {N L s t : ℕ} [NeZero N] (h : L = s * N)
    (a : TorusSite t) (u : ℕ) :
    levelEmbed (N := L) s (levelEmbed (N := N) u a) = levelEmbed (N := L) (s * u) a := by
  subst L
  funext i
  simp only [levelEmbed, ZMod.val_natCast, ← Nat.mul_mod_mul_left, ZMod.natCast_mod, Nat.mul_assoc]

private theorem graph_dist_cast {L N : ℕ} (h : L = N) (x y : TorusSite L) :
    torusDist1 (castSite h x) (castSite h y) = torusDist1 x y := by
  subst N
  rfl

private theorem castSite_lcancel {L N : ℕ} (h : L = N) (x : TorusSite N) :
    castSite h (castSite h.symm x) = x := by subst N; rfl

private theorem level_embed_comp_scale {L s N t : ℕ} [NeZero N] {H : ℕ} [NeZero H]
    (hl : L = s * N) (hn : N = t * H) (a : TorusSite H) :
    levelEmbed (N := L) s (castSite hn.symm (scaleSite t a)) = levelEmbed (N := L) (s * t) a := by
  have he : castSite hn.symm (scaleSite t a) = levelEmbed (N := N) t a := by
    rw [← cast_embed_eq_scale hn]
    subst N
    rfl
  rw [he, levelEmbed_mod hl]

private theorem graph_dist1_unit_neg_le {L : ℕ} [NeZero L] (x : TorusSite L) (k : Fin 4) :
    (torusDist1 (x - unitSite k) x : ℝ) ≤ 1 := by
  have h := torusDist1_unit_nsmul_le (x - unitSite k) 1 k
  rw [one_nsmul, sub_add_cancel] at h
  rw [torusDist1_symm, Nat.cast_one] at h
  exact h

private theorem smoothing_support {L : ℕ} [NeZero L] (x z : TorusSite L) :
    smoothing L z x ≠ 0 → (torusDist1 x z : ℝ) ≤ 1 := by
  intro h
  by_contra hn
  have hne : x ≠ z := by
    intro he
    subst z
    apply hn
    simp [torusDist1, cdist]
  have hplus (k : Fin 4) : x ≠ z + unitSite k := by
    intro he
    subst x
    exact hn (by simpa only [one_nsmul, Nat.cast_one] using torusDist1_unit_nsmul_le z 1 k)
  have hminus (k : Fin 4) : x ≠ z - unitSite k := by
    intro he
    subst x
    exact hn (graph_dist1_unit_neg_le z k)
  exact h (by simp [smoothing, laplacian, hne, Ne.symm hne, hplus, hminus])

/-- The spin row is supported within three block widths of its
center, including the smoothing. -/
public theorem spinBlockSum_support (C : ObservationChain) (hb : Odd C.b)
    (i : ℕ) (hi : i ≤ C.M) (y : TorusSite (C.side i)) (x : TorusSite (C.side 0)) :
    C.spinBlockSum i hi y x ≠ 0 → (torusDist1 x (levelEmbed (C.b ^ i) y) : ℝ) ≤
      3 * (C.b : ℝ) ^ i := by
  have he : C.spinBlockSum i hi =
      ((C.b : ℝ) ^ i) •
        (((blockAvg (C.b ^ i) (C.side i)).submatrix id (castSite (spinSide_eq C i hi))) *
          smoothing (C.side 0)) := spin_blockSum_eq C hb i hi
  intro h
  let r := C.b ^ i
  let hL := spinSide_eq C i hi
  rw [he] at h
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.submatrix_apply, id_eq] at h
  have hS : ∃ z : TorusSite (C.side 0),
      blockAvg r (C.side i) y (castSite hL z) * smoothing (C.side 0) z x ≠ 0 := by
    by_contra hn
    push Not at hn
    exact h (by simp [r, hn])
  obtain ⟨z, hz⟩ := hS
  have hz₁ := smoothing_support x z (right_ne_zero_of_mul hz)
  have hz₂ : inBlock r y (castSite hL z) := by
    by_contra hn
    exact left_ne_zero_of_mul hz (by simp [blockAvg, hn])
  have hd := inBlock_dist1_lt y (castSite hL z) hz₂
  rw [← cast_embed_eq_scale hL, graph_dist_cast] at hd
  have ht := torusDist1_triangle x z (levelEmbed r y)
  have h' : (torusDist1 x (levelEmbed r y) : ℝ) ≤ torusDist1 x z + torusDist1 z (levelEmbed r y) := by
    exact_mod_cast ht
  have hscale : (1 : ℝ) ≤ r := by exact_mod_cast pow_pos C.b_pos i
  rw [← Nat.cast_pow]
  linarith only [h', hz₁, hd, hscale]

/-- A non-spin row is supported within two final block widths, in
the original spin coordinates. -/
public theorem blockSum_support (C : ObservationChain) (hb : Odd C.b) (i d : ℕ)
    (h : i + 1 + d ≤ C.M + 1) (hi : i ≤ C.M)
    (y : TorusSite (C.extSide (i + 1 + d))) (x : TorusSite (C.extSide (i + 1))) :
    C.blockSum (i + 1) d h y x ≠ 0 →
      (torusDist1 (levelEmbed (N := C.side 0) (C.b ^ i) x) (levelEmbed (C.b ^ (i + d)) y) : ℝ) ≤
        2 * (C.b : ℝ) ^ (i + d) := by
  let s := C.b ^ i
  let t := C.b ^ d
  let hL : C.side 0 = s * C.extSide (i + 1) := spinSide_eq C i hi
  let hN : C.extSide (i + 1) = t * C.extSide (i + 1 + d) := block_side_ratio C i d h
  intro hB
  have hBlock : inBlock t y (castSite hN x) := by
    by_contra hn
    apply hB
    rw [blockSum_eq_average C hb]
    simp [blockAvg, t, hn]
  have hd := inBlock_dist1_lt y (castSite hN x) hBlock
  have hi' : (torusDist1 x (castSite hN.symm (scaleSite t y)) : ℝ) < 2 * (t : ℝ) := by
    rw [← graph_dist_cast hN x, castSite_lcancel]
    exact hd
  have hs : C.b ^ (i + d) = s * t := pow_add C.b i d
  rw [← Nat.cast_pow, hs, ← level_embed_comp_scale hL hN,
    ← graph_dist_cast hL, cast_embed_eq_scale hL, cast_embed_eq_scale hL, scaleSite_dist1]
  push_cast only [Nat.cast_mul]
  nlinarith only [mul_le_mul_of_nonneg_left hi'.le (Nat.cast_nonneg (α := ℝ) s)]

end Phi44.Proofs.TwoGrad
