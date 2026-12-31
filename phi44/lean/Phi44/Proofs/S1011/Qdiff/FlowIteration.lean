module

public import Phi44.Proofs.S1011.Qdiff.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Running-coupling and finite-size errors summed along the quartic
half-contraction (paper lines 3668–3670). -/

namespace Phi44.Proofs

public theorem qdiff_flow_iteration {b m i : ℕ} [NeZero b] {c U C : ℝ} {a x : ℕ → ℝ}
    (hm : 1 ≤ m) (hi : m ≤ i) (_hU : 0 ≤ U) (hC : 0 ≤ C)
    (hc : 0 < c) (hb : (b : ℝ) ^ c ≤ 3 / 2)
    (hx : ∀ j ≤ i, 0 ≤ x j)
    (hscale : ∀ j, 1 ≤ j → j < i → x j ≤ U ^ 2 * (1 + (↑(i - j) : ℝ)) * x m)
    (hbase : a 1 ≤ 2 * U ^ 2)
    (hstep : ∀ j, 1 ≤ j → j < i →
      a (j + 1) ≤ 1 / 2 * a j + C * (x j ^ 3 + x m ^ 3 + ((b : ℝ) ^ j) ^ (-c))) :
    a i ≤ (4 * U ^ 2 + 6 * C * (512 * U ^ 6 + 2)) *
      (x m ^ 3 + ((b : ℝ) ^ m) ^ (-c) + (1 / 2 : ℝ) ^ m) := by
  let Z := x m ^ 3
  let ε (j : ℕ) := ((b : ℝ) ^ j) ^ (-c)
  let source := C * ((512 * U ^ 6 + 1) * Z + ε m)
  have hZ : 0 ≤ Z := pow_nonneg (hx m hi) _
  have hε : 0 ≤ ε m := by dsimp only [ε]; positivity
  have hsource : 0 ≤ source := by dsimp only [source]; positivity
  have hs (j : ℕ) (hj₀ : 1 ≤ j) (hj : j < i) :
      a (j + 1) ≤ 1 / 2 * a j + source * (3 / 2 : ℝ) ^ (i - j) := by
    have hcub : x j ^ 3 ≤ (512 * U ^ 6 * Z) * (3 / 2 : ℝ) ^ (i - j) := by
      refine (pow_le_pow_left₀ (hx j hj.le) (hscale j hj₀ hj) 3).trans ?_
      calc
        _ = (U ^ 6 * Z) * (1 + (↑(i - j) : ℝ)) ^ 3 := by dsimp only [Z]; ring
        _ ≤ (U ^ 6 * Z) * (512 * (3 / 2 : ℝ) ^ (i - j)) :=
          mul_le_mul_of_nonneg_left (qdiff_polynomial_le_geometric _) (by positivity)
        _ = _ := by ring
    have hbm : (1 : ℝ) ≤ b := by exact_mod_cast NeZero.pos b
    have hεi : ε i ≤ ε m :=
      Real.rpow_le_rpow_of_nonpos (pow_pos (zero_lt_one.trans_le hbm) _)
        (pow_le_pow_right₀ hbm hi) (neg_nonpos.mpr hc.le)
    have he : ε j ≤ ε m * (3 / 2 : ℝ) ^ (i - j) :=
      (qdiff_decay_shift hb hj.le).trans (mul_le_mul_of_nonneg_right hεi (by positivity))
    have hz : Z ≤ Z * (3 / 2 : ℝ) ^ (i - j) :=
      le_mul_of_one_le_right hZ (one_le_pow₀ (by norm_num))
    refine (hstep j hj₀ hj).trans (add_le_add le_rfl ?_)
    exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hcub hz) he) hC).trans_eq
      (by dsimp only [source]; ring)
  have h := qdiff_half_iteration hsource (hm.trans hi) hbase hs
  have hinit : (1 / 2 : ℝ) ^ (i - 1) * (2 * U ^ 2) ≤ 4 * U ^ 2 * (1 / 2 : ℝ) ^ m := by
    have hpow : (1 / 2 : ℝ) ^ i ≤ (1 / 2 : ℝ) ^ m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hi
    have hp : (i - 1) + 1 = i := Nat.sub_add_cancel (hm.trans hi)
    have he : (1 / 2 : ℝ) ^ i = (1 / 2 : ℝ) ^ (i - 1) * (1 / 2) := by
      rw [← pow_succ, hp]
    rw [he] at hpow
    nlinarith only [mul_le_mul_of_nonneg_left hpow (show 0 ≤ 4 * U ^ 2 by positivity)]
  let I := Z + ε m + (1 / 2 : ℝ) ^ m
  have hI : 0 ≤ I := by dsimp only [I]; positivity
  have hIm : (1 / 2 : ℝ) ^ m ≤ I := le_add_of_nonneg_left (add_nonneg hZ hε)
  have hIZ : Z ≤ I := le_add_of_nonneg_right (by positivity : 0 ≤ ε m + (1 / 2 : ℝ) ^ m) |>.trans_eq (by dsimp only [I]; ring)
  have hIe : ε m ≤ I := by dsimp only [I]; linarith only [hZ, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
  have hs₀ : source ≤ C * ((512 * U ^ 6 + 2) * I) := by
    dsimp only [source]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [show (512 * U ^ 6 + 2) * I = (512 * U ^ 6 + 1) * I + I by ring]
    exact add_le_add (mul_le_mul_of_nonneg_left hIZ (by positivity)) hIe
  refine h.trans ((add_le_add hinit le_rfl).trans ?_)
  calc
    _ ≤ 4 * U ^ 2 * I + 6 * (C * ((512 * U ^ 6 + 2) * I)) :=
      add_le_add (mul_le_mul_of_nonneg_left hIm (by positivity))
        (mul_le_mul_of_nonneg_left hs₀ (by norm_num))
    _ = _ := by change _ = _ * I; ring

end Phi44.Proofs
