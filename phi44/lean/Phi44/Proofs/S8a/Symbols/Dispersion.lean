module

public import Phi44.Proofs.S8a.Symbols.Derivatives
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Real dispersion estimates

The chord bound on the sine gives the central lower estimate in paper
line 1725. The alias dispersion also dominates the coarse dispersion
when scaled by the square of the block width.
-/

namespace Phi44.Proofs.Symbols

public theorem omega_nonneg (p : Fin 4 → ℝ) : 0 ≤ omegaSymbol p :=
  Finset.sum_nonneg fun k _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one (p k)))

public theorem omega_le_sixteen (p : Fin 4 → ℝ) : omegaSymbol p ≤ 16 := by
  calc
    _ ≤ ∑ _ : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun k _ => by
      linarith only [Real.neg_one_le_cos (p k)]
    _ = _ := by norm_num

private theorem dispersion_sine (x : ℝ) : 2 * (1 - Real.cos x) = 4 * Real.sin (x / 2) ^ 2 := by
  have h := Real.cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  nlinarith only [h, Real.sin_sq_add_cos_sq (x / 2)]

private theorem abs_sin_nat_mul (s : ℕ) (x : ℝ) :
    |Real.sin ((s : ℝ) * x)| ≤ s * |Real.sin x| := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (Real.abs_sin_add_le _ _).trans (by linarith only [ih])

private theorem omega_alias_lower {s : ℕ} [NeZero s] (q : Fin 4 → ℝ)
    (k : Fin 4 → Fin s) : omegaSymbol q ≤ (s : ℝ) ^ 2 * omegaSymbol (aliasMomentum s q k) := by
  rw [omegaSymbol, omegaSymbol, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  let p := aliasMomentum s q k c
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have he : (s : ℝ) * p = q c + (k c : ℕ) * (2 * Real.pi) := by
    dsimp [p, aliasMomentum]
    field_simp
  have hcos : Real.cos ((s : ℝ) * p) = Real.cos (q c) := by
    rw [he, Real.cos_add_nat_mul_two_pi]
  rw [← hcos, dispersion_sine, dispersion_sine]
  have hsine := abs_sin_nat_mul s (p / 2)
  rw [show (s : ℝ) * (p / 2) = ((s : ℝ) * p) / 2 by ring] at hsine
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hsine 2
  rw [sq_abs, mul_pow, sq_abs] at hsq
  change _ ≤ (s : ℝ) ^ 2 * (4 * Real.sin (p / 2) ^ 2)
  nlinarith only [hsq]

private theorem half_abs_le_sin {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    |x| / 2 ≤ |Real.sin x| := by
  have h : (1 / 2 : ℝ) ≤ 2 / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by
    linarith only [Real.pi_le_four])
  exact (show |x| / 2 ≤ (2 / Real.pi) * |x| by
    simpa only [div_eq_mul_inv, mul_comm, one_mul] using mul_le_mul_of_nonneg_right h (abs_nonneg x))
    |>.trans (Real.mul_abs_le_abs_sin hx)

public theorem momentum_sq_le_omega {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) :
    (∑ i, q i ^ 2) ≤ 4 * omegaSymbol q := by
  rw [omegaSymbol, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hab := abs_le.mpr (hq i (Set.mem_univ _))
  have hs := half_abs_le_sin (x := q i / 2) (by rwa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)])
  have he : |q i / 2| / 2 = |q i| / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [he] at hs
  have hh := pow_le_pow_left₀ (div_nonneg (abs_nonneg (q i)) (by norm_num)) hs 2
  rw [div_pow, sq_abs, sq_abs] at hh
  rw [dispersion_sine]
  nlinarith only [hh]

public theorem stiffness_nonneg (s : ℕ) (q : Fin 4 → ℝ) (k : Fin 4 → Fin s) :
    0 ≤ stiffness s q k := by
  have hb : 0 ≤ 1 - omegaSymbol (aliasMomentum s q k) / 64 := by
    linarith only [omega_le_sixteen (aliasMomentum s q k)]
  unfold stiffness
  exact div_nonneg (mul_nonneg (sq_nonneg _) (omega_nonneg _)) hb

public theorem stiffness_le_two_aliasA (s : ℕ) (q : Fin 4 → ℝ) (k : Fin 4 → Fin s)
    {ν t : ℝ} (hν : 1 / 2 ≤ ν) (ht : 0 ≤ t) :
    stiffness s q k ≤ 2 * aliasA s ν t q k := by
  rw [aliasA_affine]
  have h := mul_le_mul_of_nonneg_right hν (stiffness_nonneg s q k)
  linarith only [h, ht]

public theorem aliasA_lower {s : ℕ} [NeZero s] {q : Fin 4 → ℝ} (hq : q ∈ momentumBox)
    (k : Fin 4 → Fin s) {ν t : ℝ} (hν : 1 / 2 ≤ ν) (ht : 0 ≤ t) :
    ((∑ i, q i ^ 2) + t) / 8 ≤ aliasA s ν t q k := by
  let w := omegaSymbol (aliasMomentum s q k)
  have hw : 0 ≤ w := omega_nonneg _
  have hB : 0 < 1 - w / 64 := by linarith only [omega_le_sixteen (aliasMomentum s q k)]
  have hwA : (s : ℝ) ^ 2 * w ≤ stiffness s q k :=
    (le_div_iff₀ hB).mpr (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) hw) (by linarith only [hw]))
  have h := (momentum_sq_le_omega hq).trans
    (mul_le_mul_of_nonneg_left ((omega_alias_lower q k).trans hwA) (by norm_num : (0 : ℝ) ≤ 4))
  rw [aliasA_affine]
  linarith only [h, mul_le_mul_of_nonneg_right hν (stiffness_nonneg s q k), ht]

public theorem momentum_mass_pos (q : Fin 4 → ℝ) {t : ℝ} (ht : 0 ≤ t) (h : 0 < t ∨ q ≠ 0) :
    0 < (∑ i, q i ^ 2) + t := by
  rcases h with hp | hq
  · exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _) hp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hq
    have hs : q i ^ 2 ≤ ∑ j, q j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (q j)) (Finset.mem_univ i)
    exact add_pos_of_pos_of_nonneg ((sq_pos_of_ne_zero hi).trans_le hs) ht

end Phi44.Proofs.Symbols
