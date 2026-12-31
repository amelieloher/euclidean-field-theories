module

public import Phi44Eps.Defs.S17.Definitions
import Phi44Eps.Proofs.S9.Size.TorusHeat
import Phi44Eps.Proofs.S20.Kernels.Weight
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A function as an average of functions supported in balls

Paper `paper/phi44eps.tex`, lines 7395 and 7418–7420. The paper divides the torus into cells `𝖰` and chooses a site `x_𝖰` in each of them. Here `u` is the average over all sites `z` of its restrictions to the balls of
radius `R` around `z`: `u = ∑_z u_z` with `u_z = n⁻¹ u 1_{|x-z| ≤ R}`, where `n` is the number of sites of a ball. No choice is needed. The sum over the cells of the inverse weights `(1+|x-x_𝖰|/R)^{-8}` becomes a sum over all
sites, which is at most `64 R³ ≤ 512 n`, and `∑_z |u_z|² = |u|²/n`.
-/

public section

open Finset

namespace Phi44Eps.Proofs.Junction

variable {N : ℕ} [NeZero N]

/-- The number of sites in a ball of radius `R`. -/
@[expose] noncomputable def ballCard (N : ℕ) [NeZero N] (R : ℝ) : ℝ := ∑ z : TorusSite N, if torusNorm z ≤ R then 1 else 0

/-- The part of `u` near `z`. -/
@[expose] noncomputable def part (R : ℝ) (u : TorusField N) (z : TorusSite N) : TorusField N := fun x => if torusNorm (x - z) ≤ R then (ballCard N R)⁻¹ * u x else 0

/-- `n ≥ R³/8`, by the sites with the coordinates `0, …, ⌊R/2⌋`. -/
theorem ballCard_ge {R : ℝ} (hR : 2 ≤ R) (hN : R ≤ N) : R ^ 3 / 8 ≤ ballCard N R := by
  classical
  set m : ℕ := ⌊R / 2⌋₊ + 1 with hm
  have h0 : (⌊R / 2⌋₊ : ℝ) ≤ R / 2 := Nat.floor_le (by linarith)
  have h1 : R / 2 ≤ m := by
    rw [hm]
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have h2 : m ≤ N := by
    have : (m : ℝ) ≤ N := by
      rw [hm]
      push_cast
      linarith
    exact_mod_cast this
  let g : (Fin 3 → Fin m) → TorusSite N := fun i => torusProj N fun k => ((i k : ℕ) : ℤ)
  have hg : Function.Injective g := by
    intro i j hij
    funext k
    have h3 : (((i k : ℕ) : ℤ) : ZMod N) = (((j k : ℕ) : ℤ) : ZMod N) := congrFun hij k
    have h4 : ((i k : ℕ) : ZMod N) = ((j k : ℕ) : ZMod N) := by exact_mod_cast h3
    have h5 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h4
    rw [Nat.mod_eq_of_lt ((i k).2.trans_le h2), Nat.mod_eq_of_lt ((j k).2.trans_le h2)] at h5
    exact Fin.ext h5
  have hb (i : Fin 3 → Fin m) : torusNorm (g i) ≤ R := by
    refine (LowerKernel.torusNorm_torusProj_le _).trans ?_
    rw [siteNorm_eq]
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    have h6 (k : Fin 3) : ((((i k : ℕ) : ℤ) : ℝ)) ^ 2 ≤ (R / 2) ^ 2 := by
      have h7 : ((i k : ℕ) : ℝ) ≤ ⌊R / 2⌋₊ := by exact_mod_cast Nat.lt_succ_iff.1 (i k).2
      push_cast
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (h7.trans h0) 2
    refine (sum_le_sum fun k _ => h6 k).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    nlinarith
  calc R ^ 3 / 8 = (R / 2) ^ 3 := by ring
    _ ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) h1 3
    _ = ∑ z ∈ univ.image g, (1 : ℝ) := by
      rw [sum_const, card_image_of_injective _ hg, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      simp
    _ = ∑ z ∈ univ.image g, if torusNorm z ≤ R then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun z hz => ?_
      obtain ⟨i, -, rfl⟩ := mem_image.1 hz
      rw [ite_eq_left (hb i)]
    _ ≤ ballCard N R := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => by split_ifs <;> norm_num

private theorem sum_ball (R : ℝ) (x : TorusSite N) (c : ℝ) : ∑ z, (if torusNorm (x - z) ≤ R then c else 0) = ballCard N R * c := by
  rw [ballCard, sum_mul, ← Equiv.sum_comp (Equiv.subLeft x)]
  exact sum_congr rfl fun z _ => by simp only [Equiv.subLeft_apply, sub_sub_cancel, ite_mul, one_mul, zero_mul]

theorem sum_part {R : ℝ} (h : 0 < ballCard N R) (u : TorusField N) : ∑ z, part R u z = u := by
  funext x
  rw [Finset.sum_apply]
  simp only [part]
  rw [sum_ball, mul_inv_cancel_left₀ h.ne']

theorem sum_sqNorm_part {R : ℝ} (h : 0 < ballCard N R) (u : TorusField N) : ∑ z, sqNorm (part R u z) = (ballCard N R)⁻¹ * sqNorm u := by
  simp only [sqNorm]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have e (z : TorusSite N) : part R u z x ^ 2 = if torusNorm (x - z) ≤ R then ((ballCard N R)⁻¹ * u x) ^ 2 else 0 := by
    unfold part
    split_ifs <;> simp
  simp only [e]
  rw [sum_ball]
  field_simp

theorem part_nonneg {R : ℝ} (h : 0 < ballCard N R) {u : TorusField N} (hu : 0 ≤ u) (z : TorusSite N) : 0 ≤ part R u z := fun x => by
  unfold part
  split_ifs
  · exact mul_nonneg (inv_nonneg.2 h.le) (hu x)
  · exact le_rfl

theorem of_part_ne_zero {R : ℝ} {u : TorusField N} {z x : TorusSite N} (h : part R u z x ≠ 0) : torusNorm (x - z) ≤ R ∧ u x ≠ 0 := by
  unfold part at h
  split_ifs at h with h1
  · exact ⟨h1, right_ne_zero_of_mul h⟩
  · exact absurd rfl h

/-- The sum of the inverse weights. -/
theorem sum_inv_weight_le {R : ℝ} (hR : 1 ≤ R) (x : TorusSite N) : ∑ z, ((1 + torusNorm (x - z) / R) ^ 8)⁻¹ ≤ 64 * R ^ 3 := by
  refine le_trans ?_ (LowerKernel.sum_inv_wt_le (N := N) hR)
  rw [← Equiv.sum_comp (Equiv.subLeft x)]
  refine sum_le_sum fun z _ => ?_
  have h1 := LowerKernel.one_le_wt (by linarith : 0 < R) z
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  exact inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ h1 (by norm_num))

/-- The Cauchy–Schwarz inequality for the sum over `z`, with the weights `(1+|x-z|/R)⁸`. -/
theorem sq_sum_le {R : ℝ} (hR : 1 ≤ R) (x : TorusSite N) (f : TorusSite N → ℝ) : (∑ z, f z) ^ 2 ≤ 64 * R ^ 3 * ∑ z, (1 + torusNorm (x - z) / R) ^ 8 * f z ^ 2 := by
  have h0 (z : TorusSite N) : 0 < (1 + torusNorm (x - z) / R) ^ 8 := by
    have := LowerKernel.torusNorm_nonneg (x - z)
    positivity
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun z _ => (inv_pos.2 (h0 z)).le) (fun z _ => mul_nonneg (h0 z).le (sq_nonneg (f z))) fun z _ => ?_).trans
    (mul_le_mul_of_nonneg_right (sum_inv_weight_le hR x) (sum_nonneg fun z _ => mul_nonneg (h0 z).le (sq_nonneg _)))
  rw [inv_mul_cancel_left₀ (h0 z).ne']

end Phi44Eps.Proofs.Junction
