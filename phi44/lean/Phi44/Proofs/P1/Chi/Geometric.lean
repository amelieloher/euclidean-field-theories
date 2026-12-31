module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geometric weights in the stop telescope

The finite geometric sum and the uniform correction for replacing
`(j/n)^(1/3)` by one are used in paper lines 3016–3019.
-/

namespace Phi44.Proofs

private theorem chi_cube_root_ratio (n : ℕ) (hn : 0 < n) (k : ℕ) :
    0 ≤ (((n + k : ℕ) : ℝ) / n) ^ (1 / 3 : ℝ) - 1 ∧
    (((n + k : ℕ) : ℝ) / n) ^ (1 / 3 : ℝ) - 1 ≤ (k : ℝ) / n := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let r := (((n + k : ℕ) : ℝ) / n)
  have he : r = 1 + (k : ℝ) / n := by
    dsimp [r]
    rw [Nat.cast_add, add_div, div_self hn'.ne']
  have hr : 1 ≤ r := by rw [he]; exact le_add_of_nonneg_right (by positivity)
  have hl := Real.rpow_le_rpow zero_le_one hr (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [Real.one_rpow] at hl
  have hh := Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (1 / 3 : ℝ) ≤ 1)
  rw [Real.rpow_one] at hh
  refine ⟨sub_nonneg.mpr hl, ?_⟩
  change r ^ (1 / 3 : ℝ) - 1 ≤ _
  rw [sub_le_iff_le_add, add_comm, ← he]
  exact hh

private theorem chi_geometric_identity {q : ℝ} (hq : q < 1) (θ : ℝ) (k : ℕ) :
    (θ - q * θ) * ∑ j ∈ Finset.range k, q ^ (j + 1) = q * θ - θ * q ^ (k + 1) := by
  simp_rw [pow_succ _ (_ : ℕ), ← Finset.sum_mul]
  rw [geom_sum_eq hq.ne]
  field_simp [sub_ne_zero.mpr hq.ne]
  ring

/-- After division by the derivative scale at level `n`, the ideal
telescoping integrals equal the terminal mass up to the finite-depth
correction and a summable-weight error of order `1/n`. -/
public theorem chi_geometric_telescope {q θ : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hθ : 0 ≤ θ) :
    ∃ B ≥ 0, ∀ n : ℕ, 0 < n → ∀ k : ℕ, ∀ x : ℝ,
      |(x - q * θ) +
          (θ - q * θ) * ∑ j ∈ Finset.range k,
            q ^ (j + 1) * (((n + (j + 1) : ℕ) : ℝ) / n) ^ (1 / 3 : ℝ) -
          (x - θ * q ^ (k + 1))| ≤ B / n := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq.le]
  have hs : Summable (fun j : ℕ => q ^ (j + 1) * ((j + 1 : ℕ) : ℝ)) := by
    have hh := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnorm
    simpa only [pow_one, mul_comm] using ((summable_nat_add_iff 1).2 hh)
  let T := ∑' j : ℕ, q ^ (j + 1) * ((j + 1 : ℕ) : ℝ)
  have hT : 0 ≤ T := tsum_nonneg fun _ => by positivity
  have hθq : 0 ≤ θ - q * θ :=
    sub_nonneg.mpr (mul_le_of_le_one_left hθ hq₁.le)
  refine ⟨(θ - q * θ) * T, mul_nonneg hθq hT, ?_⟩
  intro n hn k x
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let A (j : ℕ) := (((n + (j + 1) : ℕ) : ℝ) / n) ^ (1 / 3 : ℝ)
  let f (j : ℕ) := q ^ (j + 1) * (A j - 1)
  have hsum : ∑ j ∈ Finset.range k, f j ≤ T / n := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ ∑ j ∈ Finset.range k, (q ^ (j + 1) * ((j + 1 : ℕ) : ℝ)) * (n : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro j _
        rw [mul_assoc, ← div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (chi_cube_root_ratio n hn (j + 1)).2 (pow_nonneg hq.le _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ (fun j _ => by positivity)) (inv_nonneg.mpr hnr.le)
  have heq : (x - q * θ) + (θ - q * θ) * ∑ j ∈ Finset.range k, q ^ (j + 1) * A j -
      (x - θ * q ^ (k + 1)) = (θ - q * θ) * ∑ j ∈ Finset.range k, f j := by
    simp only [f, mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [chi_geometric_identity hq₁ θ k]
    ring
  change |(x - q * θ) + (θ - q * θ) * ∑ j ∈ Finset.range k, q ^ (j + 1) * A j -
      (x - θ * q ^ (k + 1))| ≤ _
  rw [heq, abs_of_nonneg (mul_nonneg hθq
    (Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hq.le _) (chi_cube_root_ratio n hn (j + 1)).1)),
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hsum hθq

/-- The weights of all finer levels, divided by the weight of the first
level, have a uniform summable majorant. -/
public theorem chi_geometric_tail_bound {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    ∃ B ≥ 0, ∀ n : ℕ, 0 < n → ∀ k : ℕ,
      (∑ j ∈ Finset.range k, q ^ (n + j) * ((n + j : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ≤
        (q ^ n * (n : ℝ) ^ (1 / 3 : ℝ)) * B := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq.le]
  have hs : Summable (fun j : ℕ => q ^ j * (1 + (j : ℝ))) := by
    have hh := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnorm
    simpa only [mul_add, mul_one, pow_one, mul_comm] using (summable_geometric_of_norm_lt_one hnorm).add hh
  refine ⟨∑' j : ℕ, q ^ j * (1 + (j : ℝ)), tsum_nonneg fun j => by positivity, ?_⟩
  intro n hn k
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ ∑ j ∈ Finset.range k, (q ^ n * (n : ℝ) ^ (1 / 3 : ℝ)) * (q ^ j * (1 + (j : ℝ))) := by
      apply Finset.sum_le_sum
      intro j _
      have hR : (((n + j : ℕ) : ℝ) / n) ^ (1 / 3 : ℝ) ≤ 1 + (j : ℝ) := by
        have h := (chi_cube_root_ratio n hn j).2
        have hh : (j : ℝ) / n ≤ j := div_le_self (Nat.cast_nonneg _) h₁
        linarith only [h, hh]
      rw [Real.div_rpow (by positivity) hn'.le, div_le_iff₀ (Real.rpow_pos_of_pos hn' _)] at hR
      rw [pow_add]
      calc
        _ ≤ q ^ n * q ^ j * ((1 + (j : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hR (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun j _ => by positivity)) (by positivity)

end Phi44.Proofs
