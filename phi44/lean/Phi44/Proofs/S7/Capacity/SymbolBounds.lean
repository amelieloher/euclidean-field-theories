module

public import Phi44.Proofs.S7.Capacity.Symbol
import Phi44.Proofs.S7.Capacity.AliasSum
import Phi44.Proofs.S7.Capacity.ClearedBound
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform symbol bounds on a centered chart

Paper line 1064. Multiplying the phase bound (which uses at most
three halves of a power of the alias radius) by the inverse eigenvalue
still leaves a summable majorant.
-/

open Complex Finset
open scoped BigOperators

namespace Phi44.Proofs

private theorem capacity_radius_sq_le {k : Site} (hk : k ≠ 0) :
    (1 + capacityOffsetSize k) ^ 2 ≤ 10 * ∑ j, (k j : ℝ) ^ 2 := by
  have hk₁ := cap_centered_alias_noncentral_ge hk
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4))) (f := fun j => |(k j : ℝ)|)
  simp only [card_univ, Fintype.card_fin, Nat.cast_ofNat, sq_abs] at h
  change capacityOffsetSize k ^ 2 ≤ _ at h
  nlinarith only [h, hk₁, sq_nonneg (capacityOffsetSize k - 1)]

private theorem capacity_rpow_quotient {R : ℝ} (hR : 0 < R) :
    R ^ (3 / 2 : ℝ) / R ^ 2 = R ^ (-(1 / 2) : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_sub hR]
  norm_num

private theorem capacity_weight_norm {b : ℕ} [NeZero b] (hb : Odd b)
    {q : Fin 4 → ℂ} {x : Fin 4 → ℝ} (hx : ∀ j, |x j| ≤ Real.pi)
    (hq : ∀ j, ‖q j - (x j : ℂ)‖ ≤ 1 / 256)
    {k : Site} (hk : ∀ j, 2 * (k j).natAbs + 1 ≤ b) :
    ‖complexAliasWeight b q k‖ ≤ (4 + Real.exp 1) ^ 4 * ∏ j, (max 1 |(k j : ℝ)|)⁻¹ := by
  rw [complexAliasWeight, norm_prod]
  rw [show (4 + Real.exp 1) ^ 4 = ∏ _j : Fin 4, (4 + Real.exp 1) by simp,
    ← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => by
    rw [← div_eq_mul_inv]
    exact complexAliasFactor_alias_norm_le hb hx hq hk j

/-- A fine-momentum test growing at most as the alias radius to the
power three halves yields a bounded extension multiplier. -/
public theorem capacity_extension_symbol_bound {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ B > (0 : ℝ), ∀ (b s N : ℕ) [NeZero b] [NeZero s] [NeZero N],
      Odd b → ∀ (τ ν t : ℝ) (F : Matrix (TorusSite N) (TorusSite N) ℝ)
      (g : (Fin 4 → ℂ) → ℂ) (_hg : ∀ p n, g (capacityMomentumShift p n) = g p)
      (x : Fin 4 → ℝ) (q : Fin 4 → ℂ),
      (∀ j, |x j| ≤ Real.pi) → (∀ j, ‖q j - (x j : ℂ)‖ ≤ 1 / 256) →
      let L := capacityScaledAlias b s τ ν t F q
      ‖L 0‖ ≤ C →
      (∀ k ∈ (centredBlock b).erase 0, c * (∑ j, (k j : ℝ) ^ 2) ≤ ‖L k‖) →
      (1 / 512 : ℝ) ≤ (capacityExtensionDenominator ((centredBlock b).erase 0) 0
        (complexAliasWeight b q) L).re →
      ∀ M ≥ (0 : ℝ), (∀ k ∈ centredBlock b,
        ‖g (complexAliasMomentum b q k)‖ ≤ M * (1 + capacityOffsetSize k) ^ (3 / 2 : ℝ)) →
      ‖capacityExtensionSymbol b s τ ν t F g q‖ ≤ B * M := by
  let G (k : Site) := (1 + capacityOffsetSize k) ^ (-(1 / 2) : ℝ) *
    ∏ j, (max 1 |(k j : ℝ)|)⁻¹
  have hG : Summable G := capacity_alias_majorant_summable
  have hG₀ (k : Site) : 0 ≤ G k :=
    mul_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one (sum_nonneg fun _ _ => abs_nonneg _)) _)
      (prod_nonneg fun _ _ => inv_nonneg.mpr (le_trans zero_le_one (le_max_left _ _)))
  have hGsum : 0 ≤ ∑' k, G k := tsum_nonneg hG₀
  let A := (4 + Real.exp 1) ^ 4
  let B := (A + C * (10 * A / c * ∑' k, G k)) * 512
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by
    dsimp only [B]
    positivity
  refine ⟨B, hB, ?_⟩
  intro b s N _ _ _ hb τ ν t F g hg x q hx hq L hL0 hL hD M hM htest
  let U (k : Site) := g (complexAliasMomentum b q k)
  let f := complexAliasWeight b q
  have hLpos (k : Site) (hk : k ∈ (centredBlock b).erase 0) : 0 < ‖L k‖ :=
    hc.trans_le ((le_mul_of_one_le_right hc.le (cap_centered_alias_noncentral_ge (ne_of_mem_erase hk))).trans
      (hL k hk))
  have hzero : (0 : Site) ∈ centredBlock b := by
    apply Fintype.mem_piFinset.mpr
    intro j
    simp only [Pi.zero_apply, Finset.mem_filter, Finset.mem_Icc, neg_nonpos,
      Int.natCast_nonneg, abs_zero, mul_zero, true_and]
    exact_mod_cast NeZero.pos b
  rw [capacityExtensionSymbol_eq_centered hb τ ν t F g hg q
    (fun k hk => norm_pos_iff.mp (hLpos k hk))]
  have hcentral : ‖U 0 * f 0‖ ≤ M * A := by
    have ht : ‖U 0‖ ≤ M := by
      simpa [U, capacityOffsetSize] using htest 0 hzero
    have hf : ‖f 0‖ ≤ A := by
      simpa [f, A] using capacity_weight_norm hb hx hq (cap_centered_alias_bound hzero)
    rw [norm_mul]
    exact mul_le_mul ht hf (norm_nonneg _) hM
  have hterm (k : Site) (hk : k ∈ (centredBlock b).erase 0) :
      ‖U k * f k / L k‖ ≤ M * (10 * A / c) * G k := by
    let R := 1 + capacityOffsetSize k
    let V := ∏ j : Fin 4, (max 1 |(k j : ℝ)|)⁻¹
    have hR : 0 < R := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => abs_nonneg _)
    have hV : 0 ≤ V := prod_nonneg fun _ _ => inv_nonneg.mpr (le_trans zero_le_one (le_max_left _ _))
    have hden : c * R ^ 2 / 10 ≤ ‖L k‖ := by
      refine le_trans ?_ (hL k hk)
      apply (div_le_iff₀ (by norm_num)).mpr
      linarith only [mul_le_mul_of_nonneg_left (capacity_radius_sq_le (ne_of_mem_erase hk)) hc.le]
    rw [norm_div, norm_mul]
    calc
      _ ≤ ((M * R ^ (3 / 2 : ℝ)) * (A * V)) / (c * R ^ 2 / 10) :=
        div_le_div₀ (by positivity)
          (mul_le_mul (htest k (mem_of_mem_erase hk))
            (capacity_weight_norm hb hx hq (cap_centered_alias_bound (mem_of_mem_erase hk)))
            (norm_nonneg _) (by positivity)) (by positivity) hden
      _ = M * (10 * A / c) * G k := by
        change _ = _ * (R ^ (-(1 / 2) : ℝ) * V)
        rw [← capacity_rpow_quotient hR]
        ring_nf
  have hsum : ‖∑ k ∈ (centredBlock b).erase 0, U k * f k / L k‖ ≤
      M * (10 * A / c) * ∑' k, G k := by
    refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hG.sum_le_tsum _ (fun k _ => hG₀ k)) (by positivity)
  change ‖(U 0 * f 0 + L 0 * ∑ k ∈ (centredBlock b).erase 0, U k * f k / L k) /
    capacityExtensionDenominator ((centredBlock b).erase 0) 0 f L‖ ≤ _
  rw [norm_div]
  refine (div_le_div₀ (by positivity : 0 ≤ M * A + C * (M * (10 * A / c) * ∑' k, G k)) ?_
    (by norm_num) (hD.trans (re_le_norm _))).trans_eq ?_
  · refine (norm_add_le ..).trans (add_le_add hcentral ?_)
    rw [norm_mul]
    exact mul_le_mul hL0 hsum (norm_nonneg _) hC.le
  · dsimp only [B]
    ring

end Phi44.Proofs
