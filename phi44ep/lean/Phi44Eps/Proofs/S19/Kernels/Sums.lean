module

public import Phi44Eps.Statements.S19.KernelStatements
import Phi44Eps.Proofs.Foundations.Pressure.Cubes
import Phi44Eps.Proofs.S19.Kernels.Setup
import Phi44Eps.Proofs.S19.Kernels.Sigma
import Phi44Eps.Proofs.S19.Kernels.Symbol
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Lemma 19.5(ii): the sums over the momenta

Paper `paper/phi44eps.tex`, lines 8285–8293. With `u = r|p|` and `τ = r/R` the summands are at most `C K / (u² (τ' + u)²)`, with `τ' = K = 1` for the first sum and `τ' = τ`, `K = ρ⁻³ τ⁴` for the second one. In place of the comparison
with an integral, the momenta are counted in the shells `|k|_∞ = m`, which have at most `26 m²` elements, and `∑_m h (τ' + hm)⁻² ≤ 1/τ'`.
-/

public section

open Finset

namespace Phi44Eps.Proofs.BlockSymbol

/-! ### Shells -/

section Shell

variable {N : ℕ} [NeZero N]

/-- `|k|_∞` for the representative of `k` in the cube. -/
private def supRep (k : TorusSite N) : ℕ := univ.sup fun i => (torusRep k i).natAbs

omit [NeZero N] in
private theorem supRep_le_iff (k : TorusSite N) (m : ℕ) : supRep k ≤ m ↔ torusRep k ∈ box m := by
  simp only [supRep, Finset.sup_le_iff, mem_univ, true_imp_iff, box, Fintype.mem_piFinset, mem_Icc]
  exact forall_congr' fun i => by omega

omit [NeZero N] in
private theorem torusRep_injective : Function.Injective (torusRep : TorusSite N → Site) := fun x y h => by
  rw [← torusProj_torusRep x, h, torusProj_torusRep]

omit [NeZero N] in
private theorem supRep_pos {k : TorusSite N} (hk : k ≠ 0) : 1 ≤ supRep k := by
  by_contra h
  have h1 : supRep k ≤ 0 := by omega
  rw [supRep_le_iff] at h1
  refine hk ?_
  rw [← torusProj_torusRep k]
  funext i
  have h2 := Fintype.mem_piFinset.1 h1 i
  simp only [Nat.cast_zero, neg_zero, Icc_self, mem_singleton] at h2
  simp [torusProj, h2]

private theorem supRep_le (k : TorusSite N) : supRep k ≤ N := by
  refine Finset.sup_le fun i _ => ?_
  have h : (torusRep k i).natAbs ≤ N / 2 := by
    simp only [torusRep, Int.natAbs_neg]
    exact ZMod.natAbs_valMinAbs_le _
  omega

private theorem card_shell (m : ℕ) : (#{k : TorusSite N | supRep k = m + 1} : ℝ) ≤ 26 * ((m : ℝ) + 1) ^ 2 := by
  have hsub : box m ⊆ box (m + 1) := fun x hx => by
    simp only [box, Fintype.mem_piFinset, mem_Icc] at hx ⊢
    exact fun i => ⟨by have := (hx i).1; push_cast; omega, by have := (hx i).2; push_cast; omega⟩
  have h1 : #{k : TorusSite N | supRep k = m + 1} ≤ #(box (m + 1) \ box m) := by
    refine card_le_card_of_injOn torusRep (fun k hk => ?_) torusRep_injective.injOn
    have hk' : supRep k = m + 1 := by simpa using hk
    rw [mem_coe, mem_sdiff, ← supRep_le_iff, ← supRep_le_iff]
    omega
  refine (Nat.cast_le.2 h1).trans ?_
  rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), Pressure.card_box, Pressure.card_box]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

private theorem supRep_le_norm (k : TorusSite N) : 2 * Real.pi / N * supRep k ≤ ‖zoneMomentum k‖ := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup univ ⟨0, mem_univ _⟩ fun i => (torusRep k i).natAbs
  have h1 : zoneMomentum k i = 2 * Real.pi / N * torusRep k i := by simp [zoneMomentum, siteToSpace]
  have h2 := PiLp.norm_apply_le (zoneMomentum k) i
  rw [h1, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)] at h2
  rw [supRep, hi, Nat.cast_natAbs, Int.cast_abs]
  exact h2

private theorem telescope {τ h : ℝ} (hτ : 0 < τ) (hh : 0 < h) (M : ℕ) : ∑ m ∈ range M, h / (τ + h * (m + 1)) ^ 2 ≤ 1 / τ - 1 / (τ + h * M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ]
    have h1 : 0 < τ + h * M := by positivity
    have h2 : 0 < τ + h * (M + 1) := by positivity
    have h3 : h / (τ + h * (M + 1)) ^ 2 ≤ 1 / (τ + h * M) - 1 / (τ + h * (M + 1)) := by
      rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : 0 ≤ h ^ 2 * (τ + h * (M + 1)) := by positivity
      nlinarith
    push_cast
    linarith

/-- The sum over the momenta `p ≠ 0` of a function that is at most `K / (u² (τ + u)²)`, `u = r|p|`. -/
private theorem sum_ne_zero_le {g : TorusSite N → ℝ} {r τ K : ℝ} (hr : 0 < r) (hτ : 0 < τ) (hK : 0 ≤ K)
    (hg : ∀ k, k ≠ 0 → g k ≤ K / ((r * ‖zoneMomentum k‖) ^ 2 * (τ + r * ‖zoneMomentum k‖) ^ 2)) : 1 / (N : ℝ) ^ 3 * ∑ k with k ≠ 0, g k ≤ K / (r ^ 3 * τ) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  set h := r * (2 * Real.pi / N) with hh
  have h0 : 0 < h := by positivity
  let G : ℕ → ℝ := fun n => K / ((h * n) ^ 2 * (τ + h * n) ^ 2)
  have h1 : ∑ k with k ≠ 0, g k ≤ ∑ k : TorusSite N with k ≠ 0, G (supRep k) := by
    refine sum_le_sum fun k hk => ?_
    have hk0 : k ≠ 0 := by simpa using hk
    have h2 : (0 : ℝ) < supRep k := Nat.cast_pos.2 (supRep_pos hk0)
    have h3 : h * supRep k ≤ r * ‖zoneMomentum k‖ := by
      rw [hh, mul_assoc]
      exact mul_le_mul_of_nonneg_left (supRep_le_norm k) hr.le
    refine (hg k hk0).trans (div_le_div_of_nonneg_left hK (by positivity) ?_)
    gcongr
  have h2 : ∑ k : TorusSite N with k ≠ 0, G (supRep k) ≤ ∑ m ∈ range N, 26 * ((m : ℝ) + 1) ^ 2 * G (m + 1) := by
    rw [← sum_fiberwise_of_maps_to (s := ({k : TorusSite N | k ≠ 0} : Finset _)) (t := range N) (g := fun k => supRep k - 1)
      (fun k hk => by have h3 := supRep_pos (by simpa using hk : k ≠ 0); have h4 := supRep_le k; rw [mem_range]; omega)]
    refine sum_le_sum fun m _ => ?_
    have hG : 0 ≤ G (m + 1) := by positivity
    have h3 : ∀ k ∈ ({k ∈ ({k : TorusSite N | k ≠ 0} : Finset _) | supRep k - 1 = m} : Finset _), supRep k = m + 1 := fun k hk => by
      simp only [mem_filter, mem_univ, true_and] at hk
      have := supRep_pos hk.1
      omega
    rw [sum_congr rfl fun k hk => by rw [h3 k hk], sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans (Nat.cast_le.2 (card_le_card fun k hk => ?_)) (card_shell (N := N) m)) hG
    simpa using h3 k hk
  have h3 : ∑ m ∈ range N, 26 * ((m : ℝ) + 1) ^ 2 * G (m + 1) = 26 * K / h ^ 3 * ∑ m ∈ range N, h / (τ + h * (m + 1)) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    have h4 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h5 : τ + h * ((m : ℝ) + 1) ≠ 0 := by positivity
    simp only [G]
    push_cast
    field_simp
  have h4 : ∑ m ∈ range N, h / (τ + h * (m + 1)) ^ 2 ≤ 1 / τ := (telescope hτ h0 N).trans (sub_le_self _ (by positivity))
  have h5 : 26 * K / h ^ 3 * (1 / τ) = (N : ℝ) ^ 3 * (26 / (2 * Real.pi) ^ 3 * (K / (r ^ 3 * τ))) := by
    rw [hh]
    field_simp
  have h6 : 26 / (2 * Real.pi) ^ 3 ≤ 1 := by
    rw [div_le_one (by positivity)]
    calc (26 : ℝ) ≤ (2 * 3) ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_three]) 3
  have h7 : ∑ k with k ≠ 0, g k ≤ (N : ℝ) ^ 3 * (K / (r ^ 3 * τ)) := by
    refine (h1.trans (h2.trans h3.le)).trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans (h5.trans_le ?_))
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) h6) (by positivity)
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity), mul_comm (K / _)]
  exact h7

end Shell

/-! ### The summands -/

private theorem pow_four_mul_exp_le (u : ℝ) : u ^ 4 * Real.exp (-(u ^ 2 / 4)) ≤ 32 := by
  have h1 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ u ^ 2 / 4)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  nlinarith [sq_nonneg u]

/-- The summand of the first sum. -/
private theorem first_bound {u α ρ : ℝ} (hu : 0 < u) (hα1 : α ≤ 8 / 5) (hρ : 0 < ρ) :
    Real.exp (-(u ^ 2 / 4)) * (u ^ 2 * (1 + u) ^ 2) ≤ 128 * (ρ + min 1 u ^ α) := by
  have hE := Real.exp_pos (-(u ^ 2 / 4))
  rcases le_total u 1 with h | h
  · rw [min_eq_right h]
    have h1 : u ^ 2 ≤ u ^ α := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hu h (by push_cast; linarith)
    have h2 : Real.exp (-(u ^ 2 / 4)) ≤ 1 := Real.exp_le_one_iff.2 (by have := sq_nonneg u; linarith)
    have h3 : (1 + u) ^ 2 ≤ 4 := by nlinarith
    calc Real.exp (-(u ^ 2 / 4)) * (u ^ 2 * (1 + u) ^ 2) ≤ 1 * (u ^ α * 4) := by gcongr
      _ ≤ _ := by have : 0 < u ^ α := Real.rpow_pos_of_pos hu _; linarith
  · rw [min_eq_left h, Real.one_rpow]
    have h1 : u ^ 2 * (1 + u) ^ 2 ≤ 4 * u ^ 4 := by
      have : (1 + u) ^ 2 ≤ (2 * u) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      calc u ^ 2 * (1 + u) ^ 2 ≤ u ^ 2 * (2 * u) ^ 2 := mul_le_mul_of_nonneg_left this (sq_nonneg u)
        _ = _ := by ring
    have h2 := pow_four_mul_exp_le u
    have h3 := mul_le_mul_of_nonneg_left h1 hE.le
    linarith

/-- The summand of the second sum, with `ρ = τ^α`. -/
private theorem second_bound {u α τ : ℝ} (hu : 0 < u) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hα : 3 / 2 ≤ α) :
    (τ ^ α) ^ 3 * (Real.exp (-(u ^ 2 / 4)) * (u ^ 2 * (τ + u) ^ 2)) ≤ 128 * (τ ^ 4 * (τ ^ α + min 1 u ^ α) ^ 3) := by
  have hE := Real.exp_pos (-(u ^ 2 / 4))
  have hρ : 0 < τ ^ α := Real.rpow_pos_of_pos hτ _
  have e (x : ℝ) (hx : 0 < x) : (x ^ α) ^ 3 = x ^ 4 * x ^ (3 * α - 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
    congr 1
    push_cast
    ring
  rcases le_total u 1 with h | h
  · rw [min_eq_right h]
    set M := max τ u with hM
    have hM0 : 0 < M := lt_max_of_lt_left hτ
    have h1 : M ^ α ≤ τ ^ α + u ^ α := by
      have h2 : 0 < u ^ α := Real.rpow_pos_of_pos hu _
      rcases max_choice τ u with h3 | h3 <;> rw [hM, h3] <;> linarith
    have h2 : u ^ 2 * (τ + u) ^ 2 ≤ 4 * M ^ 4 := by
      have h3 : u ≤ M := le_max_right _ _
      have h4 : τ + u ≤ 2 * M := by linarith [le_max_left τ u]
      calc u ^ 2 * (τ + u) ^ 2 ≤ M ^ 2 * (2 * M) ^ 2 := by gcongr
        _ = _ := by ring
    have h3 : Real.exp (-(u ^ 2 / 4)) ≤ 1 := Real.exp_le_one_iff.2 (by have := sq_nonneg u; linarith)
    have h4 : τ ^ (3 * α - 4) ≤ M ^ (3 * α - 4) := Real.rpow_le_rpow hτ.le (le_max_left _ _) (by linarith)
    calc (τ ^ α) ^ 3 * (Real.exp (-(u ^ 2 / 4)) * (u ^ 2 * (τ + u) ^ 2)) ≤ (τ ^ α) ^ 3 * (1 * (4 * M ^ 4)) := by gcongr
      _ = 4 * (τ ^ 4 * (M ^ 4 * τ ^ (3 * α - 4))) := by rw [e τ hτ]; ring
      _ ≤ 4 * (τ ^ 4 * (M ^ 4 * M ^ (3 * α - 4))) := by gcongr
      _ = 4 * (τ ^ 4 * (M ^ α) ^ 3) := by rw [e M hM0]
      _ ≤ 4 * (τ ^ 4 * (τ ^ α + u ^ α) ^ 3) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ τ ^ 4 * (τ ^ α + u ^ α) ^ 3 := by positivity
        linarith
  · rw [min_eq_left h, Real.one_rpow]
    have h1 : u ^ 2 * (τ + u) ^ 2 ≤ 4 * u ^ 4 := by
      have : (τ + u) ^ 2 ≤ (2 * u) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      calc u ^ 2 * (τ + u) ^ 2 ≤ u ^ 2 * (2 * u) ^ 2 := mul_le_mul_of_nonneg_left this (sq_nonneg u)
        _ = _ := by ring
    have h2 : Real.exp (-(u ^ 2 / 4)) * (u ^ 2 * (τ + u) ^ 2) ≤ 128 := by
      have h3 := mul_le_mul_of_nonneg_left h1 hE.le
      linarith [pow_four_mul_exp_le u]
    have h3 : (τ ^ α) ^ 3 ≤ τ ^ 4 := by
      rw [e τ hτ]
      exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hτ.le hτ1 (by linarith))
    have h4 : 1 ≤ (τ ^ α + 1) ^ 3 := one_le_pow₀ (by linarith)
    calc (τ ^ α) ^ 3 * (Real.exp (-(u ^ 2 / 4)) * (u ^ 2 * (τ + u) ^ 2)) ≤ τ ^ 4 * 128 := mul_le_mul h3 h2 (by positivity) (by positivity)
      _ = 128 * (τ ^ 4 * 1) := by ring
      _ ≤ _ := by gcongr

/-! ### The two sums -/

variable {B : UpperBlock} {C₀ c₀ : ℝ}

private theorem zone_norm_pos {N : ℕ} [NeZero N] {k : TorusSite N} (hk : k ≠ 0) : 0 < ‖zoneMomentum k‖ := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have h : (0 : ℝ) < supRep k := Nat.cast_pos.2 (supRep_pos hk)
  exact lt_of_lt_of_le (by positivity) (supRep_le_norm k)

/-- What (i) gives for the numerator and the denominator. -/
private theorem summand_le (hB : BlockFacts C₀ c₀ B) {c : ℝ} (hc : 0 < c) (hmin : ∀ p ∈ brillouinZone, c * (B.ρ + min 1 (B.r * ‖p‖) ^ B.α) ≤ B.s p) (k : TorusSite B.N) (j : ℕ) :
    (1 - B.s (B.mom k)) / B.σ k ^ j ≤ (2 / c) ^ j * (Real.exp (-((B.r * ‖zoneMomentum k‖) ^ 2 / 4)) / (B.ρ + min 1 (B.r * ‖zoneMomentum k‖) ^ B.α) ^ j) := by
  have h1 := one_sub_le_exp hB (zone_mem k)
  have h2 := hmin _ (zone_mem k)
  have h3 := half_le_sigma hB k
  rw [mom_eq] at h3 ⊢
  have h4 : 0 < B.ρ + min 1 (B.r * ‖zoneMomentum k‖) ^ B.α :=
    add_pos_of_pos_of_nonneg (rho_pos hB) (Real.rpow_nonneg (le_min zero_le_one (mul_nonneg hB.contractive.pos.le (norm_nonneg _))) _)
  set W := B.ρ + min 1 (B.r * ‖zoneMomentum k‖) ^ B.α
  have h5 : c / 2 * W ≤ B.σ k := by linarith
  have h6 : Real.exp (-(1 / 4 * B.r ^ 2 * ‖zoneMomentum k‖ ^ 2)) = Real.exp (-((B.r * ‖zoneMomentum k‖) ^ 2 / 4)) := by
    congr 1
    ring
  rw [h6] at h1
  calc (1 - B.s (zoneMomentum k)) / B.σ k ^ j ≤ Real.exp (-((B.r * ‖zoneMomentum k‖) ^ 2 / 4)) / (c / 2 * W) ^ j :=
        div_le_div₀ (Real.exp_pos _).le h1 (by positivity) (pow_le_pow_left₀ (by positivity) h5 j)
    _ = _ := by
      rw [mul_pow (c / 2), ← inv_div 2 c, inv_pow]
      have h7 : 0 < (2 / c) ^ j := by positivity
      field_simp

/-- The term of the momentum zero. -/
private theorem zero_term_le (hB : BlockFacts C₀ c₀ B) (j : ℕ) : 1 / (B.N : ℝ) ^ 3 * ((1 - B.s (B.mom 0)) / B.σ 0 ^ j) ≤ 2 ^ j * ((B.r / B.R) ^ 3 / (B.r ^ 3 * B.ρ ^ j)) := by
  have hr := hB.contractive.pos
  have hR : 0 < B.R := hr.trans hB.contractive.lt
  have hρ := rho_pos hB
  have h1 : (1 - B.s (B.mom 0)) / B.σ 0 ^ j ≤ 1 / (B.ρ / 2) ^ j :=
    div_le_div₀ zero_le_one (by linarith [rho_le_s hB (B.mom 0)]) (by positivity) (pow_le_pow_left₀ (by positivity) (half_rho_le hB) j)
  have h2 : 1 / (B.N : ℝ) ^ 3 ≤ 1 / B.R ^ 3 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hR.le hB.le_side 3)
  calc 1 / (B.N : ℝ) ^ 3 * ((1 - B.s (B.mom 0)) / B.σ 0 ^ j) ≤ 1 / B.R ^ 3 * (1 / (B.ρ / 2) ^ j) :=
        mul_le_mul h2 h1 (div_nonneg (one_sub_bounds hB _).1 (pow_nonneg ((by positivity : 0 ≤ B.ρ / 2).trans (half_rho_le hB)) _)) (by positivity)
    _ = _ := by
      rw [div_pow, div_pow]
      field_simp

private theorem split_zero {N : ℕ} [NeZero N] (g : TorusSite N → ℝ) : ∑ k, g k = g 0 + ∑ k with k ≠ 0, g k := by
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun k : TorusSite N => k = 0), Finset.filter_eq' univ (0 : TorusSite N)]
  simp

private theorem mass_le (hB : BlockFacts C₀ c₀ B) : B.d / B.r ^ 3 ≤ C₀ * B.r ^ (-3 - B.α) := by
  have hr := hB.contractive.pos
  have h1 : B.r ^ (-3 - B.α) = (B.r ^ 3 * B.r ^ B.α)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr, ← Real.rpow_neg hr.le]
    congr 1
    push_cast
    ring
  have h2 : 0 < B.r ^ B.α := Real.rpow_pos_of_pos hr _
  rw [h1, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  calc B.d * (B.r ^ 3 * B.r ^ B.α) = B.d * B.r ^ B.α * B.r ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hB.mass_mul_le (by positivity)

private theorem ratio_mem (hB : BlockFacts C₀ c₀ B) : 0 < B.r / B.R ∧ B.r / B.R ≤ 1 := by
  have hR : 0 < B.R := hB.contractive.pos.trans hB.contractive.lt
  exact ⟨div_pos hB.contractive.pos hR, (div_le_one hR).2 hB.contractive.lt.le⟩

private theorem first_sum (hB : BlockFacts C₀ c₀ B) {c : ℝ} (hc : 0 < c) (hmin : ∀ p ∈ brillouinZone, c * (B.ρ + min 1 (B.r * ‖p‖) ^ B.α) ≤ B.s p) :
    B.d / B.N ^ 3 * ∑ k, (1 - B.s (B.mom k)) / B.σ k ≤ (2 + 256 / c) * C₀ * B.r ^ (-3 - B.α) := by
  have hr := hB.contractive.pos
  have hd := mass_pos hB
  have hρ := rho_pos hB
  obtain ⟨a1, a2⟩ := alpha_mem hB
  obtain ⟨t0, t1⟩ := ratio_mem hB
  have h1 : 1 / (B.N : ℝ) ^ 3 * ∑ k with k ≠ 0, (1 - B.s (B.mom k)) / B.σ k ≤ 256 / c / (B.r ^ 3 * 1) := by
    refine sum_ne_zero_le hr one_pos (by positivity) fun k hk => ?_
    have hu : 0 < B.r * ‖zoneMomentum k‖ := mul_pos hr (zone_norm_pos hk)
    have h2 := summand_le hB hc hmin k 1
    rw [pow_one, pow_one, pow_one] at h2
    refine h2.trans ?_
    have hW : 0 < B.ρ + min 1 (B.r * ‖zoneMomentum k‖) ^ B.α := add_pos_of_pos_of_nonneg hρ (Real.rpow_nonneg (le_min zero_le_one hu.le) _)
    have h3 := first_bound hu a2 hρ
    calc _ ≤ 2 / c * (128 / ((B.r * ‖zoneMomentum k‖) ^ 2 * (1 + B.r * ‖zoneMomentum k‖) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ hW (by positivity)]
          exact h3
      _ = _ := by ring
  have h2 := zero_term_le hB 1
  rw [pow_one, pow_one, pow_one] at h2
  have h3 : 2 * ((B.r / B.R) ^ 3 / (B.r ^ 3 * B.ρ)) ≤ 2 / B.r ^ 3 := by
    have h4 : (B.r / B.R) ^ 3 ≤ B.ρ := by
      rw [hB.rho_eq, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge t0 t1 (by push_cast; linarith)
    have h5 : (B.r / B.R) ^ 3 / (B.r ^ 3 * B.ρ) ≤ 1 / B.r ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    calc _ ≤ 2 * (1 / B.r ^ 3) := mul_le_mul_of_nonneg_left h5 zero_le_two
      _ = _ := by ring
  calc B.d / B.N ^ 3 * ∑ k, (1 - B.s (B.mom k)) / B.σ k
      = B.d * (1 / (B.N : ℝ) ^ 3 * ((1 - B.s (B.mom 0)) / B.σ 0) + 1 / (B.N : ℝ) ^ 3 * ∑ k with k ≠ 0, (1 - B.s (B.mom k)) / B.σ k) := by rw [split_zero]; ring
    _ ≤ B.d * (2 / B.r ^ 3 + 256 / c / (B.r ^ 3 * 1)) := mul_le_mul_of_nonneg_left (add_le_add (h2.trans h3) h1) hd.le
    _ = (2 + 256 / c) * (B.d / B.r ^ 3) := by ring
    _ ≤ (2 + 256 / c) * (C₀ * B.r ^ (-3 - B.α)) := mul_le_mul_of_nonneg_left (mass_le hB) (by positivity)
    _ = _ := by ring

private theorem second_sum (hB : BlockFacts C₀ c₀ B) {c : ℝ} (hc : 0 < c) (hmin : ∀ p ∈ brillouinZone, c * (B.ρ + min 1 (B.r * ‖p‖) ^ B.α) ≤ B.s p) :
    B.d / B.N ^ 3 * ∑ k, (1 - B.s (B.mom k)) / B.σ k ^ 3 ≤ (8 + (2 / c) ^ 3 * 128) * C₀ * B.r ^ (-3 - B.α) * B.ρ ^ (3 / B.α - 3) := by
  have hr := hB.contractive.pos
  have hd := mass_pos hB
  have hρ := rho_pos hB
  obtain ⟨a1, a2⟩ := alpha_mem hB
  obtain ⟨t0, t1⟩ := ratio_mem hB
  have h1 : 1 / (B.N : ℝ) ^ 3 * ∑ k with k ≠ 0, (1 - B.s (B.mom k)) / B.σ k ^ 3 ≤ (2 / c) ^ 3 * 128 * ((B.r / B.R) ^ 4 / B.ρ ^ 3) / (B.r ^ 3 * (B.r / B.R)) := by
    refine sum_ne_zero_le hr t0 (by positivity) fun k hk => ?_
    have hu : 0 < B.r * ‖zoneMomentum k‖ := mul_pos hr (zone_norm_pos hk)
    refine (summand_le hB hc hmin k 3).trans ?_
    have hW : 0 < B.ρ + min 1 (B.r * ‖zoneMomentum k‖) ^ B.α := add_pos_of_pos_of_nonneg hρ (Real.rpow_nonneg (le_min zero_le_one hu.le) _)
    have h3 := second_bound hu t0 t1 a1
    rw [← hB.rho_eq] at h3
    calc _ ≤ (2 / c) ^ 3 * (128 * ((B.r / B.R) ^ 4 / B.ρ ^ 3) / ((B.r * ‖zoneMomentum k‖) ^ 2 * (B.r / B.R + B.r * ‖zoneMomentum k‖) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← mul_div_assoc, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
      _ = _ := by ring
  have h2 := zero_term_le hB 3
  have h3 : (B.r / B.R) ^ 3 / B.ρ ^ 3 = B.ρ ^ (3 / B.α - 3) := by
    have h4 : B.ρ ^ (3 / B.α) = (B.r / B.R) ^ 3 := by
      rw [hB.rho_eq, ← Real.rpow_mul t0.le, mul_div_cancel₀ _ (by linarith : B.α ≠ 0), ← Real.rpow_natCast]
      norm_num
    rw [Real.rpow_sub hρ, h4, ← Real.rpow_natCast B.ρ 3]
    norm_num
  calc B.d / B.N ^ 3 * ∑ k, (1 - B.s (B.mom k)) / B.σ k ^ 3
      = B.d * (1 / (B.N : ℝ) ^ 3 * ((1 - B.s (B.mom 0)) / B.σ 0 ^ 3) + 1 / (B.N : ℝ) ^ 3 * ∑ k with k ≠ 0, (1 - B.s (B.mom k)) / B.σ k ^ 3) := by rw [split_zero]; ring
    _ ≤ B.d * (2 ^ 3 * ((B.r / B.R) ^ 3 / (B.r ^ 3 * B.ρ ^ 3)) + (2 / c) ^ 3 * 128 * ((B.r / B.R) ^ 4 / B.ρ ^ 3) / (B.r ^ 3 * (B.r / B.R))) := mul_le_mul_of_nonneg_left (add_le_add h2 h1) hd.le
    _ = (8 + (2 / c) ^ 3 * 128) * (B.d / B.r ^ 3) * ((B.r / B.R) ^ 3 / B.ρ ^ 3) := by
      generalize B.r / B.R = t at t0
      field_simp
      ring
    _ ≤ (8 + (2 / c) ^ 3 * 128) * (C₀ * B.r ^ (-3 - B.α)) * ((B.r / B.R) ^ 3 / B.ρ ^ 3) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mass_le hB) (by positivity)) (by positivity)
    _ = _ := by rw [h3]; ring

end BlockSymbol

open BlockSymbol in
/-- **Lemma 19.5(ii)** (`Phi44Eps.BlockKernels.partSums.Stmt`). -/
theorem blockKernelsSums : Phi44Eps.BlockKernels.partSums.Stmt := by
  refine forUpperConstants_of_block (P := fun C _ _ B => B.d / B.N ^ 3 * ∑ k, (1 - B.s (B.mom k)) / B.σ k ≤ C * B.r ^ (-3 - B.α) ∧
    B.d / B.N ^ 3 * ∑ k, (1 - B.s (B.mom k)) / B.σ k ^ 3 ≤ C * B.r ^ (-3 - B.α) * B.ρ ^ (3 / B.α - 3)) fun C₀ c₀ hC₀ _ => ?_
  obtain ⟨c, hc, hmin⟩ := exists_lower_min hC₀
  refine ⟨(2 + 256 / c) * C₀ + (8 + (2 / c) ^ 3 * 128) * C₀, by positivity, 1, one_pos, fun B hB => ?_⟩
  have h0 : 0 ≤ B.r ^ (-3 - B.α) := Real.rpow_nonneg hB.contractive.pos.le _
  have h1 : 0 ≤ B.ρ ^ (3 / B.α - 3) := Real.rpow_nonneg (rho_pos hB).le _
  refine ⟨(first_sum hB hc (hmin hB)).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) h0),
    (second_sum hB hc (hmin hB)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) h0) h1)⟩

end Phi44Eps.Proofs
