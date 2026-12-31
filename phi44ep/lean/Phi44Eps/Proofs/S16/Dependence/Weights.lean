module

public import Phi44Eps.Defs.S16.Sizes
import Phi44Eps.Proofs.Foundations.PacketWave.LatticeSums
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S9.Size.TorusHeat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sums of the weights `e^{-c|x|/ρ}` over the torus

Paper `paper/phi44eps.tex`, lines 6693–6699. The weight sums to `O(ρ³)`, also with a linear factor; it changes by at most a factor `e_ρ(x-y)⁻¹` if the point of view moves from `x` to `y`; and the geometric
mean of the bounds `e` and `e^{-1/3} T^{1/3}` is `e^{1/3} T^{1/6}`.
-/

public section

open Finset

namespace Phi44Eps.Proofs.Dependence

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem decayWeight_pos (c ρ : ℝ) (x : TorusSite N) : 0 < decayWeight c ρ x := Real.exp_pos _

omit [NeZero N] in
theorem decayWeight_le_one {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ) (x : TorusSite N) : decayWeight c ρ x ≤ 1 := by
  have := FiniteSet.torusNorm_nonneg x
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))

theorem decayWeight_neg (c ρ : ℝ) (x : TorusSite N) : decayWeight c ρ (-x) = decayWeight c ρ x := by
  rw [decayWeight, decayWeight, ObsSize.torusNorm_neg]

omit [NeZero N] in
theorem decayWeight_anti {c c' ρ : ℝ} (h : c ≤ c') (hρ : 0 ≤ ρ) (x : TorusSite N) : decayWeight c' ρ x ≤ decayWeight c ρ x :=
  Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (FiniteSet.torusNorm_nonneg x)) hρ))

omit [NeZero N] in
theorem decayWeight_rpow (c ρ a : ℝ) (x : TorusSite N) : decayWeight c ρ x ^ a = decayWeight (c * a) ρ x := by
  rw [decayWeight, decayWeight, ← Real.exp_mul]
  congr 1
  ring

omit [NeZero N] in
/-- `e_ρ(y-z) e_ρ(x-y) ≤ e_ρ(x-z)`. -/
theorem decayWeight_mul_le {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ) (x y z : TorusSite N) : decayWeight c ρ (x - y) * decayWeight c ρ (y - z) ≤ decayWeight c ρ (x - z) := by
  rw [decayWeight, decayWeight, decayWeight, ← Real.exp_add, Real.exp_le_exp, ← neg_add, ← add_div, ← mul_add]
  have h := FiniteSet.torusNorm_add_le (x - y) (y - z)
  rw [sub_add_sub_cancel] at h
  exact neg_le_neg (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hc) hρ)

/-- `∑_y e^{-6|y|/r} ≤ 512 r³` on the torus, for `r ≥ 1`. -/
private theorem sum_exp_le {r : ℝ} (hr : 1 ≤ r) : ∑ x : TorusSite N, Real.exp (-(6 * torusNorm x / r)) ≤ 512 * r ^ 3 := by
  have hr0 : 0 < r := by linarith
  obtain ⟨h1, h2⟩ := PacketWave.summable_and_tsum_inv_sq_le hr
  have h0 : 0 ≤ fun n : ℤ => (1 + ((n : ℝ) / r) ^ 2)⁻¹ := fun n => by positivity
  obtain ⟨h3, h4⟩ := PacketWave.summable_and_tsum_prod_le h0 h1
  have hy (y : Site) : Real.exp (-(6 * siteNorm y / r)) ≤ ∏ i, (1 + ((y i : ℝ) / r) ^ 2)⁻¹ := by
    have hk (i : Fin 3) : Real.exp (-(2 * siteNorm y / r)) ≤ (1 + ((y i : ℝ) / r) ^ 2)⁻¹ := by
      rw [Real.exp_neg]
      refine inv_anti₀ (by positivity) ?_
      have h5 : |(y i : ℝ) / r| ≤ siteNorm y / r := by
        rw [abs_div, abs_of_pos hr0]
        exact div_le_div_of_nonneg_right (KernelBounds.abs_coord_le_siteNorm y i) hr0.le
      have h6 : (0 : ℝ) ≤ siteNorm y / r := (abs_nonneg _).trans h5
      calc 1 + ((y i : ℝ) / r) ^ 2 ≤ (siteNorm y / r + 1) ^ 2 := by
            rw [← sq_abs]
            nlinarith [abs_nonneg ((y i : ℝ) / r)]
        _ ≤ Real.exp (siteNorm y / r) ^ 2 := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) 2
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc Real.exp (-(6 * siteNorm y / r)) = ∏ _i : Fin 3, Real.exp (-(2 * siteNorm y / r)) := by
          rw [prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
      _ ≤ _ := prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => hk i
  calc ∑ x : TorusSite N, Real.exp (-(6 * torusNorm x / r)) ≤ ∑ x : TorusSite N, ∏ i, (1 + ((torusRep x i : ℝ) / r) ^ 2)⁻¹ := sum_le_sum fun x _ => hy (torusRep x)
    _ = ∑' x : TorusSite N, ∏ i, (1 + ((torusRep x i : ℝ) / r) ^ 2)⁻¹ := (tsum_fintype _).symm
    _ ≤ ∑' y : Site, ∏ i, (1 + ((y i : ℝ) / r) ^ 2)⁻¹ :=
        (h3.comp_injective FiniteSet.torusRep_injective).tsum_le_tsum_of_inj torusRep FiniteSet.torusRep_injective
          (fun y _ => prod_nonneg fun i _ => h0 (y i)) (fun x => le_rfl) h3
    _ ≤ (8 * r) ^ 3 := h4.trans (pow_le_pow_left₀ (tsum_nonneg h0) h2 3)
    _ = _ := by ring

/-- `∑_y e^{-c|x-y|/ρ} ≤ C ρ³` with `C = 512 (6/c)³`. -/
theorem sum_decayWeight_le {c ρ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hρ : 1 ≤ ρ) (x : TorusSite N) : ∑ y, decayWeight c ρ (x - y) ≤ 512 * (6 / c) ^ 3 * ρ ^ 3 := by
  have h1 : 1 ≤ 6 * ρ / c := (one_le_div hc).2 (by linarith)
  refine ((Equiv.subLeft x).sum_comp fun w => decayWeight c ρ w).trans_le ?_
  refine le_trans (le_of_eq (sum_congr rfl fun w _ => ?_)) ((sum_exp_le (N := N) h1).trans_eq (by ring))
  rw [decayWeight]
  congr 2
  field_simp

/-- `∑_z e^{-c|x-z|/ρ} (1 + |z-x|/ρ) ≤ C ρ³`. -/
theorem sum_decayWeight_mul_le {c ρ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hρ : 1 ≤ ρ) (x : TorusSite N) :
    ∑ z, decayWeight c ρ (x - z) * (1 + torusNorm (z - x) / ρ) ≤ (1 + 2 / c) * (512 * (6 / (c / 2)) ^ 3) * ρ ^ 3 := by
  have hρ0 : 0 < ρ := by linarith
  have h := sum_decayWeight_le (N := N) (half_pos hc) (by linarith) hρ x
  calc _ ≤ ∑ z, (1 + 2 / c) * decayWeight (c / 2) ρ (x - z) := sum_le_sum fun z _ => by
        rw [← ObsSize.torusNorm_neg (z - x), neg_sub]
        set u := torusNorm (x - z) / ρ with hu
        have hu0 : 0 ≤ u := div_nonneg (FiniteSet.torusNorm_nonneg _) hρ0.le
        have e1 : decayWeight c ρ (x - z) = decayWeight (c / 2) ρ (x - z) * Real.exp (-(c / 2 * u)) := by
          rw [decayWeight, decayWeight, ← Real.exp_add, hu]
          congr 1
          ring
        have h1 : 1 + u ≤ (1 + 2 / c) * Real.exp (c / 2 * u) := by
          have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c / 2 * u)) (by positivity : 0 ≤ 1 + 2 / c)
          have h3 : (1 + 2 / c) * (c / 2 * u + 1) = 1 + u + (2 / c + c / 2 * u) := by field_simp; ring
          have h4 : 0 ≤ 2 / c + c / 2 * u := by positivity
          linarith
        rw [e1, mul_assoc, mul_comm (1 + 2 / c)]
        refine mul_le_mul_of_nonneg_left ?_ (decayWeight_pos _ _ _).le
        rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_comm]
        exact h1
    _ ≤ _ := by
        rw [← mul_sum, mul_assoc]
        exact mul_le_mul_of_nonneg_left h (by positivity)

/-- **The geometric mean of the two bounds** (line 6693). -/
theorem geometric_mean {D q e T : ℝ} (hD : 0 ≤ D) (hq : 0 ≤ q) (he : 0 < e) (hT : 0 ≤ T) (h1 : D ≤ q * e) (h2 : D ≤ q * (e ^ (-(1 / 3) : ℝ) * T ^ (1 / 3 : ℝ))) :
    D * e ^ (-(1 / 4) : ℝ) ≤ q * T ^ (1 / 6 : ℝ) * e ^ (1 / 12 : ℝ) := by
  have h3 : D ≤ q * (e ^ (1 / 3 : ℝ) * T ^ (1 / 6 : ℝ)) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have e1 : (e ^ (1 / 3 : ℝ)) ^ 2 = e * e ^ (-(1 / 3) : ℝ) := by
      nth_rewrite 2 [← Real.rpow_one e]
      rw [← Real.rpow_natCast, ← Real.rpow_mul he.le, ← Real.rpow_add he]
      norm_num
    have e2 : (T ^ (1 / 6 : ℝ)) ^ 2 = T ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT]
      norm_num
    calc D ^ 2 = D * D := sq D
      _ ≤ (q * e) * (q * (e ^ (-(1 / 3) : ℝ) * T ^ (1 / 3 : ℝ))) := mul_le_mul h1 h2 hD (by positivity)
      _ = _ := by rw [mul_pow, mul_pow, e1, e2]; ring
  refine (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg he.le _)).trans_eq ?_
  have e3 : e ^ (1 / 12 : ℝ) = e ^ (1 / 3 : ℝ) * e ^ (-(1 / 4) : ℝ) := by
    rw [← Real.rpow_add he]
    norm_num
  rw [e3]
  ring

end Phi44Eps.Proofs.Dependence
