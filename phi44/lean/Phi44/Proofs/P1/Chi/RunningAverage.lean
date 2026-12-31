module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform convergence of the coupling slope at a stop

At line 3004, errors at either end of the range are averaged over the
levels of the flow. The resulting cutoff is uniform in all sequences
satisfying the same initial and one-step bounds.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

/-- Conversion from the quadratic recursion to the inverse coupling
increment, with a bound on the relative step size. -/
public theorem chi_inverse_step {x y β e A : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x / y ≤ A) (h : |y - (x - β * x ^ 2)| ≤ e * x ^ 2) :
    |y⁻¹ - x⁻¹ - β| ≤ A * (e + |β| * (|β| + e) * x) := by
  have heq : y⁻¹ - x⁻¹ - β =
      (x / y) * ((x - y) / x ^ 2 - β + β * ((x - y) / x)) := by
    field_simp [hx.ne', hy.ne']
    ring
  have hstep : |(x - y) / x ^ 2 - β| ≤ e := by
    have hh : (x - y) / x ^ 2 - β = -(y - (x - β * x ^ 2)) / x ^ 2 := by
      field_simp [hx.ne']
      ring
    rw [hh, abs_div, abs_neg, abs_of_nonneg (sq_nonneg x), div_le_iff₀ (sq_pos_of_pos hx)]
    exact h
  have hxy' : |(x - y) / x| ≤ (|β| + e) * x := by
    have hh : (x - y) / x = (β + ((x - y) / x ^ 2 - β)) * x := by
      field_simp [hx.ne']
      ring
    rw [hh, abs_mul, abs_of_pos hx]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add le_rfl hstep)) hx.le
  rw [heq, abs_mul, abs_of_pos (div_pos hx hy)]
  have hh : |(x - y) / x ^ 2 - β + β * ((x - y) / x)| ≤ e + |β| * (|β| + e) * x := by
    refine (abs_add_le _ _).trans (add_le_add hstep ?_)
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hxy' (abs_nonneg _)
  exact mul_le_mul hxy hh (abs_nonneg _) ((div_nonneg hx.le hy.le).trans hxy)

/-- Uniform Cesàro control of the inverse coupling at the stop. Errors may
decay with the level index or with the number of levels to the stop. -/
public theorem chi_inverse_running_average {a b : ℕ → ℝ} {β B : ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ u : ℕ → ℝ,
      |u 0| ≤ B → (∀ k < n, |u (k + 1) - u k - β| ≤ a k + b (n - 1 - k)) →
      |u n / n - β| < δ := by
  intro δ hδ
  let error (n : ℕ) := ((n : ℝ)⁻¹ * B) + ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, a k) +
    ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, b k)
  have he : Tendsto error atTop (𝓝 0) := by
    simpa only [zero_mul, zero_add] using
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const B).add ha.cesaro |>.add hb.cesaro
  filter_upwards [he.eventually_lt_const hδ, eventually_gt_atTop (0 : ℕ)] with n he hn u h0 hu
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have htel : u n - β * n = u 0 + ∑ k ∈ Finset.range n, (u (k + 1) - u k - β) := by
    simp only [Finset.sum_sub_distrib (f := fun k => u (k + 1) - u k),
      Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hsum : ∑ k ∈ Finset.range n, |u (k + 1) - u k - β| ≤
      (∑ k ∈ Finset.range n, a k) + ∑ k ∈ Finset.range n, b k := by
    rw [← Finset.sum_range_reflect b n, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k hk
    simpa only [Nat.sub_sub, Nat.add_comm] using hu k (Finset.mem_range.mp hk)
  have hnorm : |u n - β * n| ≤ B + ((∑ k ∈ Finset.range n, a k) + ∑ k ∈ Finset.range n, b k) := by
    rw [htel]
    exact (abs_add_le _ _).trans (add_le_add h0 ((Finset.abs_sum_le_sum_abs _ _).trans hsum))
  have heq : u n / n - β = (n : ℝ)⁻¹ * (u n - β * n) := by field_simp [hnr.ne']
  rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hnr)]
  apply lt_of_le_of_lt _ he
  dsimp only [error]
  rw [← mul_add, ← mul_add, add_assoc B]
  exact mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hnr.le)

/-- The inverse-coupling slope converges uniformly over all flows with the
two-sided coupling bounds and geometric cutoff errors. -/
public theorem chi_running_coupling_limit {g c C D β r : ℝ} (hg : 0 < g) (hc : 0 < c)
    (hC : 0 < C) (hD : 0 ≤ D) (hr : 0 ≤ r) (hr₁ : r < 1) :
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ x : ℕ → ℝ,
      (∀ k ≤ n, c / (g⁻¹ + k) ≤ x k ∧ x k ≤ C / (g⁻¹ + k)) →
      (∀ k < n,
        |x (k + 1) - (x k - β * x k ^ 2)| ≤ D * (x k + r ^ k + r ^ (n - k)) * x k ^ 2) →
      |(x n)⁻¹ / n - β| < δ := by
  let R := C / c * (1 + g)
  let K := R * (D + |β| * (|β| + D * (C * g + 2)))
  let a (k : ℕ) := K * (C / (g⁻¹ + k) + r ^ k)
  let b (k : ℕ) := K * r ^ (k + 1)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hlim : Tendsto (fun k : ℕ => g⁻¹ + (k : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hxlim : Tendsto (fun k : ℕ => C / (g⁻¹ + k)) atTop (𝓝 0) := by
    have h := hlim.inv_tendsto_atTop.const_mul C
    rw [mul_zero] at h
    exact h
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hr hr₁
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [zero_add, mul_zero] using (hxlim.add hpow).const_mul K
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa only [b, Function.comp_apply, mul_zero] using
      (hpow.comp (tendsto_add_atTop_nat 1)).const_mul K
  intro δ hδ
  filter_upwards [chi_inverse_running_average (B := g⁻¹ / c) (β := β) ha hb δ hδ]
    with n hn x hX hstep
  have hden (k : ℕ) : 0 < g⁻¹ + (k : ℝ) := by positivity
  have hxp (k : ℕ) (hk : k ≤ n) : 0 < x k := (div_pos hc (hden k)).trans_le (hX k hk).1
  apply hn (fun k => (x k)⁻¹)
  · rw [abs_of_pos (inv_pos.mpr (hxp 0 (Nat.zero_le _))), ← inv_div]
    exact inv_anti₀ (div_pos hc (hden 0)) (hX 0 (Nat.zero_le _)).1 |>.trans_eq (by rw [Nat.cast_zero, add_zero])
  · intro k hk
    have hxy : x k / x (k + 1) ≤ R := by
      calc
        _ ≤ (C / (g⁻¹ + k)) / (c / (g⁻¹ + (k + 1 : ℕ))) :=
          div_le_div_of_nonneg_right (hX k hk.le).2 (hxp _ hk).le |>.trans
            (div_le_div_of_nonneg_left (div_nonneg hC.le (hden k).le)
              (div_pos hc (hden _)) (hX _ hk).1)
        _ = C / c * (1 + (g⁻¹ + (k : ℝ))⁻¹) := by
          push_cast
          field_simp [hc.ne', (hden k).ne']
          ring
        _ ≤ R := mul_le_mul_of_nonneg_left
          (add_le_add le_rfl ((inv_anti₀ (inv_pos.mpr hg) (le_add_of_nonneg_right (Nat.cast_nonneg k))).trans_eq
            (inv_inv g))) (div_nonneg hC.le hc.le)
    let e := D * (x k + r ^ k + r ^ (n - k))
    have hstep' : |x (k + 1) - (x k - β * x k ^ 2)| ≤ e * x k ^ 2 := hstep k hk
    have hu := chi_inverse_step (hxp _ hk.le) (hxp _ hk) hxy hstep'
    have hxm : x k ≤ C * g := (hX k hk.le).2.trans (by
      rw [← div_inv_eq_mul]
      exact div_le_div_of_nonneg_left hC.le (inv_pos.mpr hg) (le_add_of_nonneg_right (Nat.cast_nonneg k)))
    have he : e ≤ D * (C * g + 2) := mul_le_mul_of_nonneg_left
      (by linarith only [hxm, pow_le_one₀ hr hr₁.le (n := k), pow_le_one₀ hr hr₁.le (n := n - k)]) hD
    have hk' : n - k = n - 1 - k + 1 := by omega
    refine hu.trans ?_
    have hbnd : R * (e + |β| * (|β| + e) * x k) ≤
        K * (x k + r ^ k + r ^ (n - k)) := by
      calc
        _ ≤ R * (e + |β| * (|β| + D * (C * g + 2)) * x k) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (abs_nonneg _))
              (hxp _ hk.le).le)) hR
        _ ≤ K * (x k + r ^ k + r ^ (n - k)) := by
          dsimp only [K, e]
          have hp : 0 ≤ r ^ k + r ^ (n - k) := by positivity
          have hA : 0 ≤ R * (|β| * (|β| + D * (C * g + 2))) := by positivity
          nlinarith only [mul_nonneg hA hp]
    refine hbnd.trans ?_
    dsimp only [a, b]
    rw [← mul_add, hk']
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hX _ hk.le).2 le_rfl) le_rfl) hK

end Phi44.Proofs
