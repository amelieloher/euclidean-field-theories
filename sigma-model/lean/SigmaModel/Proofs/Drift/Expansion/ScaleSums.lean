module

public import SigmaModel.Statements.Drift.Coefficients
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# DriftScaleSums, L2492–2497

The second coefficient absorbs the mixed error. Both recursions then telescope
along the same descending chain of periods.
The cancellation adapts an earlier survey.

-/

public section

open Real
open scoped BigOperators

namespace SigmaModel

private theorem second_coefficient_error {d a a' b b' α ζ : ℝ} (hd : d ≠ 0) :
    driftSecondCoefficient d a b - driftSecondCoefficient d a' b' - d * ζ =
      (b - b' + α * a' - d * (ζ - α ^ 2 / 2)) +
        (a - a' - d * α) * ((a + a' + d * α) / (2 * d)) := by
  unfold driftSecondCoefficient
  field_simp
  ring

private theorem scale_error_bound {d a a' b b' α ζ M R : ℝ}
    (hd : d ≠ 0) (hM : 0 ≤ M)
    (hmixed : |(a + a' + d * α) / (2 * d)| ≤ M)
    (herror : |a - a' - d * α| + |b - b' + α * a' - d * (ζ - α ^ 2 / 2)| ≤ R) :
    |a - a' - d * α| +
        |driftSecondCoefficient d a b - driftSecondCoefficient d a' b' - d * ζ| ≤
      (1 + M) * R := by
  rw [second_coefficient_error (α := α) hd]
  refine (add_le_add (le_refl _) (abs_add_le _ _)).trans ?_
  rw [abs_mul]
  have hmul := mul_le_mul_of_nonneg_left hmixed (abs_nonneg (a - a' - d * α))
  have hbudget := mul_le_mul_of_nonneg_left herror (show 0 ≤ 1 + M by positivity)
  have hextra := mul_nonneg hM (abs_nonneg (b - b' + α * a' - d * (ζ - α ^ 2 / 2)))
  linarith

private theorem polynomial_exp_le {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (p : ℕ) :
    s ^ p * exp (-r * s) ≤ (p.factorial : ℝ) / r ^ p := by
  have h := pow_div_factorial_le_exp (r * s) (mul_nonneg hr.le hs) p
  have hfac : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  have hpow := (div_le_iff₀ hfac).mp h
  rw [mul_pow] at hpow
  apply (le_div_iff₀ (pow_pos hr _)).mpr
  calc
    s ^ p * exp (-r * s) * r ^ p = (r ^ p * s ^ p) * exp (-(r * s)) := by ring_nf
    _ ≤ (exp (r * s) * p.factorial) * exp (-(r * s)) :=
      mul_le_mul_of_nonneg_right hpow (exp_pos _).le
    _ = p.factorial := by rw [mul_right_comm, ← exp_add, add_neg_cancel, exp_zero, one_mul]

private theorem summand_error (S u x y : ℝ) :
    |S + u - x| ≤ |S - y| + |x - y - u| := by
  calc
    |S + u - x| = |(S - y) - (x - y - u)| := by
      congr 1
      ring
    _ ≤ _ := abs_sub _ _

private theorem telescope {m L : ℕ} {X Y : ℕ → ℕ → ℝ} {u v w : ℕ → ℝ} {B : ℝ}
    (hbase : ∀ i, |X i m| + |Y i m| ≤ B)
    (hstep : ∀ i j,
      |X i (m * L ^ (j + 1)) - X (i + 1) (m * L ^ j) - u i| +
        |Y i (m * L ^ (j + 1)) - Y (i + 1) (m * L ^ j) - v i| ≤ w j) :
    ∀ k i,
      |(∑ j ∈ Finset.range k, u (i + j)) - X i (m * L ^ k)| +
        |(∑ j ∈ Finset.range k, v (i + j)) - Y i (m * L ^ k)| ≤
      B + ∑ j ∈ Finset.range k, w j := by
  intro k
  induction k with
  | zero =>
    intro i
    simpa using hbase i
  | succ k ih =>
    intro i
    rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun j => v (i + j)),
      Finset.sum_range_succ]
    simp only [Nat.add_zero]
    have hX := summand_error (∑ j ∈ Finset.range k, u (i + 1 + j))
      (u i) (X i (m * L ^ (k + 1))) (X (i + 1) (m * L ^ k))
    have hY := summand_error (∑ j ∈ Finset.range k, v (i + 1 + j))
      (v i) (Y i (m * L ^ (k + 1))) (Y (i + 1) (m * L ^ k))
    have hTail := ih (i + 1)
    simp only [Nat.add_assoc, Nat.add_comm 1] at hX hY hTail
    linarith only [hX, hY, hTail, hstep i k]

private theorem mixed_coefficient_bound {d a a' α U U' D : ℝ} (hd : 0 < d)
    (ha : |a| ≤ U) (ha' : |a'| ≤ U') (hα : |α| ≤ D) :
    |(a + a' + d * α) / (2 * d)| ≤ (U + U' + d * D) / (2 * d) := by
  rw [abs_div, abs_of_pos (show 0 < 2 * d by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos hd]
  exact add_le_add ((abs_add_le _ _).trans (add_le_add ha ha'))
    (mul_le_mul_of_nonneg_left hα hd.le)

private theorem decay_at_scale {r : ℝ} (hr : 0 < r) {s j : ℕ} (hs : j ≤ s) (p : ℕ) :
    (s : ℝ) ^ p * exp (-(2 * r) * s) ≤ (p.factorial : ℝ) / r ^ p * exp (-r) ^ j := by
  have hsj : (j : ℝ) ≤ s := by exact_mod_cast hs
  have hdecay : exp (-r * s) ≤ exp (-r) ^ j := by
    rw [← exp_nat_mul]
    exact exp_le_exp.mpr (by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hsj)])
  calc
    (s : ℝ) ^ p * exp (-(2 * r) * s) =
        ((s : ℝ) ^ p * exp (-r * s)) * exp (-r * s) := by
      rw [mul_assoc, ← exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul (polynomial_exp_le hr (Nat.cast_nonneg s) p) hdecay
      (exp_pos _).le (by positivity)

private theorem terminal_bound {d a b K x : ℝ} (hd : 0 < d) (hK : 0 ≤ K)
    (hx : 1 ≤ x) (hab : |a| + |b| ≤ K * x) :
    |a| + |driftSecondCoefficient d a b| ≤ (K + K ^ 2 / (2 * d)) * x ^ 2 := by
  have ha : |a| ≤ K * x := le_trans (le_add_of_nonneg_right (abs_nonneg b)) hab
  have ha₂ : a ^ 2 ≤ (K * x) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) ha 2
  have hx₂ : x ≤ x ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ x by linarith) (sub_nonneg.mpr hx)]
  unfold driftSecondCoefficient
  refine (add_le_add (le_refl _) (abs_add_le _ _)).trans ?_
  rw [abs_of_nonneg (show 0 ≤ a ^ 2 / (2 * d) by positivity), ← add_assoc]
  calc
    |a| + |b| + a ^ 2 / (2 * d) ≤ K * x ^ 2 + (K * x) ^ 2 / (2 * d) :=
      add_le_add (hab.trans (mul_le_mul_of_nonneg_left hx₂ hK))
        (div_le_div_of_nonneg_right ha₂ (by positivity))
    _ = _ := by ring

theorem DriftScaleSums.proof : DriftScaleSums.Stmt := by
  intro d L D E c K p hd hL hD hE hc hK
  let d₀ : ℝ := 3 * d / 2
  have hd₀ : 0 < d₀ := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    dsimp [d₀]
    positivity
  let r := c / 2
  let q := exp (-r)
  let M := (K * (L : ℝ) ^ p + K + d₀ * D) / (2 * d₀)
  let W := (1 + M) * E * ((p.factorial : ℝ) / r ^ p)
  let T := K + K ^ 2 / (2 * d₀)
  have hr : 0 < r := half_pos hc
  have hq₀ : 0 ≤ q := (exp_pos _).le
  have hq₁ : q < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hr)
  have hqden : 0 < 1 - q := sub_pos.mpr hq₁
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨1 + T + W * (1 - q)⁻¹, by positivity, ?_⟩
  intro α ζ A B hα hgrowth hrec m hm k
  change |d₀ * (∑ i ∈ Finset.range k, α i) - A 0 (m * L ^ k)| +
      |d₀ * (∑ i ∈ Finset.range k, ζ i) -
        driftSecondCoefficient d₀ (A 0 (m * L ^ k)) (B 0 (m * L ^ k))| ≤ _
  let V := fun i s => driftSecondCoefficient d₀ (A i s) (B i s)
  have hlocal : ∀ i s, 3 ≤ s →
      |A i (L * s) - A (i + 1) s - d₀ * α i| +
        |V i (L * s) - V (i + 1) s - d₀ * ζ i| ≤ (1 + M) * E * ((s : ℝ) ^ p * exp (-c * s)) := by
    intro i s hs
    have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    have hsPow : 1 ≤ (s : ℝ) ^ p := one_le_pow₀ hs₁
    have hLs : 3 ≤ L * s := hs.trans (Nat.le_mul_of_pos_left _ (by omega))
    have ha := (le_add_of_nonneg_right (abs_nonneg (B i (L * s)))).trans (hgrowth i _ hLs)
    have ha' := (le_add_of_nonneg_right (abs_nonneg (B (i + 1) s))).trans
      (hgrowth (i + 1) s hs)
    have hmixed : |(A i (L * s) + A (i + 1) s + d₀ * α i) / (2 * d₀)| ≤ M * (s : ℝ) ^ p := by
      refine (mixed_coefficient_bound hd₀ ha ha' (hα i)).trans ?_
      push_cast
      rw [mul_pow]
      change _ ≤ ((K * (L : ℝ) ^ p + K + d₀ * D) / (2 * d₀)) * (s : ℝ) ^ p
      calc
        _ ≤ ((K * (L : ℝ) ^ p + K + d₀ * D) * (s : ℝ) ^ p) / (2 * d₀) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have hterm := mul_le_mul_of_nonneg_left hsPow (show 0 ≤ d₀ * D by positivity)
          change K * ((L : ℝ) ^ p * (s : ℝ) ^ p) + K * (s : ℝ) ^ p + d₀ * D ≤ _
          linarith only [hterm]
        _ = _ := by ring
    refine (scale_error_bound hd₀.ne' (by positivity) hmixed (hrec i s hs)).trans ?_
    calc
      (1 + M * (s : ℝ) ^ p) * (E * exp (-c * s)) ≤
          ((s : ℝ) ^ p + M * (s : ℝ) ^ p) * (E * exp (-c * s)) :=
        mul_le_mul_of_nonneg_right (add_le_add hsPow (le_refl _)) (by positivity)
      _ = _ := by ring
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hmPow : 1 ≤ (m : ℝ) ^ (2 * p) := one_le_pow₀ hm₁
  have hbase (i : ℕ) : |A i m| + |V i m| ≤ T * (m : ℝ) ^ (2 * p) := by
    rw [Nat.mul_comm 2 p, pow_mul]
    exact terminal_bound hd₀ hK (one_le_pow₀ hm₁ : 1 ≤ (m : ℝ) ^ p) (hgrowth i m hm)
  have hstep (i j : ℕ) :
      |A i (m * L ^ (j + 1)) - A (i + 1) (m * L ^ j) - d₀ * α i| +
        |V i (m * L ^ (j + 1)) - V (i + 1) (m * L ^ j) - d₀ * ζ i| ≤ W * q ^ j := by
    have hLj : 1 ≤ L ^ j := Nat.one_le_pow _ _ (by omega)
    have hside : 3 ≤ m * L ^ j := hm.trans (Nat.le_mul_of_pos_right _ (by omega))
    have hj : j ≤ m * L ^ j :=
      (Nat.lt_pow_self (n := j) (show 1 < L by omega)).le.trans
        (Nat.le_mul_of_pos_left _ (by omega))
    rw [show m * L ^ (j + 1) = L * (m * L ^ j) by rw [pow_succ]; ac_rfl]
    refine (hlocal i _ hside).trans ?_
    have hdecay := decay_at_scale hr hj p
    rw [show 2 * r = c by dsimp [r]; ring] at hdecay
    exact (mul_le_mul_of_nonneg_left hdecay (by positivity : 0 ≤ (1 + M) * E)).trans_eq
      (by dsimp [W, q]; ring)
  have htel := telescope hbase hstep k 0
  simp only [zero_add, ← Finset.mul_sum] at htel
  refine htel.trans ?_
  have hgeom : (∑ j ∈ Finset.range k, q ^ j) ≤ (1 - q)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hq₀ hq₁]
    exact (summable_geometric_of_lt_one hq₀ hq₁).sum_le_tsum _
      (fun j _ => pow_nonneg hq₀ j)
  calc
    T * (m : ℝ) ^ (2 * p) + W * ∑ j ∈ Finset.range k, q ^ j ≤
        T * (m : ℝ) ^ (2 * p) + W * (1 - q)⁻¹ :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hgeom hW)
    _ ≤ (1 + T + W * (1 - q)⁻¹) * (m : ℝ) ^ (2 * p) := by
      nlinarith [mul_nonneg (show 0 ≤ 1 + W * (1 - q)⁻¹ by positivity) (sub_nonneg.mpr hmPow)]

end SigmaModel
