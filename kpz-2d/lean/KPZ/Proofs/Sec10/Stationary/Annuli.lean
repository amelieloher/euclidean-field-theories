module

public import KPZ.Proofs.Sec10.Stationary.Profiles
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The sum over annuli and the last admissible scale in
Step 1 of the proof of Proposition 10.4. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.StationaryProof

public theorem dyadic_radius_lower {r : ℕ → ℝ} (hstep : ∀ j, 2 * r j ≤ r (j + 1)) :
    ∀ j, (2 : ℝ) ^ j * r 0 ≤ r j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_right_comm, mul_comm ((2 : ℝ) ^ j * r 0)]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 2)).trans (hstep j)

public theorem last_admissible_radius {r : ℕ → ℝ} {K l Q : ℝ}
    (hK : 0 < K) (hr : 0 < r 0) (hstart : K * r 0 ≤ l)
    (hstep : ∀ j, 2 * r j ≤ r (j + 1)) (hupper : ∀ j, r (j + 1) ≤ Q * r j) :
    ∃ m : ℕ, (∀ j ≤ m, K * r j ≤ l) ∧ l < K * Q * r m := by
  classical
  have hex : ∃ j, l < K * r j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (l / (K * r 0)) (show (1 : ℝ) < 2 by norm_num)
    have hj' := (div_lt_iff₀ (mul_pos hK hr)).1 hj
    refine ⟨j, hj'.trans_le ?_⟩
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (dyadic_radius_lower hstep j) hK.le
  let j := Nat.find hex
  have hj : l < K * r j := Nat.find_spec hex
  have hj0 : j ≠ 0 := fun h => (not_lt_of_ge hstart) (h ▸ hj)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  refine ⟨m, fun k hk => le_of_not_gt (Nat.find_min hex (show k < j by omega)), ?_⟩
  rw [hm] at hj
  exact hj.trans_le (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hupper m) hK.le)

/-- Geometric annulus weights remain summable because the growth exponent
(2/3) is strictly below the height weight exponent (9/10). -/
public theorem weighted_annuli_pointwise {r A : ℕ → ℝ} {G Q : ℝ} (m : ℕ)
    (hr : 0 < r 0) (hA : ∀ j, 0 < A j) (hG : 1 ≤ G) (hQ : 1 ≤ Q)
    (hstep : ∀ j, 2 * r j ≤ r (j + 1)) (hupper : ∀ j, r (j + 1) ≤ Q * r j)
    (hsize : ∀ j, A j ≤ G * (r j / r 0) ^ (2 / 3 : ℝ) * A 0)
    (g : Plane → ℝ) (y : Plane) (E : ℕ → ℝ) (U : ℝ) (hE : ∀ j, 0 ≤ E j) (hU : 0 ≤ U)
    (hlocal : ∀ j ≤ m, ∀ x : Plane, ‖x - y‖ ≤ r j → |g x - g y| ≤ A j * E j)
    (hglobal : ∀ x : Plane, |g x - g y| ≤ A m * U) :
    ∀ x : Plane, |g x - g y| / heightWeight (r 0) y x ≤
      A 0 * (G * Q ^ (9 / 10 : ℝ)) *
        ((∑ j ∈ Finset.range (m + 1), ((2 : ℝ) ^ (-7 / 30 : ℝ)) ^ j * E j) +
          ((2 : ℝ) ^ (-7 / 30 : ℝ)) ^ m * U) := by
  classical
  let q := (2 : ℝ) ^ (-7 / 30 : ℝ)
  let C := G * Q ^ (9 / 10 : ℝ)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le hG (Real.one_le_rpow hQ (by norm_num))
  have hrj j : 0 < r j := (mul_pos (by positivity) hr).trans_le (dyadic_radius_lower hstep j)
  have hbase j : (2 : ℝ) ^ j ≤ r j / r 0 := (le_div_iff₀ hr).2 (dyadic_radius_lower hstep j)
  have hweight (j : ℕ) {w : ℝ} (hw : r j ≤ Q * w) :
      A j / (1 + w / r 0) ^ (9 / 10 : ℝ) ≤ A 0 * C * q ^ j := by
    have hw₀ : 0 ≤ w := nonneg_of_mul_nonneg_right ((hrj j).le.trans hw) (by linarith)
    have h₀ : 0 < r j / r 0 := div_pos (hrj j) hr
    have h₁ : 0 < Q := by linarith
    have hdiv : r j / r 0 ≤ Q * (1 + w / r 0) := by
      have hh := (div_le_div_iff_of_pos_right hr).2 hw
      rw [mul_div_assoc] at hh
      linarith only [hh, mul_add Q 1 (w / r 0), hQ]
    have hp := Real.rpow_le_rpow h₀.le hdiv (by norm_num : (0 : ℝ) ≤ 9 / 10)
    rw [Real.mul_rpow h₁.le (by positivity)] at hp
    have hpow : (r j / r 0) ^ (-7 / 30 : ℝ) ≤ q ^ j := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (2 : ℝ) ^ j)
        (hbase j) (by norm_num : (-7 / 30 : ℝ) ≤ 0)
      have he : ((2 : ℝ) ^ j) ^ (-7 / 30 : ℝ) = q ^ j := by
        dsimp only [q]
        rw [← Real.rpow_natCast 2 j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (j : ℝ)]
      exact h.trans_eq he
    have hiden : (r j / r 0) ^ (-7 / 30 : ℝ) * (r j / r 0) ^ (9 / 10 : ℝ) =
        (r j / r 0) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add h₀, show (-7 / 30 : ℝ) + 9 / 10 = 2 / 3 by norm_num]
    apply (div_le_iff₀ (by positivity)).2
    calc
      _ ≤ G * (r j / r 0) ^ (2 / 3 : ℝ) * A 0 := hsize j
      _ = (A 0 * G) * ((r j / r 0) ^ (-7 / 30 : ℝ) * (r j / r 0) ^ (9 / 10 : ℝ)) := by
        rw [hiden]
        ring
      _ ≤ (A 0 * G) * (q ^ j * (Q ^ (9 / 10 : ℝ) * (1 + w / r 0) ^ (9 / 10 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hpow hp (by positivity) (by positivity))
          (mul_nonneg (hA 0).le (by linarith))
      _ = _ := by dsimp only [C]; ring
  intro x
  let w := ‖x - y‖
  have hw : 0 ≤ w := norm_nonneg _
  have hwpos : 0 < (1 + w / r 0) ^ (9 / 10 : ℝ) := by positivity
  have hsum₀ : 0 ≤ ∑ j ∈ Finset.range (m + 1), q ^ j * E j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hq _) (hE j)
  have htail₀ : 0 ≤ q ^ m * U := mul_nonneg (pow_nonneg hq _) hU
  change |g x - g y| / (1 + w / r 0) ^ (9 / 10 : ℝ) ≤ A 0 * C * _
  have hAC := mul_nonneg (hA 0).le (zero_le_one.trans hC)
  by_cases hm : w ≤ r m
  · have hs : ∃ j, w ≤ r j := ⟨m, hm⟩
    let j := Nat.find hs
    have hjm : j ≤ m := Nat.find_min' hs hm
    have hj : w ≤ r j := Nat.find_spec hs
    have hterm : A j / (1 + w / r 0) ^ (9 / 10 : ℝ) ≤ A 0 * C * q ^ j := by
      cases hjz : j with
      | zero =>
        rw [pow_zero, mul_one]
        exact (div_le_self (hA 0).le (Real.one_le_rpow (by linarith only [div_nonneg hw hr.le])
          (by norm_num))).trans (le_mul_of_one_le_right (hA 0).le hC)
      | succ k =>
        have hk : r k < w := lt_of_not_ge (Nat.find_min hs (show k < j by omega))
        exact hweight (k + 1) ((hupper k).trans (mul_le_mul_of_nonneg_left hk.le (by linarith)))
    calc
      _ ≤ (A j * E j) / (1 + w / r 0) ^ (9 / 10 : ℝ) :=
        div_le_div_of_nonneg_right (hlocal j hjm x hj) hwpos.le
      _ = (A j / (1 + w / r 0) ^ (9 / 10 : ℝ)) * E j := by ring
      _ ≤ (A 0 * C * q ^ j) * E j := mul_le_mul_of_nonneg_right hterm (hE j)
      _ = A 0 * C * (q ^ j * E j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((Finset.single_le_sum (f := fun i => q ^ i * E i)
        (fun i _ => mul_nonneg (pow_nonneg hq _) (hE i)) (Finset.mem_range.mpr (by omega))).trans
        (le_add_of_nonneg_right htail₀)) hAC
  · have hh : r m ≤ Q * w := (le_of_not_ge hm).trans (le_mul_of_one_le_left hw hQ)
    calc
      _ ≤ (A m * U) / (1 + w / r 0) ^ (9 / 10 : ℝ) :=
        div_le_div_of_nonneg_right (hglobal x) hwpos.le
      _ = (A m / (1 + w / r 0) ^ (9 / 10 : ℝ)) * U := by ring
      _ ≤ (A 0 * C * q ^ m) * U := mul_le_mul_of_nonneg_right (hweight m hh) hU
      _ = A 0 * C * (q ^ m * U) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hsum₀) hAC

end KPZ.StationaryProof
