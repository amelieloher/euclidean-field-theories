module

public import SigmaModel.Statements.Gap.Summation
import SigmaModel.Proofs.Stiff.ClockExit.Logarithm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# `GapScaleSums`: stiff increments, exponential sum and inverse-stiffness sum

Target `GapScaleSums.Stmt` (`Statements/Gap/Summation.lean`), P2:L6246–6254 and L6260.

The log-length drift of `GapScaleControl` gives `|Φ(b (i+1)) - Φ(b i)| ≤ 2B + log L`, and
the slope of `Φ` on `[1, ∞)` turns this into a bound for the increments of `b`. The same slope
gives `b i ≥ H + c (J - i) - A` with `c > 0`, so the exponential sum is geometric. The gradient
comparison with `l = 0` gives `G i / b i ≤ B L^(2 i) / β`, again geometric.
-/

public section

open Real Finset

namespace SigmaModel.GapScaleSums

/-- Two strengths whose log lengths differ by at most `M` differ by at most `(n - 2) M`. -/
private theorem abs_sub_le {n : ℕ} (hn : 3 ≤ n) {x y M : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : |logLength n y - logLength n x| ≤ M) : |y - x| ≤ ((n : ℝ) - 2) * M := by
  have hn' : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have key : ∀ u v : ℝ, 1 ≤ u → u ≤ v → logLength n v - logLength n u ≤ M →
      v - u ≤ ((n : ℝ) - 2) * M := by
    intro u v hu huv hM
    have h1 := (CompactClockExit.logLength_slopes hn'.ne' hu huv).1
    have h2 : v - u ≤ (2 * π - 1) * (v - u) :=
      le_mul_of_one_le_left (sub_nonneg.mpr huv) (by linarith [pi_gt_three])
    exact h2.trans (h1.trans (mul_le_mul_of_nonneg_left hM hn'.le))
  rw [abs_le] at h
  rcases le_total x y with hxy | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact key x y hx hxy h.2
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact key y x hy hxy (by linarith [h.1])

/-- A lower bound `d - E` for the difference of log lengths gives a linear lower bound for the
difference of the strengths. -/
private theorem le_sub_of_le {n : ℕ} (hn : 3 ≤ n) {x y d E : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hd : 0 ≤ d) (hE : 0 ≤ E) (h : d - E ≤ logLength n y - logLength n x) :
    ((n : ℝ) - 2) * d / (2 * π) - ((n : ℝ) - 2) * E ≤ y - x := by
  have hn' : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hπ := pi_gt_three
  have hm := mul_le_mul_of_nonneg_left h hn'.le
  have hnd : 0 ≤ ((n : ℝ) - 2) * d := mul_nonneg hn'.le hd
  have hnE : 0 ≤ ((n : ℝ) - 2) * E := mul_nonneg hn'.le hE
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  rcases le_total x y with hxy | hxy
  · have h1 := (CompactClockExit.logLength_slopes hn'.ne' hx hxy).2
    have h2 : ((n : ℝ) - 2) * E ≤ ((n : ℝ) - 2) * E * (2 * π) :=
      le_mul_of_one_le_right hnE (by linarith)
    linarith
  · have h1 := (CompactClockExit.logLength_slopes hn'.ne' hy hxy).1
    have h2 : (y - x + ((n : ℝ) - 2) * E) * (2 * π - 1) ≤
        (y - x + ((n : ℝ) - 2) * E) * (2 * π) := by
      refine mul_le_mul_of_nonneg_left (by linarith) ?_
      have h3 : ((n : ℝ) - 2) * E ≤ ((n : ℝ) - 2) * E * (2 * π - 1) :=
        le_mul_of_one_le_right hnE (by linarith)
      nlinarith
    nlinarith

/-- A finite geometric sum in the distance to the last index. -/
private theorem sum_pow_sub_le {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (J : ℕ) :
    ∑ i ∈ range (J + 1), q ^ (J - i) ≤ (1 - q)⁻¹ := by
  have h := sum_range_reflect (fun k => q ^ k) (J + 1)
  simp only [add_tsub_cancel_right] at h
  rw [h, ← tsum_geometric_of_lt_one hq hq1]
  exact (summable_geometric_of_lt_one hq hq1).sum_le_tsum _ fun k _ => pow_nonneg hq k

/-- A finite geometric sum of ratio at least two is at most the next power. -/
private theorem sum_pow_le {r : ℝ} (hr : 2 ≤ r) (J : ℕ) : ∑ i ∈ range J, r ^ i ≤ r ^ J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, pow_succ]
    have h1 : 0 ≤ r ^ J := pow_nonneg (by linarith) J
    have h2 := mul_le_mul_of_nonneg_left hr h1
    linarith

/-- `GapScaleSums`, P2:L6246–6254 and L6260. -/
theorem proof : GapScaleSums.Stmt := by
  intro n L hn hL B s hB hs
  have hn' : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog : 0 < log (L : ℝ) := log_pos (by linarith)
  set D : ℝ := ((n : ℝ) - 2) * (2 * B + log L) with hD
  set c : ℝ := ((n : ℝ) - 2) * log L / (2 * π) with hc
  set A : ℝ := ((n : ℝ) - 2) * (2 * B) with hA
  set q : ℝ := exp (-s * c) with hq
  have hc0 : 0 < c := div_pos (mul_pos hn' hlog) (by positivity)
  have hq0 : 0 ≤ q := (exp_pos _).le
  have hq1 : q < 1 := by
    rw [hq, exp_lt_one_iff, neg_mul, neg_lt_zero]
    exact mul_pos hs hc0
  have hD0 : 0 < D := mul_pos hn' (by linarith)
  have hK : 0 < exp (s * A) * (1 - q)⁻¹ := mul_pos (exp_pos _) (inv_pos.mpr (by linarith))
  refine ⟨D + exp (s * A) * (1 - q)⁻¹ + B, 1, by linarith, le_rfl, ?_⟩
  rintro H hH β hβ J b G ⟨-, hb0, hG0, -, hlev, hcomp⟩
  have hb1 : ∀ i ≤ J, 1 ≤ b i := fun i hi => (hH.trans (hlev i hi).1)
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have h1 := abs_le.mp (hlev i hi.le).2.2
    have h2 := abs_le.mp (hlev (i + 1) hi).2.2
    push_cast at h2
    have h3 : |logLength n (b (i + 1)) - logLength n (b i)| ≤ 2 * B + log L := by
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h4 := abs_sub_le hn (hb1 i hi.le) (hb1 (i + 1) hi) h3
    linarith
  · have hterm : ∀ i ∈ range (J + 1),
        exp (-s * b i) ≤ exp (-s * H) * exp (s * A) * q ^ (J - i) := by
      intro i hi
      have hiJ : i ≤ J := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have h1 := abs_le.mp (hlev i hiJ).2.2
      have h2 := abs_le.mp (hlev J le_rfl).2.2
      have h3 : ((J - i : ℕ) : ℝ) * log L - 2 * B ≤
          logLength n (b i) - logLength n (b J) := by
        rw [Nat.cast_sub hiJ]
        linarith [h1.1, h2.2]
      have h4 := le_sub_of_le hn (hb1 J le_rfl) (hb1 i hiJ)
        (mul_nonneg (Nat.cast_nonneg _) hlog.le) (by linarith) h3
      have h5 : ((n : ℝ) - 2) * (((J - i : ℕ) : ℝ) * log L) / (2 * π) =
          ((J - i : ℕ) : ℝ) * c := by
        rw [hc]; ring
      rw [h5, ← hA] at h4
      have h6 : H + ((J - i : ℕ) : ℝ) * c - A ≤ b i := by
        linarith [(hlev J le_rfl).1]
      rw [hq, ← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left h6 hs.le]
    calc ∑ i ∈ range (J + 1), exp (-s * b i)
        ≤ ∑ i ∈ range (J + 1), exp (-s * H) * exp (s * A) * q ^ (J - i) :=
          sum_le_sum hterm
      _ = exp (-s * H) * exp (s * A) * ∑ i ∈ range (J + 1), q ^ (J - i) := by
          rw [mul_sum]
      _ ≤ exp (-s * H) * exp (s * A) * (1 - q)⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_pow_sub_le hq0 hq1 J) (by positivity)
      _ = (exp (s * A) * (1 - q)⁻¹) * exp (-s * H) := by ring
      _ ≤ (D + exp (s * A) * (1 - q)⁻¹ + B) * exp (-s * H) :=
          mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
  · have hβ0 : 0 < β := by linarith
    have hterm : ∀ i ∈ range J, G i / b i ≤ B / β * ((L : ℝ) ^ 2) ^ i := by
      intro i hi
      have hiJ : i ≤ J := (mem_range.mp hi).le
      have hbi : 0 < b i := by linarith [hb1 i hiJ]
      have h := (hcomp 0 i (Nat.zero_le _) hiJ).2
      rw [hG0, div_one, hb0, Nat.sub_zero, pow_mul] at h
      rw [div_le_iff₀ hbi]
      exact h.trans_eq (by ring)
    have hr : (2 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
    calc ∑ i ∈ range J, G i / b i
        ≤ ∑ i ∈ range J, B / β * ((L : ℝ) ^ 2) ^ i := sum_le_sum hterm
      _ = B / β * ∑ i ∈ range J, ((L : ℝ) ^ 2) ^ i := by rw [mul_sum]
      _ ≤ B / β * ((L : ℝ) ^ 2) ^ J :=
          mul_le_mul_of_nonneg_left (sum_pow_le hr J) (div_nonneg (by linarith) hβ0.le)
      _ = B * (L : ℝ) ^ (2 * J) / β := by rw [pow_mul]; ring
      _ ≤ (D + exp (s * A) * (1 - q)⁻¹ + B) * (L : ℝ) ^ (2 * J) / β := by
          gcongr
          linarith

end SigmaModel.GapScaleSums
