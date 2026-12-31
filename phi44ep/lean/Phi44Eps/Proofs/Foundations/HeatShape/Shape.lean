module

public import Phi44Eps.Statements.Foundations.FndA.HeatKernel
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The heat kernel of `ℤ` is log-concave

The target is `lineHeatKernelShape` (for the reflections of `paper/phi44eps.tex`, lines 1523–1529).

* `walkCount j n = (2π)⁻¹ ∫ (2 cos θ)^j cos(nθ) dθ` is the number of walks of `j` steps `±1` from `0` to `n`. It satisfies
  `walkCount (j+1) n = walkCount j (n+1) + walkCount j (n-1)`, so it is nonnegative and does not increase in `|n|` on numbers of one parity.
* `hasSum_walkCount`: `p_t(n) = e^{-2t} ∑_j t^j/j! · walkCount j n`.
* `sum_choose_walkCount`: a step of the walk on `ℤ²` changes `m+n` and `m-n` independently by `±1`. So the number of its walks of `N` steps to `(m,n)` is
  `walkCount N (m+n) · walkCount N (m-n)`.
-/

public section

open MeasureTheory Finset

namespace Phi44Eps.Proofs

namespace HeatShape

/-- The number of walks of `j` steps `±1` from `0` to `n`, as a Fourier coefficient. -/
private noncomputable def walkCount (j : ℕ) (n : ℤ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, (2 * Real.cos θ) ^ j * Real.cos (n * θ)

private theorem walkCount_zero (n : ℤ) : walkCount 0 n = if n = 0 then 1 else 0 := by
  have hpi := Real.pi_ne_zero
  unfold walkCount
  split_ifs with h
  · subst h; simp; field_simp; ring
  · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h
    simp only [pow_zero, one_mul]
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hn, integral_cos]
    simp [Real.sin_int_mul_pi]

private theorem walkCount_succ (j : ℕ) (n : ℤ) : walkCount (j + 1) n = walkCount j (n + 1) + walkCount j (n - 1) := by
  unfold walkCount
  rw [← mul_add, ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  congr 2; funext θ
  have h1 : Real.cos (((n + 1 : ℤ) : ℝ) * θ) = Real.cos (n * θ) * Real.cos θ - Real.sin (n * θ) * Real.sin θ := by
    rw [← Real.cos_add]; congr 1; push_cast; ring
  have h2 : Real.cos (((n - 1 : ℤ) : ℝ) * θ) = Real.cos (n * θ) * Real.cos θ + Real.sin (n * θ) * Real.sin θ := by
    rw [← Real.cos_sub]; congr 1; push_cast; ring
  rw [h1, h2]; ring

private theorem walkCount_neg (j : ℕ) (n : ℤ) : walkCount j (-n) = walkCount j n := by
  unfold walkCount; simp

private theorem walkCount_nonneg (j : ℕ) : ∀ n, 0 ≤ walkCount j n := by
  induction j with
  | zero => intro n; rw [walkCount_zero]; split_ifs <;> norm_num
  | succ j ih => intro n; rw [walkCount_succ]; exact add_nonneg (ih _) (ih _)

private theorem walkCount_add_two_le (j : ℕ) : ∀ n : ℤ, -1 ≤ n → walkCount j (n + 2) ≤ walkCount j n := by
  induction j with
  | zero =>
    intro n hn
    rw [walkCount_zero (n + 2)]
    split_ifs with h
    · omega
    · exact walkCount_nonneg 0 n
  | succ j ih =>
    intro n hn
    rw [walkCount_succ, walkCount_succ, show n + 2 - 1 = n + 1 by ring, add_comm]
    refine add_le_add_right ?_ _
    rcases eq_or_lt_of_le hn with h | h
    · subst h; rw [← walkCount_neg]; exact le_of_eq (by norm_num)
    · have h1 := ih (n + 1) (by omega)
      have h2 := ih (n - 1) (by omega)
      rw [show n - 1 + 2 = n + 1 by ring] at h2
      rw [show n + 2 + 1 = n + 1 + 2 by ring]
      exact h1.trans h2

private theorem walkCount_abs (j : ℕ) (n : ℤ) : walkCount j |n| = walkCount j n := by
  rcases abs_choice n with h | h <;> rw [h]
  exact walkCount_neg j n

private theorem walkCount_le (j : ℕ) {v v' : ℤ} (h : |v| ≤ |v'|) (hp : (2 : ℤ) ∣ v' - v) : walkCount j v' ≤ walkCount j v := by
  have key (k : ℕ) (n : ℤ) (hn : 0 ≤ n) : walkCount j (n + 2 * k) ≤ walkCount j n := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine le_trans ?_ ih
      have := walkCount_add_two_le j (n + 2 * k) (by omega)
      rwa [show n + 2 * ((k + 1 : ℕ) : ℤ) = n + 2 * k + 2 by push_cast; ring]
  rw [← walkCount_abs j v, ← walkCount_abs j v']
  have h1 := key ((|v'| - |v|) / 2).toNat |v| (abs_nonneg v)
  have h2 : |v| + 2 * (((|v'| - |v|) / 2).toNat : ℤ) = |v'| := by
    rcases abs_cases v with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rcases abs_cases v' with ⟨h4, _⟩ | ⟨h4, _⟩ <;> omega
  rwa [h2] at h1

private theorem sum_choose_walkCount (N : ℕ) : ∀ m n : ℤ,
    ∑ p ∈ antidiagonal N, (N.choose p.1 : ℝ) * (walkCount p.1 m * walkCount p.2 n) = walkCount N (m + n) * walkCount N (m - n) := by
  induction N with
  | zero =>
    intro m n
    rw [show antidiagonal 0 = {((0 : ℕ), (0 : ℕ))} from rfl, sum_singleton]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, walkCount_zero]
    split_ifs <;> first | omega | norm_num
  | succ N ih =>
    intro m n
    rw [Finset.sum_antidiagonal_choose_succ_mul (fun i j => walkCount i m * walkCount j n)]
    have h2 : ∑ p ∈ antidiagonal N, (N.choose p.2 : ℝ) * (walkCount (p.1 + 1) m * walkCount p.2 n) =
        ∑ p ∈ antidiagonal N, (N.choose p.1 : ℝ) * (walkCount (p.1 + 1) m * walkCount p.2 n) :=
      sum_congr rfl fun p hp => by rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.mp hp).symm]
    rw [h2]
    simp only [walkCount_succ, mul_add, add_mul, sum_add_distrib, ih]
    rw [show m + (n + 1) = m + n + 1 by ring, show m - (n + 1) = m - n - 1 by ring, show m + (n - 1) = m + n - 1 by ring,
      show m - (n - 1) = m - n + 1 by ring, show m + 1 + n = m + n + 1 by ring, show m + 1 - n = m - n + 1 by ring,
      show m - 1 + n = m + n - 1 by ring, show m - 1 - n = m - n - 1 by ring]
    ring

private noncomputable def walkTerm (t : ℝ) (n : ℤ) (j : ℕ) : ℝ := t ^ j / j.factorial * walkCount j n

/-- `p_t(n) = e^{-2t} ∑_j t^j/j! · walkCount j n`. -/
private theorem hasSum_walkCount (t : ℝ) (n : ℤ) : HasSum (walkTerm t n) (Real.exp (2 * t) * lineHeatKernel t n) := by
  have hexp (x : ℝ) : HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := -Real.pi) (b := Real.pi)
    (F := fun (j : ℕ) (θ : ℝ) => (2 * t * Real.cos θ) ^ j / (j.factorial : ℝ) * Real.cos (n * θ))
    (f := fun θ : ℝ => Real.exp (2 * t * Real.cos θ) * Real.cos (n * θ))
    (fun j _ => |2 * t| ^ j / (j.factorial : ℝ))
    (fun j => (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun j => Filter.Eventually.of_forall fun θ _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_mul (2 * t), Nat.abs_cast]
      calc (|2 * t| * |Real.cos θ|) ^ j / (j.factorial : ℝ) * |Real.cos (n * θ)|
          ≤ (|2 * t| * 1) ^ j / (j.factorial : ℝ) * 1 := by gcongr <;> exact Real.abs_cos_le_one _
        _ = _ := by rw [mul_one, mul_one])
    (Filter.Eventually.of_forall fun _ _ => (hexp _).summable)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ => (hexp _).mul_right _)
  have h' := h.mul_left (2 * Real.pi)⁻¹
  convert h' using 1
  · funext j
    rw [walkTerm, walkCount, mul_left_comm, ← intervalIntegral.integral_const_mul]
    congr 2; funext θ
    rw [mul_right_comm 2 t, mul_pow _ t]; ring
  · rw [lineHeatKernel, mul_left_comm, ← intervalIntegral.integral_const_mul]
    congr 2; funext θ
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

private theorem lineHeatKernel_nonneg {t : ℝ} (ht : 0 ≤ t) (n : ℤ) : 0 ≤ lineHeatKernel t n := by
  have h := (hasSum_walkCount t n).nonneg fun j => mul_nonneg (by positivity) (walkCount_nonneg j n)
  exact nonneg_of_mul_nonneg_right h (Real.exp_pos _)

private theorem summable_norm_walkTerm {t : ℝ} (ht : 0 ≤ t) (n : ℤ) : Summable fun j => ‖walkTerm t n j‖ :=
  (hasSum_walkCount t n).summable.congr fun j =>
    (Real.norm_of_nonneg (mul_nonneg (by positivity) (walkCount_nonneg j n))).symm

/-- The kernel of the walk on `ℤ²` in the coordinates `m+n` and `m-n`. -/
private theorem hasSum_mul {t : ℝ} (ht : 0 ≤ t) (m n : ℤ) :
    HasSum (fun N : ℕ => t ^ N / N.factorial * (walkCount N (m + n) * walkCount N (m - n)))
      (Real.exp (2 * t) * lineHeatKernel t m * (Real.exp (2 * t) * lineHeatKernel t n)) := by
  have hm := summable_norm_walkTerm ht m
  have hn := summable_norm_walkTerm ht n
  have h := (summable_norm_sum_mul_antidiagonal_of_summable_norm hm hn).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hm hn, (hasSum_walkCount t m).tsum_eq,
    (hasSum_walkCount t n).tsum_eq] at h
  convert h using 1
  funext N
  rw [← sum_choose_walkCount, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  obtain rfl := (mem_antidiagonal.mp hp).symm
  have hc : ((p.1 + p.2).choose p.1 : ℝ) * p.1.factorial * p.2.factorial = (p.1 + p.2).factorial := by
    rw [Nat.choose_symm_add]; exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
  rw [walkTerm, walkTerm, ← hc, pow_add]
  have : ((p.1 + p.2).choose p.1 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (Nat.le_add_right _ _)).ne'
  field_simp

private theorem mul_le_mul_of_abs_sub_le {t : ℝ} (ht : 0 ≤ t) {m n m' n' : ℤ} (hs : m + n = m' + n') (hd : |m - n| ≤ |m' - n'|) :
    lineHeatKernel t m' * lineHeatKernel t n' ≤ lineHeatKernel t m * lineHeatKernel t n := by
  have h := hasSum_le (fun N => by
    rw [hs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (walkCount_le N hd (by omega)) (walkCount_nonneg N _)) (by positivity))
    (hasSum_mul ht m' n') (hasSum_mul ht m n)
  rw [mul_mul_mul_comm, mul_mul_mul_comm (Real.exp _) (lineHeatKernel t m)] at h
  exact le_of_mul_le_mul_left h (by positivity)

end HeatShape

open HeatShape in
/-- **The heat kernel of `ℤ` is log-concave**, and it does not increase in `|n|` (row K1; for the reflections at `paper/phi44eps.tex`, line 1529). -/
theorem lineHeatKernelShape : Phi44Eps.LineHeatKernel.partShape.Stmt := by
  intro t ht
  refine ⟨fun m n m' n' hs hd => mul_le_mul_of_abs_sub_le ht hs hd, fun n n' h => ?_⟩
  have hneg (k : ℤ) : lineHeatKernel t (-k) = lineHeatKernel t k := by unfold lineHeatKernel; simp
  have h1 := mul_le_mul_of_abs_sub_le ht (m := n) (n := -n) (m' := n') (n' := -n') (by ring) (by
    rw [sub_neg_eq_add, sub_neg_eq_add, ← two_mul, ← two_mul, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg 2))
  rw [hneg, hneg] at h1
  exact abs_le_of_sq_le_sq' (by rw [sq, sq]; exact h1) (lineHeatKernel_nonneg ht n) |>.2

end Phi44Eps.Proofs
