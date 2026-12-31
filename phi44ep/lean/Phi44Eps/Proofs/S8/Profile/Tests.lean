module

public import Phi44Eps.Proofs.S8.Profile.Weights
import Phi44Eps.Proofs.S7.Bounds.ProfileSums
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Abel

/-!
# The class of test functions (e.crit.class)

Paper `paper/phi44eps.tex`, lines 2541–2560. A function in the class grows at most polynomially; against a symmetric kernel with sum zero at the length `t ≤ R` it gives a factor `(t/R)²`; and the mean of
its translates over jumps of length `t` is in the class again, up to a factor `|J| + C t/R`. The last fact replaces the bound of the moments of the Poisson process: the factors `1 + C t/R` have a bounded product.
-/

@[expose] public section

namespace Phi44Eps.Proofs.Comparison

/-- The class e.crit.class, up to the factor `A`. -/
def InClass (R : ℝ) (k : ℕ) (A : ℝ) (ψ : Site → ℝ) : Prop :=
  ∀ x z : Site, |ψ (x + z) + ψ (x - z) - 2 * ψ x| ≤ A * (siteNorm z ^ 2 / R ^ 2 * (1 + (siteNorm x + siteNorm z) / R) ^ k)

variable {R A B t : ℝ} {k : ℕ} {ψ a J : Site → ℝ}

theorem siteNorm_zero : siteNorm (0 : Site) = 0 := by simp [siteNorm_eq]

theorem InClass.neg (h : InClass R k A ψ) : InClass R k A fun x => -ψ x := fun x z => by
  have h1 : -ψ (x + z) + -ψ (x - z) - 2 * -ψ x = -(ψ (x + z) + ψ (x - z) - 2 * ψ x) := by ring
  rw [h1, abs_neg]
  exact h x z

theorem InClass.div (h : InClass R k A ψ) (hB : 0 < B) (hA : A ≤ B) (hR : 0 < R) : InClass R k 1 fun x => B⁻¹ * ψ x := fun x z => by
  have h1 : B⁻¹ * ψ (x + z) + B⁻¹ * ψ (x - z) - 2 * (B⁻¹ * ψ x) = B⁻¹ * (ψ (x + z) + ψ (x - z) - 2 * ψ x) := by ring
  have h2 : 0 ≤ siteNorm z ^ 2 / R ^ 2 * (1 + (siteNorm x + siteNorm z) / R) ^ k := by
    have := Present.siteNorm_nonneg x
    have := Present.siteNorm_nonneg z
    positivity
  rw [h1, abs_mul, abs_of_pos (inv_pos.2 hB), one_mul, inv_mul_le_iff₀ hB]
  exact (h x z).trans (mul_le_mul_of_nonneg_right hA h2)

/-! ### Growth -/

/-- The integer part of `x/2`. -/
private def half (x : Site) : Site := fun i => x i / 2

private theorem half_norm (x : Site) (hx : 2 ≤ ‖x‖) : ‖half x‖ ≤ (‖x‖ + 1) / 2 := by
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
  have h1 : |(x i : ℝ)| ≤ ‖x‖ := by simpa [Int.norm_eq_abs] using norm_le_pi_norm x i
  rw [Int.norm_eq_abs, half]
  have h2 : 2 * (x i / 2) ≤ x i := by omega
  have h3 : x i ≤ 2 * (x i / 2) + 1 := by omega
  have h2' : (2 : ℝ) * ((x i / 2 : ℤ) : ℝ) ≤ x i := by exact_mod_cast h2
  have h3' : (x i : ℝ) ≤ 2 * ((x i / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast h3
  obtain ⟨h4, h5⟩ := abs_le.1 h1
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem supNorm_le (x : Site) : ‖x‖ ≤ siteNorm x :=
  (pi_norm_le_iff_of_nonneg (Present.siteNorm_nonneg x)).2 fun i => by
    rw [Int.norm_eq_abs]
    exact KernelBounds.abs_coord_le_siteNorm x i

private theorem siteNorm_le_sup (x : Site) : siteNorm x ≤ 3 * ‖x‖ := by
  refine (KernelBounds.siteNorm_le_sum x).trans ?_
  refine (Finset.sum_le_card_nsmul Finset.univ _ ‖x‖ fun i _ => ?_).trans_eq (by simp)
  simpa [Int.norm_eq_abs] using norm_le_pi_norm x i

/-- A function of the class grows at most polynomially: `x = 2q + r` with `r ∈ {0,1}³`, and `q`, `q + r`, `-r` are the points of a second difference. -/
theorem InClass.growth (hR : 1 ≤ R) (hA : 0 ≤ A) (h : InClass R k A ψ) : ∃ B, 0 ≤ B ∧ ∀ x, |ψ x| ≤ B * (1 + siteNorm x) ^ (k + 4) := by
  have hR0 : 0 < R := one_pos.trans_le hR
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x : Site, ‖x‖ ≤ 2 → |ψ x| ≤ M := by
    have hf : {x : Site | ‖x‖ ≤ 2}.Finite := by
      have : {x : Site | ‖x‖ ≤ 2} = Metric.closedBall 0 2 := by ext x; simp
      rw [this]
      exact (isCompact_closedBall (0 : Site) 2).finite_of_discrete
    obtain ⟨M, hM⟩ := (hf.image fun x => |ψ x|).bddAbove
    exact ⟨M, fun x hx => hM ⟨x, hx, rfl⟩⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by simp))
  set D : ℝ := A * 6 ^ 2 * 10 ^ k with hD
  have hD0 : 0 ≤ D := by positivity
  set B : ℝ := 30 * (M + D) with hB
  have hB0 : 0 ≤ B := by positivity
  have key : ∀ n : ℕ, ∀ x : Site, ‖x‖ ≤ n → |ψ x| ≤ B * (1 + ‖x‖) ^ (k + 4) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx
      have h1 : 1 ≤ (1 + ‖x‖) ^ (k + 4) := one_le_pow₀ (by linarith [norm_nonneg x])
      by_cases h2 : ‖x‖ ≤ 2
      · calc |ψ x| ≤ M := hM x h2
          _ ≤ B := by rw [hB]; linarith
          _ ≤ _ := le_mul_of_one_le_right hB0 h1
      · have h2' : 2 ≤ ‖x‖ := (not_le.1 h2).le
        have hq := half_norm x h2'
        have hn : (2 : ℝ) < n := (not_le.1 h2).trans_le hx
        have hn' : 2 < n := by exact_mod_cast hn
        have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn'
        have hq1 : ‖half x‖ ≤ ((n - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          linarith
        have h3 := ih (n - 1) (by omega) (half x) hq1
        set q := half x with hqdef
        set r : Site := x - q - q with hr
        have hr1 : ‖r‖ ≤ 2 := by
          refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
          have h4 : r i = 0 ∨ r i = 1 := by
            simp only [hr, hqdef, Pi.sub_apply, half]
            omega
          rcases h4 with h4 | h4 <;> rw [h4] <;> norm_num
        have h4 := h q (x - q)
        have e1 : q + (x - q) = x := by abel
        have e2 : q - (x - q) = -r := by rw [hr]; abel
        rw [e1, e2] at h4
        have h5 := hM (-r) (by rwa [norm_neg])
        set X := ‖x‖ with hX
        have hzn : siteNorm (x - q) ≤ 6 * (1 + X) := by
          refine (siteNorm_le_sup _).trans ?_
          have := norm_sub_le x q
          linarith
        have hqn : siteNorm q ≤ 3 * (1 + X) := (siteNorm_le_sup q).trans (by linarith)
        have hz0 := Present.siteNorm_nonneg (x - q)
        have hq0 := Present.siteNorm_nonneg q
        have hX1 : 1 ≤ 1 + X := by linarith
        have h6 : siteNorm (x - q) ^ 2 / R ^ 2 * (1 + (siteNorm q + siteNorm (x - q)) / R) ^ k ≤ 6 ^ 2 * 10 ^ k * (1 + X) ^ (k + 2) := by
          have h7 : siteNorm (x - q) ^ 2 / R ^ 2 ≤ (6 * (1 + X)) ^ 2 :=
            (div_le_self (sq_nonneg _) (one_le_pow₀ hR)).trans (pow_le_pow_left₀ hz0 hzn 2)
          have h8 : 1 + (siteNorm q + siteNorm (x - q)) / R ≤ 10 * (1 + X) := by
            have := div_le_self (add_nonneg hq0 hz0) hR
            linarith
          have h9 := pow_le_pow_left₀ (by positivity) h8 k
          refine (mul_le_mul h7 h9 (by positivity) (by positivity)).trans_eq ?_
          rw [mul_pow, mul_pow, pow_add]
          ring
        have h7 : |ψ x| ≤ 2 * |ψ q| + |ψ (-r)| + D * (1 + X) ^ (k + 2) := by
          have h8 := h4.trans (mul_le_mul_of_nonneg_left h6 hA)
          have h9 : ψ x = (ψ x + ψ (-r) - 2 * ψ q) + 2 * ψ q - ψ (-r) := by ring
          have h10 := abs_sub ((ψ x + ψ (-r) - 2 * ψ q) + 2 * ψ q) (ψ (-r))
          have h11 := abs_add_le (ψ x + ψ (-r) - 2 * ψ q) (2 * ψ q)
          rw [← h9] at h10
          rw [abs_mul 2, abs_two] at h11
          have h12 : A * (6 ^ 2 * 10 ^ k * (1 + X) ^ (k + 2)) = D * (1 + X) ^ (k + 2) := by rw [hD]; ring
          linarith
        have h8 : (1 + ‖q‖) ^ (k + 4) ≤ 0.4823 * (1 + X) ^ (k + 4) := by
          have h9 : 1 + ‖q‖ ≤ 5 / 6 * (1 + X) := by linarith
          refine (pow_le_pow_left₀ (by positivity) h9 _).trans ?_
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [pow_add]
          exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).trans (by norm_num)
        have h9 : (1 + X) ^ (k + 2) ≤ (1 + X) ^ (k + 4) := pow_le_pow_right₀ hX1 (by omega)
        have h10 := mul_le_mul_of_nonneg_left h8 hB0
        have h11 := mul_le_mul_of_nonneg_left h9 hD0
        have h12 := le_mul_of_one_le_right hM0 h1
        have h13 : B * (1 + X) ^ (k + 4) = 30 * (M * (1 + X) ^ (k + 4)) + 30 * (D * (1 + X) ^ (k + 4)) := by rw [hB]; ring
        have h14 : 0 ≤ M * (1 + X) ^ (k + 4) := by positivity
        have h15 : 0 ≤ D * (1 + X) ^ (k + 4) := by positivity
        linarith
  refine ⟨B, hB0, fun x => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
  refine (key n x hn).trans (mul_le_mul_of_nonneg_left ?_ hB0)
  exact pow_le_pow_left₀ (by positivity) (by linarith [supNorm_le x]) _

/-! ### A symmetric kernel with sum zero -/

/-- The second moment is all that is seen (lines 2548–2552). -/
theorem InClass.pairing_le (ht : 0 < t) (htR : t ≤ R) (hA : 0 ≤ A) (h : InClass R k A ψ) (hs : ∀ x, a (-x) = a x) (h0 : HasSum a 0) {N : ℝ}
    (hN : NormLE t (k + 2) a N) (hψ : Summable fun x => ψ x * a x) : |∑' x, ψ x * a x| ≤ A / 2 * (t / R) ^ 2 * N := by
  have hR : 0 < R := ht.trans_le htR
  have h1 : ∑' x, ψ (-x) * a x = ∑' x, ψ x * a x := by
    rw [← (Equiv.neg Site).tsum_eq fun x => ψ x * a x]
    exact tsum_congr fun x => by rw [Equiv.neg_apply, hs]
  have h1' : Summable fun x => ψ (-x) * a x := by
    refine ((Equiv.neg Site).summable_iff.2 hψ).congr fun x => ?_
    simp only [Function.comp_apply, Equiv.neg_apply, hs]
  have h2 : ∑' x, (ψ (0 + x) + ψ (0 - x) - 2 * ψ 0) * a x = 2 * ∑' x, ψ x * a x := by
    have e (x : Site) : (ψ (0 + x) + ψ (0 - x) - 2 * ψ 0) * a x = ψ x * a x + ψ (-x) * a x - 2 * ψ 0 * a x := by rw [zero_add, zero_sub]; ring
    simp only [e]
    rw [(hψ.add h1').tsum_sub (h0.summable.mul_left _), hψ.tsum_add h1', h1, tsum_mul_left, h0.tsum_eq]
    ring
  have h3 (x : Site) : |ψ (0 + x) + ψ (0 - x) - 2 * ψ 0| ≤ A * (t / R) ^ 2 * wt t (k + 2) x := by
    refine (h 0 x).trans ?_
    rw [siteNorm_zero, zero_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hA
    have h4 := wt_length ht htR k x
    have h5 : (siteNorm x / t) ^ 2 ≤ wt t 2 x := pow_le_pow_left₀ (ratio_nonneg ht x) (by linarith) 2
    calc siteNorm x ^ 2 / R ^ 2 * (1 + siteNorm x / R) ^ k = (t / R) ^ 2 * ((siteNorm x / t) ^ 2 * wt R k x) := by
          rw [wt]
          field_simp
      _ ≤ (t / R) ^ 2 * (wt t 2 x * wt t k x) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul h5 h4 (wt_pos hR k x).le (wt_pos ht 2 x).le) (sq_nonneg _)
      _ = _ := by rw [wt_mul, add_comm 2 k]
  have h4 := hN.abs_tsum_le (by positivity) h3
  rw [h2, abs_mul, abs_of_pos two_pos] at h4
  linarith

/-! ### The mean over a jump -/

theorem one_add_pow_le (k : ℕ) {s : ℝ} (hs : 0 ≤ s) : (1 + s) ^ k ≤ 1 + k * s * (1 + s) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 0 ≤ (1 + s) ^ k := by positivity
    have h2 : (1 + s) ^ k ≤ (1 + s) ^ (k + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ k)
    have h3 : k * s * (1 + s) ^ k ≤ k * s * (1 + s) ^ (k + 1) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h2 hs
    push_cast
    calc (1 + s) ^ (k + 1) = (1 + s) ^ k + s * (1 + s) ^ k := by ring
      _ ≤ (1 + k * s * (1 + s) ^ (k + 1)) + s * (1 + s) ^ (k + 1) := by linarith
      _ = _ := by ring

/-- The mean of a function of the class over a jump of the length `t ≤ R`, with a kernel `J ≥ 0` of mass `j`, is in the class with the factor `j + k(t/R)L`. -/
theorem InClass.average (ht : 0 < t) (htR : t ≤ R) (h : InClass R k 1 ψ) (hJ : ∀ x, 0 ≤ J x) {j L : ℝ} (hj : HasSum J j)
    (hL : NormLE t (k + 1) J L) (hψ : ∀ x, Summable fun b => J b * ψ (x + b)) : InClass R k (j + k * (t / R) * L) fun x => ∑' b, J b * ψ (x + b) := by
  have hR : 0 < R := ht.trans_le htR
  have hw (b : Site) : J b * wt R k b ≤ J b + k * (t / R) * (|J b| * wt t (k + 1) b) := by
    rw [abs_of_nonneg (hJ b)]
    have h1 := one_add_pow_le k (ratio_nonneg hR b)
    have h2 := wt_length ht htR k b
    have h3 : siteNorm b / t ≤ wt t 1 b := by rw [wt, pow_one]; linarith
    have h4 : siteNorm b / R = t / R * (siteNorm b / t) := by field_simp
    have h5 : wt R k b ≤ 1 + k * (t / R) * wt t (k + 1) b := by
      refine h1.trans ?_
      change 1 + (k : ℝ) * (siteNorm b / R) * wt R k b ≤ _
      rw [h4, add_comm k 1, ← wt_mul]
      have h6 : siteNorm b / t * wt R k b ≤ wt t 1 b * wt t k b := mul_le_mul h3 h2 (wt_pos hR k b).le (wt_pos ht 1 b).le
      have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ (k : ℝ) * (t / R))
      linarith
    exact (mul_le_mul_of_nonneg_left h5 (hJ b)).trans_eq (by ring)
  have hs2 := hj.summable.add (hL.summable.mul_left (k * (t / R)))
  have hs1 : Summable fun b => J b * wt R k b := .of_nonneg_of_le (fun b => mul_nonneg (hJ b) (wt_pos hR k b).le) hw hs2
  have hle : ∑' b, J b * wt R k b ≤ j + k * (t / R) * L := by
    refine (hs1.tsum_le_tsum hw hs2).trans ?_
    rw [hj.summable.tsum_add (hL.summable.mul_left _), hj.tsum_eq, tsum_mul_left]
    have := mul_le_mul_of_nonneg_left hL.le (by positivity : 0 ≤ (k : ℝ) * (t / R))
    linarith
  intro x z
  have hx0 := Present.siteNorm_nonneg x
  have hz0 := Present.siteNorm_nonneg z
  set P := siteNorm z ^ 2 / R ^ 2 * (1 + (siteNorm x + siteNorm z) / R) ^ k with hP
  have hP0 : 0 ≤ P := by positivity
  have h1 : (∑' b, J b * ψ (x + z + b)) + (∑' b, J b * ψ (x - z + b)) - 2 * ∑' b, J b * ψ (x + b) =
      ∑' b, J b * (ψ (x + b + z) + ψ (x + b - z) - 2 * ψ (x + b)) := by
    rw [← tsum_mul_left, ← (hψ _).tsum_add (hψ _), ← ((hψ _).add (hψ _)).tsum_sub ((hψ _).mul_left 2)]
    refine tsum_congr fun b => ?_
    rw [add_right_comm x z b, show x - z + b = x + b - z by abel]
    ring
  have h2 (b : Site) : ‖J b * (ψ (x + b + z) + ψ (x + b - z) - 2 * ψ (x + b))‖ ≤ P * (J b * wt R k b) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ b)]
    have hb0 := Present.siteNorm_nonneg b
    have h3 : 1 + (siteNorm (x + b) + siteNorm z) / R ≤ (1 + (siteNorm x + siteNorm z) / R) * (1 + siteNorm b / R) := by
      have h4 := div_le_div_of_nonneg_right (Present.siteNorm_add x b) hR.le
      have h5 : 0 ≤ (siteNorm x + siteNorm z) / R * (siteNorm b / R) := by positivity
      rw [add_div] at h4
      have h6 := add_div (siteNorm (x + b)) (siteNorm z) R
      have h7 := add_div (siteNorm x) (siteNorm z) R
      nlinarith
    have h4 := pow_le_pow_left₀ (by have := Present.siteNorm_nonneg (x + b); positivity) h3 k
    rw [mul_pow] at h4
    have h5 := (h (x + b) z).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity)) zero_le_one)
    refine (mul_le_mul_of_nonneg_left h5 (hJ b)).trans_eq ?_
    rw [hP, wt]
    ring
  rw [h1]
  refine (tsum_of_norm_bounded (hs1.mul_left P).hasSum h2).trans ?_
  rw [tsum_mul_left, mul_comm]
  exact mul_le_mul_of_nonneg_right hle hP0

end Phi44Eps.Proofs.Comparison
