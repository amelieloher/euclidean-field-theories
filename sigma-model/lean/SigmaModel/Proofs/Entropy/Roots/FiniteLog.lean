module

public import SigmaModel.Proofs.Entropy.Roots.LogRemainder
public import SigmaModel.Proofs.Entropy.Roots.LogCoefficients

/-!
# Finite paired-root products
P2:L5268–5279. Positivity, logarithmic coefficients and the real-axis bounds
for a finite product of normalized quadratics.
-/

public section

namespace SigmaModel
namespace EntropyRootAnalysis

open Filter Set Finset
open scoped Topology

/-- Taylor coefficients of the finite product logarithm. -/
theorem product_deriv {ι : Type*} (s : Finset ι) (a : ι → ℝ) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ => Complex.log (∏ i ∈ s, (1 + (a i : ℂ) * z ^ 2))) 0 =
      ((n.factorial : ℝ) * ∑ i ∈ s, pairCoeff (a i) n : ℝ) := by
  let f := fun i (z : ℂ) => 1 + (a i : ℂ) * z ^ 2
  have h := log_prod_eventuallyEq s f (fun i _ => by dsimp [f]; fun_prop)
    (fun i _ => by simp [f])
  have hc (i : ι) : ContDiffAt ℂ n (fun z => Complex.log (f i z)) 0 := by
    apply (Complex.contDiffAt_log (x := f i 0) (by simp [f])).comp
    dsimp [f]
    fun_prop
  have hd (i : ι) : iteratedDeriv n (fun z => Complex.log (f i z)) 0 =
      ((n.factorial : ℝ) * pairCoeff (a i) n : ℝ) := by
    have h' := pair_deriv (a i) n
    have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    apply (div_eq_iff hn).mp at h'
    change iteratedDeriv n (fun z => Complex.log (f i z)) 0 = _ at h'
    rw [h']
    push_cast
    ring
  change iteratedDeriv n (fun z => Complex.log (∏ i ∈ s, f i z)) 0 = _
  rw [h.iteratedDeriv_eq n, iteratedDeriv_fun_sum (fun i _ => hc i)]
  simp only [hd, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, Finset.mul_sum]

private theorem pair_taylor_sum (a t : ℝ) (l : ℕ) :
    ∑ k ∈ range (2 * l + 1), pairCoeff a k * t ^ k =
      ∑ k ∈ range (l + 1), (-1 : ℝ) ^ (k + 1) * (a * t ^ 2) ^ k / k := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [show 2 * (l + 1) + 1 = (2 * l + 1) + 2 by omega,
      Finset.sum_range_add, ih, Finset.sum_range_succ]
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.add_zero,
      pairCoeff_odd, zero_mul, show 2 * l + 1 + 1 = 2 * (l + 1) by omega, pairCoeff_even,
      zero_add, mul_pow, pow_mul]
    ring

private theorem pair_remainder (a t : ℝ) (ha : 0 ≤ a) (l : ℕ) :
    |Real.log (1 + a * t ^ 2) -
      ∑ k ∈ range (2 * l + 1), pairCoeff a k * t ^ k| ≤
        (a * t ^ 2) ^ (l + 1) / (l + 1 : ℝ) := by
  rw [pair_taylor_sum]
  exact log_one_add_taylor_bound _ (by positivity) l

/-- The positive real-axis value of the finite product. -/
theorem product_real {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (t : ℝ) :
    (∏ i ∈ s, (1 + (a i : ℂ) * (t : ℂ) ^ 2)) =
      ((∏ i ∈ s, (1 + a i * t ^ 2) : ℝ) : ℂ) ∧
      (1 : ℝ) ≤ ∏ i ∈ s, (1 + a i * t ^ 2) := by
  constructor
  · push_cast
    rfl
  · apply Finset.one_le_prod₀
    intro i hi
    have h : 0 ≤ a i * t ^ 2 := by have := ha i hi; positivity
    linarith

private theorem product_log_real {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (t : ℝ) :
    Real.log (∏ i ∈ s, (1 + (a i : ℂ) * (t : ℂ) ^ 2)).re =
      ∑ i ∈ s, Real.log (1 + a i * t ^ 2) := by
  rw [(product_real s a ha t).1, Complex.ofReal_re, Real.log_prod]
  exact fun i hi => by have := ha i hi; positivity

/-- The quadratic upper bound for a finite product logarithm. -/
theorem product_quadratic {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (t : ℝ) :
    Real.log (∏ i ∈ s, (1 + (a i : ℂ) * (t : ℂ) ^ 2)).re ≤
      (iteratedDeriv 2
        (fun z : ℂ => Complex.log (∏ i ∈ s, (1 + (a i : ℂ) * z ^ 2))) 0).re * t ^ 2 / 2 := by
  rw [product_log_real s a ha, product_deriv, Complex.ofReal_re]
  have hc (i : ι) : pairCoeff (a i) 2 = a i := by
    simpa using pairCoeff_even (a i) 1
  simp only [hc, show (2 : ℕ).factorial = 2 by decide, Nat.cast_ofNat]
  rw [show (2 : ℝ) * (∑ i ∈ s, a i) * t ^ 2 / 2 = ∑ i ∈ s, a i * t ^ 2 by
    rw [← Finset.sum_mul]; ring]
  apply Finset.sum_le_sum
  intro i hi
  have h := Real.log_le_sub_one_of_pos (x := 1 + a i * t ^ 2) (by have := ha i hi; positivity)
  linarith


private theorem product_taylor_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (t : ℝ) (m : ℕ) :
    ∑ k ∈ range m,
      (iteratedDeriv k
        (fun z : ℂ => Complex.log (∏ i ∈ s, (1 + (a i : ℂ) * z ^ 2))) 0).re *
          t ^ k / (k.factorial : ℝ) =
      ∑ i ∈ s, ∑ k ∈ range m, pairCoeff (a i) k * t ^ k := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [product_deriv, Complex.ofReal_re, ← Finset.sum_mul]
  have hn : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private theorem product_next_abs {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (t : ℝ) (l : ℕ) :
    |∑ i ∈ s, pairCoeff (a i) (2 * l + 2)| * t ^ (2 * l + 2) =
      ∑ i ∈ s, (a i * t ^ 2) ^ (l + 1) / (l + 1 : ℝ) := by
  rw [show 2 * l + 2 = 2 * (l + 1) by omega]
  simp only [pairCoeff_even]
  have hsum : ∑ i ∈ s, (-1 : ℝ) ^ (l + 1 + 1) * a i ^ (l + 1) / (l + 1 : ℕ) =
      (-1 : ℝ) ^ (l + 1 + 1) * ∑ i ∈ s, a i ^ (l + 1) / (l + 1 : ℝ) := by
    rw [Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    ring
  push_cast at hsum ⊢
  rw [hsum, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Finset.sum_nonneg fun i hi => by have := ha i hi; positivity),
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_mul, mul_pow]
  ring

/-- The log Taylor remainder for a finite product, controlled by its next
even coefficient. -/
theorem product_remainder {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (t : ℝ) (l : ℕ) :
    let G := fun z : ℂ => Complex.log (∏ i ∈ s, (1 + (a i : ℂ) * z ^ 2))
    |Real.log (∏ i ∈ s, (1 + (a i : ℂ) * (t : ℂ) ^ 2)).re -
      ∑ k ∈ range (2 * l + 1), (iteratedDeriv k G 0).re * t ^ k / (k.factorial : ℝ)| ≤
      |(iteratedDeriv (2 * l + 2) G 0).re| * t ^ (2 * l + 2) /
        ((2 * l + 2).factorial : ℝ) := by
  dsimp only
  rw [product_log_real s a ha, product_taylor_sum, ← Finset.sum_sub_distrib, product_deriv,
    Complex.ofReal_re, abs_mul]
  have hn : (0 : ℝ) < (2 * l + 2).factorial := by positivity
  rw [abs_of_pos hn, show (↑(2 * l + 2).factorial : ℝ) *
      |∑ i ∈ s, pairCoeff (a i) (2 * l + 2)| * t ^ (2 * l + 2) /
        (↑(2 * l + 2).factorial : ℝ) =
      |∑ i ∈ s, pairCoeff (a i) (2 * l + 2)| * t ^ (2 * l + 2) by field_simp,
    product_next_abs s a ha]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun i hi => pair_remainder (a i) t (ha i hi) l

end EntropyRootAnalysis
end SigmaModel
