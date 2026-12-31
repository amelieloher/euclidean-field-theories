module

public import Phi44Eps.Statements.S5.FieldStatements
import Phi44Eps.Proofs.Foundations.CumulantAlgebra.Independent
import Phi44Eps.Proofs.S5.FieldCovariance.Exponential
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S9.LogZ.Cumulants

/-!
# Cumulants of linear functions are bounded uniformly in the source

Paper `paper/phi44eps.tex`, proof of Proposition 9.3, line 2822: "By Lemma 5.5(iv) … the centred variables `⟨q_i,φ⟩` have exponential moments that are bounded uniformly in the source. So every derivative of `F` of
order at least two is bounded by a constant that depends on the order only." Here the law is any finite ferromagnet in any field, and the constant depends on the number of entries and on a bound of
`⟨|q_i|, G(0)|q_i|⟩`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.LogZ

open GrowingSource

/-- The constant of `abs_logZDeriv_le`. -/
noncomputable def cumulantBound (n : ℕ) (M : ℝ) : ℝ :=
  ∑ π : Finpartition (univ : Finset (Fin n)), ((#π.parts - 1).factorial : ℝ) * ∏ _Q ∈ π.parts, (n * (2 * Real.exp (n ^ 2 * M / 2)) + 1)

theorem cumulantBound_nonneg (n : ℕ) (M : ℝ) : 0 ≤ cumulantBound n M := by
  unfold cumulantBound
  positivity

/-- A product of numbers is at most a sum of exponentials. -/
private theorem prod_abs_le {n : ℕ} (Q : Finset (Fin n)) (u : Fin n → ℝ) :
    ∏ i ∈ Q, |u i| ≤ (∑ i, (Real.exp (n * u i) + Real.exp (-(n * u i)))) + 1 := by
  have h1 : ∏ i ∈ Q, |u i| ≤ Real.exp (∑ i, |u i|) := by
    refine (prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => (by linarith [Real.add_one_le_exp |u i|] : |u i| ≤ Real.exp |u i|)).trans ?_
    rw [← Real.exp_sum]
    exact Real.exp_le_exp.2 (sum_le_sum_of_subset_of_nonneg (subset_univ Q) fun _ _ _ => abs_nonneg _)
  refine h1.trans ?_
  have hpos (i : Fin n) : 0 ≤ Real.exp (n * u i) + Real.exp (-(n * u i)) := by positivity
  rcases (univ : Finset (Fin n)).eq_empty_or_nonempty with h0 | h0
  · simp [h0]
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun i => |u i|) h0
  have h2 : ∑ i, |u i| ≤ n * |u j| := (sum_le_card_nsmul _ _ _ hj).trans_eq (by simp)
  have h3 : Real.exp (n * |u j|) ≤ Real.exp (n * u j) + Real.exp (-(n * u j)) := by
    rcases abs_cases (u j) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · linarith [Real.exp_pos (-(n * u j))]
    · rw [mul_neg]
      linarith [Real.exp_pos (n * u j)]
  have h4 := single_le_sum (f := fun i => Real.exp (n * u i) + Real.exp (-(n * u i))) (fun i _ => hpos i) (mem_univ j)
  linarith [Real.exp_le_exp.2 h2]

/-- **Cumulants are bounded uniformly in the source.** -/
theorem abs_logZDeriv_le {X : Type} [Fintype X] {g : ℝ≥0∞} {b : ℝ} {J : Matrix X X ℝ} (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) (h : X → ℝ) {n : ℕ}
    (hn : 2 ≤ n) {q : Fin n → X → ℝ} {M : ℝ} (hq : ∀ i, absQuadratic (ferroLaw g b J 0) univ (q i) ≤ M) :
    |logZDeriv (ferroLaw g b J h) q| ≤ cumulantBound n M := by
  obtain ⟨hE, -, hS⟩ := arbitraryFieldExponential X g b J h hgb hJ
  set μ := ferroLaw g b J h with hμ
  have hP := hE.1
  let U : Fin n → (X → ℝ) → ℝ := fun i φ => fieldPairing (q i) φ + -∑ x, q i x * fieldMean μ x
  have hlin (i : Fin n) : fieldPairing (q i) = linearSum univ (q i) := funext fun φ => fieldPairing_eq_linearSum (by simp) φ
  have hL (i : Fin n) : IsLocal (fieldPairing (q i)) := hlin i ▸ isLocal_linearSum _ _
  have hU (i : Fin n) (c : ℝ) (φ : X → ℝ) : c * U i φ = ∑ x, (c * q i x) * (φ x - fieldMean μ x) := by
    simp only [U, hlin, linearSum, mul_add, mul_neg, mul_sum, mul_sub, sum_sub_distrib, mul_assoc]
    ring
  have hexp (i : Fin n) (c : ℝ) : Integrable (fun φ => Real.exp (c * U i φ)) μ := by
    have h1 := ((isLocal_exp_linearSum univ fun x => c * q i x).integrable hE).mul_const (Real.exp (c * -∑ x, q i x * fieldMean μ x))
    refine h1.congr (ae_of_all _ fun φ => ?_)
    simp only [U, hlin, linearSum, mul_add, Real.exp_add, mul_sum, mul_assoc]
  have hexple (i : Fin n) (c : ℝ) (hc : c ^ 2 = n ^ 2) : ∫ φ, Real.exp (c * U i φ) ∂μ ≤ Real.exp (n ^ 2 * M / 2) := by
    simp only [hU]
    refine (hS univ fun x => c * q i x).trans (Real.exp_le_exp.2 ?_)
    have h1 : absQuadratic (ferroLaw g b J 0) univ (fun x => c * q i x) = c ^ 2 * absQuadratic (ferroLaw g b J 0) univ (q i) := by
      simp only [absQuadratic, mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      rw [abs_mul, abs_mul, ← sq_abs c]
      ring
    rw [h1, hc]
    have := mul_le_mul_of_nonneg_left (hq i) (sq_nonneg (n : ℝ))
    linarith
  have hmom (Q : Finset (Fin n)) : |∫ φ, ∏ i ∈ Q, U i φ ∂μ| ≤ n * (2 * Real.exp (n ^ 2 * M / 2)) + 1 := by
    have hint : Integrable (fun φ => (∑ i, (Real.exp (n * U i φ) + Real.exp (-(n * U i φ)))) + 1) μ := by
      refine (integrable_finsetSum _ fun i _ => (hexp i n).add ?_).add (integrable_const _)
      simpa only [neg_mul] using hexp i (-n)
    refine (norm_integral_le_of_norm_le (f := fun φ => ∏ i ∈ Q, U i φ) hint (ae_of_all _ fun φ => ?_)).trans ?_
    · rw [Real.norm_eq_abs, abs_prod]
      exact prod_abs_le Q fun i => U i φ
    · have h1 (i : Fin n) : Integrable (fun φ => Real.exp (-(n * U i φ))) μ := by simpa only [neg_mul] using hexp i (-n)
      have h4 (i : Fin n) : Integrable (fun φ => Real.exp (n * U i φ) + Real.exp (-(n * U i φ))) μ := (hexp i n).add (h1 i)
      rw [integral_add (integrable_finsetSum _ fun i _ => h4 i) (integrable_const _), integral_finsetSum _ fun i _ => h4 i]
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
      refine add_le_add ((sum_le_card_nsmul _ _ (2 * Real.exp (n ^ 2 * M / 2)) fun i _ => ?_).trans_eq (by simp)) le_rfl
      rw [integral_add (hexp i n) (h1 i)]
      have h2 := hexple i n rfl
      have h3 := hexple i (-n) (neg_sq _)
      simp only [neg_mul] at h3
      linarith
  have hshift : logZDeriv μ q = jointCumulant μ U :=
    (jointCumulantShift (X → ℝ) μ (Fin n) (fun i => fieldPairing (q i)) (fun i => -∑ x, q i x * fieldMean μ x) (by simpa using hn)
      fun Q => (isLocal_prod Q hL).integrable hE).symm
  rw [hshift, jointCumulant, cumulantBound]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun π _ => ?_)
  rw [abs_mul, abs_mul, abs_neg_one_pow, one_mul, Nat.abs_cast, abs_prod]
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun Q _ => hmom Q) (Nat.cast_nonneg _)

end Phi44Eps.Proofs.LogZ
