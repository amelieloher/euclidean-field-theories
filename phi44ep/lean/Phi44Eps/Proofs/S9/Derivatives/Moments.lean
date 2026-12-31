module

public import Phi44Eps.Statements.S9.SourceStatements
import Phi44Eps.Proofs.Foundations.CumulantAlgebra.Independent
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S9.LogZ.Cumulants
import Phi44Eps.Proofs.S9.LogZ.Jet
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Cumulants of variables with bounded exponential moments

Paper `paper/phi44eps.tex`, line 2822: "the centred variables `⟨q_i,φ⟩` have exponential moments that are bounded uniformly in the source. So every derivative of order at least two is bounded by a constant that depends on
the order only". A cumulant of order at least two does not change if constants are added, and the moments of centred variables are bounded by `l! ∑_i E[e^{Y_i} + e^{-Y_i}]`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Derivatives

open GrowingSource

/-- `∏_{i ∈ Q} |Y_i| ≤ l! ∑_i (e^{Y_i} + e^{-Y_i})` for a nonempty set `Q` of at most `l` indices. -/
private theorem abs_prod_le {l : ℕ} (Y : Fin l → ℝ) {Q : Finset (Fin l)} (hQ : Q.Nonempty) : |∏ i ∈ Q, Y i| ≤ l.factorial * ∑ i, (Real.exp (Y i) + Real.exp (-Y i)) := by
  obtain ⟨i, _, hi⟩ := exists_max_image Q (fun i => |Y i|) hQ
  have h1 : |∏ i ∈ Q, Y i| ≤ |Y i| ^ #Q := by
    rw [abs_prod]
    exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) hi).trans_eq (prod_const _)
  have h2 : |Y i| ^ #Q ≤ (#Q).factorial * Real.exp |Y i| := by
    have h := Real.pow_div_factorial_le_exp |Y i| (abs_nonneg _) #Q
    rwa [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos _), mul_comm] at h
  have h3 : ((#Q).factorial : ℝ) ≤ l.factorial := by exact_mod_cast Nat.factorial_le ((card_le_univ Q).trans_eq (Fintype.card_fin l))
  have h4 : Real.exp |Y i| ≤ Real.exp (Y i) + Real.exp (-Y i) := by
    rcases abs_cases (Y i) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · linarith [Real.exp_pos (-Y i)]
    · linarith [Real.exp_pos (Y i)]
  have h5 : Real.exp (Y i) + Real.exp (-Y i) ≤ ∑ i, (Real.exp (Y i) + Real.exp (-Y i)) :=
    single_le_sum (f := fun i => Real.exp (Y i) + Real.exp (-Y i)) (fun _ _ => by positivity) (mem_univ i)
  exact (h1.trans h2).trans (mul_le_mul h3 (h4.trans h5) (Real.exp_pos _).le (Nat.cast_nonneg _))

/-- **Bounded cumulants** (line 2822). If `⟨|q_i|, G |q_i|⟩ ≤ A` for all `i`, then the cumulant of order `l ≥ 2` of the variables `⟨q_i,φ⟩` is bounded by a constant that depends on `A` and `l` only. -/
theorem exists_cumulant_bound (A : ℝ) (l : ℕ) (hl : 2 ≤ l) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (μ μ₀ : Measure Field), HasExpMoments μ → SubgaussianBy μ μ₀ →
    ∀ q : Fin l → Field, (∀ i, (q i).support.Finite) → (∀ i (s : Finset Site), absQuadratic μ₀ s (q i) ≤ A) → |logZDeriv μ q| ≤ B := by
  set M : ℝ := l.factorial * ∑ _i : Fin l, (Real.exp (A / 2) + Real.exp (A / 2)) with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨∑ π : Finpartition (univ : Finset (Fin l)), (#π.parts - 1).factorial * ∏ _Q ∈ π.parts, M, by positivity, fun μ μ₀ hμ hsub q hq hA => ?_⟩
  have := hμ.1
  let m : Fin l → ℝ := fun i => -∑ x ∈ (hq i).toFinset, q i x * fieldMean μ x
  let Y : Fin l → Field → ℝ := fun i φ => fieldPairing (q i) φ + m i
  have hLoc (i : Fin l) : IsLocal (Y i) := by
    have h := isLocal_of_lipschitz (s := (hq i).toFinset) (l := fun x => |q i x|) (F := Y i) fun φ φ' => by
      simp only [Y, add_sub_add_right_eq_sub, LogZ.fieldPairing_eq_support (hq i)]
      exact lipschitz_linearSum _ _ _ _
    exact h
  have hY (i : Fin l) (φ : Field) : Y i φ = ∑ x ∈ (hq i).toFinset, q i x * (φ x - fieldMean μ x) := by
    simp only [Y, m, LogZ.fieldPairing_eq_support (hq i), linearSum, mul_sub, sum_sub_distrib]
    rw [← sub_eq_add_neg]
  have hY' (i : Fin l) (φ : Field) : -Y i φ = ∑ x ∈ (hq i).toFinset, (-q i) x * (φ x - fieldMean μ x) := by
    rw [hY, ← sum_neg_distrib]
    exact sum_congr rfl fun x _ => by rw [Pi.neg_apply, neg_mul]
  have hInt (i : Fin l) : Integrable (fun φ => Real.exp (Y i φ)) μ := by
    have h := ((isLocal_exp_linearSum (hq i).toFinset (q i)).integrable hμ).mul_const (Real.exp (m i))
    refine h.congr (ae_of_all _ fun φ => ?_)
    simp only [Y, LogZ.fieldPairing_eq_support (hq i), Real.exp_add]
  have hInt' (i : Fin l) : Integrable (fun φ => Real.exp (-Y i φ)) μ := by
    have h := ((isLocal_exp_linearSum (hq i).toFinset (-q i)).integrable hμ).mul_const (Real.exp (-m i))
    refine h.congr (ae_of_all _ fun φ => ?_)
    simp only [Y, LogZ.fieldPairing_eq_support (hq i), neg_add, Real.exp_add, linearSum, Pi.neg_apply, neg_mul, sum_neg_distrib]
  have hE (i : Fin l) : ∫ φ, Real.exp (Y i φ) ∂μ ≤ Real.exp (A / 2) := by
    simp only [hY]
    exact (hsub (hq i).toFinset (q i)).trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (hA i _) zero_le_two))
  have hE' (i : Fin l) : ∫ φ, Real.exp (-Y i φ) ∂μ ≤ Real.exp (A / 2) := by
    simp only [hY']
    refine (hsub (hq i).toFinset (-q i)).trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ zero_le_two))
    have h := hA i (hq i).toFinset
    simpa only [absQuadratic, Pi.neg_apply, abs_neg] using h
  have hmom (Q : Finset (Fin l)) (hQ : Q.Nonempty) : |∫ φ, ∏ i ∈ Q, Y i φ ∂μ| ≤ M := by
    have hI (i : Fin l) : Integrable (fun φ => Real.exp (Y i φ) + Real.exp (-Y i φ)) μ := (hInt i).add (hInt' i)
    calc _ ≤ ∫ φ, |∏ i ∈ Q, Y i φ| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ φ, l.factorial * ∑ i, (Real.exp (Y i φ) + Real.exp (-Y i φ)) ∂μ :=
          integral_mono ((isLocal_prod Q hLoc).integrable hμ).abs ((integrable_finsetSum _ fun i _ => hI i).const_mul _) fun φ => abs_prod_le _ hQ
      _ = l.factorial * ∑ i, ∫ φ, (Real.exp (Y i φ) + Real.exp (-Y i φ)) ∂μ := by rw [integral_const_mul, integral_finsetSum _ fun i _ => hI i]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
          rw [integral_add (hInt i) (hInt' i)]
          exact add_le_add (hE i) (hE' i)
  have hshift : logZDeriv μ q = jointCumulant μ Y :=
    (jointCumulantShift Field μ (Fin l) (fun i => fieldPairing (q i)) m (by simpa using hl) fun Q =>
      (isLocal_prod Q fun i => LogZ.isLocal_fieldPairing (hq i)).integrable hμ).symm
  rw [hshift, jointCumulant]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun π _ => ?_)
  rw [abs_mul, abs_mul, abs_neg_one_pow, one_mul, Nat.abs_cast, abs_prod]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun Q hQ => hmom Q (π.nonempty_of_mem_parts hQ)) (Nat.cast_nonneg _)

end Phi44Eps.Proofs.Derivatives
