module

public import Phi44.Defs.S1011.Chains
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Products of at most four coarse growth envelopes (paper line 3523). -/

open Finset MeasureTheory Real

namespace Phi44.Proofs

variable {J X : Type*} [Fintype J] [Fintype X]

private theorem chains_prod_exp_le_sum (hJ : Fintype.card J ≤ 4) [Nonempty J] (t : J → ℝ)
    (ht : ∀ j, 0 ≤ t j) :
    ∏ j, exp (t j) ≤ ∑ j, exp (4 * t j) := by
  obtain ⟨j, hj, hjmax⟩ := (univ : Finset J).exists_max_image t univ_nonempty
  have hh : ∑ i, t i ≤ 4 * t j := by
    calc
      _ ≤ ∑ _i : J, t j := sum_le_sum hjmax
      _ = (Fintype.card J : ℝ) * t j := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) (ht j)
  rw [← Real.exp_sum]
  exact (exp_le_exp.mpr hh).trans (single_le_sum (f := fun i => exp (4 * t i)) (fun _ _ => exp_nonneg _) hj)

/-- The product of nonempty growth envelopes is dominated by a single
envelope with exponent four, with total weight bounded by the product of masses. -/
public theorem chains_coarse_product [Nonempty J] (hJ : Fintype.card J ≤ 4)
    (W : J → X → ℝ) (hW : ∀ j u, 0 ≤ W j u) :
    ∃ g : X → ℝ, (∀ u, 0 ≤ g u) ∧
      (∑ u, g u) = (Fintype.card J : ℝ) * ∏ j, ∑ u, W j u ∧
      ∀ p : X → ℝ, (∏ j, ∑ u, W j u * exp |p u|) ≤ ∑ u, g u * exp (4 * |p u|) := by
  classical
  let A (s : J → X) := ∏ j, W j (s j)
  let g (u : X) := ∑ s : J → X, A s * ∑ j, if s j = u then 1 else 0
  have hA (s : J → X) : 0 ≤ A s := prod_nonneg fun j _ => hW j _
  refine ⟨g, fun u => sum_nonneg fun s _ => mul_nonneg (hA s)
    (sum_nonneg fun i _ => by split_ifs <;> norm_num), ?_, ?_⟩
  · have hh (s : J → X) : ∑ u : X, ∑ j, (if s j = u then (1 : ℝ) else 0) = Fintype.card J := by
      rw [sum_comm]
      simp only [sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul, mul_one]
    unfold g
    rw [sum_comm]
    simp only [← mul_sum, hh]
    rw [← sum_mul, mul_comm, Fintype.prod_sum]
  · intro p
    have hh (s : J → X) :
        (∑ u : X, (∑ j, (if s j = u then (1 : ℝ) else 0)) * exp (4 * |p u|)) =
          ∑ j, exp (4 * |p (s j)|) := by
      simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
      rw [sum_comm]
      simp only [sum_ite_eq, mem_univ, ite_true]
    rw [Fintype.prod_sum]
    simp only [g, Finset.sum_mul, mul_assoc]
    conv_rhs => rw [sum_comm]
    simp only [← mul_sum]
    exact sum_le_sum fun s _ => by
      rw [prod_mul_distrib, show (∑ u : X, ∑ j, (if s j = u then (1 : ℝ) else 0) * exp (4 * |p u|)) =
        ∑ j, exp (4 * |p (s j)|) from by simpa only [Finset.sum_mul] using hh s]
      exact mul_le_mul_of_nonneg_left (chains_prod_exp_le_sum hJ
        (fun j => |p (s j)|) (fun _ => abs_nonneg _)) (hA s)

omit [Fintype X] in
/-- The exponential weight of order four is integrable under the moment
hypothesis at order eight. -/
public theorem chains_integral_exp_four {μ : Measure (X → ℝ)} {CH : ℝ} (hCH : 0 ≤ CH)
    (hM : ∀ u, (∫⁻ p, ENNReal.ofReal (exp (8 * |p u|)) ∂μ) ≤ ENNReal.ofReal CH)
    (u : X) : Integrable (fun p => exp (4 * |p u|)) μ ∧ ∫ p, exp (4 * |p u|) ∂μ ≤ CH := by
  have hh (p : X → ℝ) : exp (4 * |p u|) ≤ exp (8 * |p u|) :=
    exp_le_exp.mpr (by linarith only [abs_nonneg (p u)])
  have hE : Measurable (fun p : X → ℝ => ENNReal.ofReal (exp (4 * |p u|))) := by fun_prop
  have hl := (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (hh p)).trans (hM u)
  have hi := integrable_toReal_of_lintegral_ne_top hE.aemeasurable (hl.trans_lt ENNReal.ofReal_lt_top).ne
  simp only [ENNReal.toReal_ofReal (exp_nonneg _)] at hi
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => exp_nonneg _)] at hl
  exact (ENNReal.ofReal_le_ofReal_iff hCH).mp hl

/-- Integrating one coarse envelope costs its mass times the site moment. -/
public theorem chains_integral_coarse_weight {μ : Measure (X → ℝ)} {CH : ℝ} (hCH : 0 ≤ CH)
    (hM : ∀ u, (∫⁻ p, ENNReal.ofReal (exp (8 * |p u|)) ∂μ) ≤ ENNReal.ofReal CH)
    {w : X → ℝ} (hw : ∀ u, 0 ≤ w u) :
    Integrable (fun p => ∑ u, w u * exp (4 * |p u|)) μ ∧
      (∫ p, ∑ u, w u * exp (4 * |p u|) ∂μ) ≤ CH * ∑ u, w u := by
  have hI (u) : Integrable (fun p => w u * exp (4 * |p u|)) μ :=
    (chains_integral_exp_four hCH hM u).1.const_mul _
  refine ⟨integrable_finsetSum univ fun u _ => hI u, ?_⟩
  rw [integral_finsetSum univ (fun u _ => hI u), Finset.mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [integral_const_mul, mul_comm CH]
  exact mul_le_mul_of_nonneg_left (chains_integral_exp_four hCH hM u).2 (hw u)

end Phi44.Proofs
