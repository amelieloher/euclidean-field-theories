module

public import SigmaModel.Proofs.Exp.IntegralBase.Moments
public import SigmaModel.Proofs.Exp.IntegralBase.Pattern

/-! Absorption of the compulsory and failure costs, SelectionIntegralBase L1566–L1578. -/

public section

namespace SigmaModel.IntegralBase

open Classical in
theorem rare_product {G G' : Type} (C : Finset (StepLabel G G')) (a : ℝ) :
    (∏ l ∈ C, if l.IsMark ∨ isFailure l then Real.exp a else 1) =
      Real.exp (a * ((C.filter StepLabel.IsMark).card + (failures C).card : ℝ)) := by
  classical
  have he : (C.filter fun l => l.IsMark ∨ isFailure l) =
      C.filter StepLabel.IsMark ∪ failures C := by
    ext l
    simp [failures,and_or_left]
  have hd : Disjoint (C.filter StepLabel.IsMark) (failures C) := by
    rw [Finset.disjoint_left]
    intro l hl hr
    have h₁ := (Finset.mem_filter.mp hl).2
    have h₂ := (Finset.mem_filter.mp hr).2
    cases l <;> simp_all [isFailure,StepLabel.IsMark]
  rw [Finset.prod_ite,Finset.prod_const_one,mul_one,Finset.prod_const,← Real.exp_nat_mul]
  rw [he,Finset.card_union_of_disjoint hd]
  push_cast
  ring_nf

open Classical in
theorem label_product_absorb {G G' : Type} (C : Finset (StepLabel G G'))
    (C₀ K p : ℝ) (hC : 0 ≤ C₀) (hK : 1 ≤ K) (hCK : C₀ ≤ K)
    (w : TermKind → G' → Finset G' → ℝ) (hw : ∀ κ o P, 0 ≤ w κ o P)
    (N : Finset G → Finset (EdgeOf G) → ℝ) (hN : ∀ P J, 0 ≤ N P J) :
    Real.exp (-p^2/K * ((C.filter StepLabel.IsMark).card + (failures C).card : ℝ)) *
      ∏ l ∈ C, bareEnvelope C₀ w N l ≤ ∏ l ∈ C, labelBound K p w N l := by
  classical
  rw [← rare_product,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro l hl
    apply mul_nonneg _ (bareEnvelope_nonneg hC hw hN l)
    split <;> positivity
  · intro l hl
    cases l <;> simp [labelBound,bareEnvelope,StepLabel.IsMark,isFailure]
    · exact le_mul_of_one_le_left (hN ..) hK
    · exact mul_le_mul_of_nonneg_right hCK (pow_nonneg (hw ..) _)

theorem draw_decay {d bcount marks : ℕ} {p K K' : ℝ}
    (hK : 1 ≤ K) (hK' : 2*K ≤ K')
    (hc : (d : ℝ) * (bcount+1) ≤ p^2/(2*K) * marks) :
    ((bcount+1 : ℕ) : ℝ)^d * Real.exp (-p^2/K * marks) ≤
      Real.exp (-p^2/K' * marks) := by
  have hp : 0 ≤ p^2 := sq_nonneg _
  have hKpos : 0 < K := by linarith
  have hK'pos : 0 < K' := by linarith
  have he : ((bcount+1 : ℕ) : ℝ)^d ≤ Real.exp ((d : ℝ)*(bcount+1)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by
      push_cast
      exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hden : p^2/K' ≤ p^2/(2*K) := div_le_div_of_nonneg_left hp (by positivity) hK'
  have hsum : p^2/(2*K) + p^2/(2*K) = p^2/K := by
    field_simp
    ring
  rw [neg_div,neg_div]
  calc
    _ ≤ p^2/(2*K) * marks + -(p^2/K) * marks := add_le_add hc le_rfl
    _ = -(p^2/(2*K)) * marks := by rw [← hsum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (neg_le_neg hden) (by positivity)

end SigmaModel.IntegralBase


