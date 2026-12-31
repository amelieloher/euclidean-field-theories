module

public import SigmaModel.Proofs.Spin.Divergence.SourceBudget
public import SigmaModel.Proofs.Spin.Divergence.GoodEvent
public import SigmaModel.Proofs.Spin.Divergence.OutputData
public import SigmaModel.Proofs.Spin.Divergence.FieldBound

/-!
# Pointwise residual estimates for a fixed output
L3358–L3371. The cutoff term vanishes on the good event, and the scalar
Neumann residual and action mismatch are controlled everywhere on the chart.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace SigmaModel.SpinDivergence

open Bg LiftFlatScore
noncomputable section

variable {L r n : ℕ} [NeZero L] {G S : Type} [Fintype G] [Fintype S]
variable {D : SpinAuxiliary L r n} {g : StepGrid} {V : Config ((spinAux L r).Grp 1) n}

theorem residual_scalar_bound (f Q h e v s Mf m δ E : ℝ)
    (hf : |f| ≤ Mf) (hQ : |Q| ≤ Mf)
    (hh : 0 ≤ h ∧ h ≤ 1) (he : |e| ≤ δ*Mf) (hv : |v| ≤ m) (hs : |s| ≤ E)
    (good : Prop) [Decidable good] (hg : good → h = 1 ∧ v = 0) :
    |(1-h)*(f-Q) + h*e + v - s| ≤
      (if good then 0 else 2*Mf+m) + δ*Mf+E := by
  have hMf : 0 ≤ Mf := (abs_nonneg _).trans hf
  have hm : 0 ≤ m := (abs_nonneg _).trans hv
  have hb : |f-Q| ≤ 2*Mf := (abs_sub _ _).trans (by linarith)
  have he' : |h*e| ≤ δ*Mf := by
    rw [abs_mul,abs_of_nonneg hh.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hh.2).trans he
  by_cases hgood : good
  · obtain ⟨rfl,rfl⟩ := hg hgood
    simp only [ite_eq_left hgood,sub_self,zero_mul,zero_add,one_mul,add_zero]
    exact (abs_sub _ _).trans (add_le_add he hs)
  · rw [ite_eq_right hgood]
    have hh' : |(1-h)*(f-Q)| ≤ 2*Mf := by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hh.2)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hh.1])).trans hb
    calc
      _ ≤ |(1-h)*(f-Q)| + |h*e| + |v| + |s| :=
        (abs_sub _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      _ ≤ _ := by linarith

theorem weight_inv_le_one {α σ d : ℝ} (hα : 0 ≤ α) (hd : 0 ≤ d) :
    (spinInverseWeight α σ d)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (weight_ge_one hα hd)

theorem weight_inv_tail {α σ d t : ℝ} (hα : 0 ≤ α) (hσ : 0 < σ)
    (ht : 0 ≤ t) (hd : t ≤ d) :
    (spinInverseWeight α σ d)⁻¹ ≤ Real.exp (-α*t/σ^6) := by
  unfold spinInverseWeight
  rw [mul_inv,← Real.exp_neg]
  have h₁ : ((1+α*d)^10)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg hα (ht.trans hd))))
  calc
    _ ≤ Real.exp (-(α*d/σ^6)) :=
      mul_le_of_le_one_left (Real.exp_pos _).le h₁
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hd hα])
        (by positivity)

theorem weighted_source_sum_le (α σ : ℝ) (hα : 0 ≤ α)
    (ι : S → (spinAux L r).Grp 0) (m : S → ℝ) (hm : ∀ y, 0 ≤ m y)
    (x : (spinAux L r).Grp 0) :
    ∑ y, (spinInverseWeight α σ (((spinAux L r).per 0).dist x (ι y)))⁻¹*m y ≤
      (Fintype.card S : ℝ)*sSup (insert 0 (Set.range m)) := by
  refine le_trans (Finset.sum_le_sum fun y _ => ?_) (source_sum_le m)
  exact mul_le_of_le_one_left (hm y) (weight_inv_le_one hα (Tools.dist_nonneg _ _ _))

theorem weighted_source_sum_tail (α σ : ℝ) (hα : 0 ≤ α) (hσ : 0 < σ)
    (ι : S → (spinAux L r).Grp 0) (m : S → ℝ) (hm : ∀ y, 0 ≤ m y)
    (x : (spinAux L r).Grp 0) (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ y, t ≤ ((spinAux L r).per 0).dist x (ι y)) :
    ∑ y, (spinInverseWeight α σ (((spinAux L r).per 0).dist x (ι y)))⁻¹*m y ≤
      Real.exp (-α*t/σ^6)*(Fintype.card S)*sSup (insert 0 (Set.range m)) := by
  calc
    _ ≤ ∑ y, Real.exp (-α*t/σ^6)*m y := Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (weight_inv_tail hα hσ ht (h y)) (hm y)
    _ = Real.exp (-α*t/σ^6)*(∑ y, m y) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (source_sum_le m) (Real.exp_pos _).le

end

end SigmaModel.SpinDivergence
