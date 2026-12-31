module

public import SigmaModel.Statements.Step.LowMomentsAssembly
public import SigmaModel.Proofs.Tools.GramNorm.Gram

/-! LowWindowTailBound: coefficient restriction (L2050–L2060). -/

public section

namespace SigmaModel.WindowTail

open FormalBoundsEstimates

variable {X X' : Type}

open Classical in
theorem coeff_inWindow (F : Gram X X') (J : Finset (Leg X X')) (m : Monomial X X') :
    MvPowerSeries.coeff m (F.inWindow J) =
      if ∀ s ∈ m.support, ∀ a ∈ s, a ∈ J then MvPowerSeries.coeff m F else 0 := by
  classical
  rfl

theorem norm_inWindow {F : Gram X X'} {ω : Leg X X' → ℝ} {N : ℝ}
    (h : F.NormLe ω N) (J : Finset (Leg X X')) :
    (F.inWindow J).NormLe ω N := by
  classical
  refine ⟨h.1, fun S => (Finset.sum_le_sum fun m _ => ?_).trans (h.2 S)⟩
  rw [coeff_inWindow]
  split
  · exact le_rfl
  · simp only [abs_zero, zero_mul]
    apply mul_nonneg (abs_nonneg _)
    unfold Finsupp.prod
    apply Finset.prod_nonneg
    intro s hs
    apply pow_nonneg
    induction s using Sym2.inductionOn with
    | _ a b => exact mul_nonneg (h.1 a) (h.1 b)

/-- On omitted monomials the smaller weight gains the factor supplied by the window. -/
theorem norm_window_error {F : Gram X X'} {ω η : Leg X X' → ℝ} {N t : ℝ}
    (h : F.NormLe ω N) (J : Finset (Leg X X')) (hη : ∀ a, 0 ≤ η a) (ht : 0 ≤ t)
    (hgap : ∀ m : Monomial X X', (∃ s ∈ m.support, ∃ a ∈ s, a ∉ J) →
      monomialWeight η m ≤ t * monomialWeight ω m) :
    (F - F.inWindow J).NormLe η (t * N) := by
  classical
  refine ⟨hη, fun S => ?_⟩
  calc
    _ ≤ ∑ m ∈ S, t * (|MvPowerSeries.coeff m F| * monomialWeight ω m) := by
      apply Finset.sum_le_sum
      intro m _
      rw [map_sub, coeff_inWindow]
      split_ifs with hgood
      · rw [sub_self, abs_zero, zero_mul]
        exact mul_nonneg ht (mul_nonneg (abs_nonneg _) (by
          unfold monomialWeight Finsupp.prod
          apply Finset.prod_nonneg
          intro s hs
          apply pow_nonneg
          induction s using Sym2.inductionOn with
          | _ a b => exact mul_nonneg (h.1 a) (h.1 b)))
      · rw [sub_zero]
        push Not at hgood
        calc
          _ ≤ |MvPowerSeries.coeff m F| * (t * monomialWeight ω m) :=
            mul_le_mul_of_nonneg_left (hgap m hgood) (abs_nonneg _)
          _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h.2 S) ht

end SigmaModel.WindowTail
