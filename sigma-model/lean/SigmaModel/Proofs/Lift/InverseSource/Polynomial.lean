module

public import SigmaModel.Statements.Lift.Expansion
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Degree
public import SigmaModel.Proofs.Lift.FlatCost.PolynomialNorm

/-!
# Weighted polynomial inverse

For `LiftInverseSourceExpansion`, L4036–L4042. The flat scalar homotopy
lowers total degree by one and retains the absolute coefficient budgets.
-/

public section

open scoped Matrix
namespace SigmaModel.LiftInverseSource

/-- Apply the degree estimate simultaneously to quadratic and cubic sources. -/
theorem polynomial_inverse {K : ℝ} (hK : 1 ≤ K) :
    ∃ B : ℝ, 0 < B ∧
    ∀ {I Y : Type*} [Fintype I] [DecidableEq I] [Fintype Y]
      (P : Matrix I I ℝ) (M : Matrix I Y ℝ) (u : I → ℝ) (v : Y → ℝ)
      (f₀ f₁ : MvPolynomial (I ⊕ Y) ℝ),
      P.PosDef → (∀ i, 1 ≤ u i) → (∀ j, 1 ≤ v j) →
      (∀ j, ∑ i, u i * |P i j| ≤ K * u j) →
      (∀ i, ∑ j, |M i j| * v j ≤ K * u i) →
      f₀.totalDegree ≤ 2 → f₁.totalDegree ≤ 3 →
      ∃ q₀ q₁ : I → MvPolynomial (I ⊕ Y) ℝ,
        (∀ i, (q₀ i).totalDegree ≤ 1 ∧ (q₁ i).totalDegree ≤ 2) ∧
        (∑ i, u i * (liftPolyNorm (Sum.elim u v) (q₀ i) +
          liftPolyNorm (Sum.elim u v) (q₁ i))) ≤
          B * (liftPolyNorm (Sum.elim u v) f₀ + liftPolyNorm (Sum.elim u v) f₁) ∧
        (∀ z w i, Bg.gaussianG0 P (M *ᵥ w) (fun x => f₀.eval (Sum.elim x w)) z i =
          (q₀ i).eval (Sum.elim z w)) ∧
        ∀ z w i, Bg.gaussianG0 P (M *ᵥ w) (fun x => f₁.eval (Sum.elim x w)) z i =
          (q₁ i).eval (Sum.elim z w) := by
  obtain ⟨B, hB, h⟩ := Bg.GaussianHomotopyDegree.proof 3 K hK
  refine ⟨B, hB, ?_⟩
  intro I Y _ _ _ P M u v f₀ f₁ hP hu hv hcol hrow hd₀ hd₁
  obtain ⟨q₀, hq₀, he₀, hnorm₀⟩ := h P M u v f₀ hP hu hv hcol hrow (hd₀.trans (by decide))
  obtain ⟨q₁, hq₁, he₁, hnorm₁⟩ := h P M u v f₁ hP hu hv hcol hrow hd₁
  refine ⟨q₀, q₁, (fun i => ⟨(hq₀ i).1.trans (by omega),
    (hq₁ i).1.trans (by omega)⟩), ?_, (fun z w i => he₀ i z w),
    (fun z w i => he₁ i z w)⟩
  change (∑ i, u i * liftPolyNorm (Sum.elim u v) (q₀ i)) ≤
    B * liftPolyNorm (Sum.elim u v) f₀ at hnorm₀
  change (∑ i, u i * liftPolyNorm (Sum.elim u v) (q₁ i)) ≤
    B * liftPolyNorm (Sum.elim u v) f₁ at hnorm₁
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add hnorm₀ hnorm₁

end SigmaModel.LiftInverseSource
