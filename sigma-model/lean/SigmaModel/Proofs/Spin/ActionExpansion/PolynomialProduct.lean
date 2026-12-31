module

public import SigmaModel.Proofs.Spin.ActionExpansion.PolynomialTerms
public import SigmaModel.Proofs.Spin.ActionExpansion.LocalExpansion
public import SigmaModel.Proofs.Spin.ActionExpansion.Error

/-!
# Bounds for higher-order polynomial terms in SpinActionExpansion

For the order-two terms at L3260 and L3477, each relative scalar product
is of order one in the Gram matrix and their product controls the remainder.
-/

public section

namespace SigmaModel.SpinActionExpansion

noncomputable section

variable {J E : Type} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gramPolynomial_product_bound (h : ℕ) (hh : 0 < h) (M : ℝ) (hM : 1 ≤ M) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (L : (J → ℝ) →L[ℝ] (PolyLeg h → E)), ‖L‖ ≤ M →
      ∀ (s R : ℝ), 0 < s → 1 ≤ R → s * (M ^ 2 * R) ^ 2 < δ →
        ∀ z, ‖z‖ ≤ R →
          ErrorLe (fun y => gramPolynomial h (s • localGram (L y))) z (C * (s * R ^ 2) ^ h) := by
  let F (j : Fin h) := gramRelative (.inl () : PolyLeg h) (.inr (j, 0)) (.inr (j, 1))
  have hF (j : Fin h) : AnalyticAt ℝ (F j) 0 := gramRelative_analyticAt _ _ _
  have hF₀ (j : Fin h) : F j 0 = 0 := gramRelative_zero _ _ _
  choose d c hd hc H using fun j : Fin h => local_vanishing (J := J) (E := E) (hF j) (hF₀ j) M hM
  let _ : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  let δ := Finset.univ.inf' Finset.univ_nonempty d
  let C := ∏ j, c j
  refine ⟨δ, C, (Finset.lt_inf'_iff _).2 (fun j _ => hd j),
    Finset.prod_pos fun j _ => hc j, ?_⟩
  intro L hL s R hs hR hsmall z hz
  have he (j : Fin h) : ErrorLe (fun y => F j (s • localGram (L y))) z (c j * s * R ^ 2) :=
    H j L hL s R hs hR (hsmall.trans_le (Finset.inf'_le _ (Finset.mem_univ j))) z hz
  have hprod := ErrorLe.prod Finset.univ (fun j _ => he j)
  have hscale : (∏ j, c j * s * R ^ 2) = C * (s * R ^ 2) ^ h := by
    simp only [mul_assoc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, C, mul_pow]
  rw [hscale] at hprod
  exact hprod

end

end SigmaModel.SpinActionExpansion
