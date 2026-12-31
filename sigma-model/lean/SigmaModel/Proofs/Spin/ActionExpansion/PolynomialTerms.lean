module

public import SigmaModel.Proofs.Spin.ActionExpansion.Gram
public import SigmaModel.Proofs.Spin.ActionExpansion.ChartTerms
import Mathlib.Analysis.Analytic.Constructions

/-!
# Compensated polynomial terms for SpinActionExpansion

L3254–L3260 and L3477 use relative projections at each anchor. An order-one
term with two relative pairs has vanishing constant and linear Gram terms.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace SigmaModel.SpinActionExpansion

noncomputable section

abbrev PolyLeg (h : ℕ) := Unit ⊕ (Fin h × Fin 2)

/-- One product of relative Gram entries, with one common anchor. -/
def gramPolynomial (h : ℕ) (G : PolyLeg h × PolyLeg h → ℝ) : ℝ :=
  ∏ j : Fin h, gramRelative (.inl ()) (.inr (j, 0)) (.inr (j, 1)) G

theorem gramPolynomial_analyticAt (h : ℕ) : AnalyticAt ℝ (gramPolynomial h) 0 := by
  exact Finset.analyticAt_fun_prod _ fun j _ => gramRelative_analyticAt _ _ _

theorem gramPolynomial_one (G : PolyLeg 1 × PolyLeg 1 → ℝ) :
    gramPolynomial 1 G = gramRelative (.inl ()) (.inr (0, 0)) (.inr (0, 1)) G := by
  simp [gramPolynomial]

theorem gramPolynomial_two_zero : gramPolynomial 2 0 = 0 := by
  simp [gramPolynomial, gramRelative_zero]

theorem gramPolynomial_two_fderiv_zero : fderiv ℝ (gramPolynomial 2) 0 = 0 := by
  have hd := (gramRelative_hasFDerivAt (.inl () : PolyLeg 2) (.inr ((0 : Fin 2), 0))
    (.inr (0, 1))).mul (gramRelative_hasFDerivAt (.inl () : PolyLeg 2)
      (.inr ((1 : Fin 2), 0)) (.inr (1, 1)))
  have h := hd.fderiv
  rw [gramRelative_zero, gramRelative_zero, zero_smul, zero_smul, add_zero] at h
  have he : gramPolynomial 2 = fun G => gramRelative (.inl ()) (.inr (0, 0))
      (.inr (0, 1)) G * gramRelative (.inl ()) (.inr (1, 0)) (.inr (1, 1)) G := by
    funext G
    simp [gramPolynomial, Fin.prod_univ_two]
  rw [he]
  exact h

theorem gramPolynomial_eq_relative {h n : ℕ} {e : Sph n}
    (u : PolyLeg h → Bg.SpinTangent e) (hu : ‖u (.inl ())‖ ≤ 1) :
    let q := fun j => Bg.spinGraphChart e (u j)
    gramPolynomial h (tangentGram u) =
      ∏ j : Fin h, inner ℝ
        (Bg.spinProj (q (.inl ())) (q (.inr (j, 0))))
        (Bg.spinProj (q (.inl ())) (q (.inr (j, 1)))) := by
  intro q
  unfold gramPolynomial
  refine Finset.prod_congr rfl fun j _ => ?_
  exact gramRelative_eq_graph_proj u _ _ _ hu

end

end SigmaModel.SpinActionExpansion

