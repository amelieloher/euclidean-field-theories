module

public import YMFlow.M1.Proofs.Plaquette.Isserlis
public import YMFlow.M1.Proofs.Plaquette.Prod
public import YMFlow.Lib.Gaussian.PJ1
public import YMFlow.Lib.OneStep.OneStep04

/-!
# Plaquette, helper: the leading Gaussian terms

For a plaquette `p` with its links in `X`, `⟨t_a, Sv(T Ŷ)⟩ = Σ_s σ_s y(p_s, a)` (a linear form `L_{p,a}`),
`|Sv(T Ŷ)|² = Σ_a L_{p,a}²`, and the covariance of `L_{p,a}`, `L_{q,b}` is `δ_ab curlCov Γ p q`. Hence
`E|Sv_p|² = d c(p,p)` and `E[|Sv_p|²|Sv_q|²] = d² c(p,p) c(q,q) + 2 d c(p,q)²`, `d = card LieIdx`; with the
derivatives at the flat field, the values of `formGaussExp` of orders two and four.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Plaquette

open YMFlow MeasureTheory ProbabilityTheory

variable {N : ℕ}

theorem lead4 (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {Γ : Kern} {X : Finset (Link ℤ)}
    (hS : (Lib.Gaussian.covX (N := N) Γ X).PosSemidef) (p q : Plaq ℤ) (hp : ∀ s, p.links s ∈ X)
    (hq : ∀ s, q.links s ∈ X) :
    ∫ y, inner ℝ (Lib.OneStep.Sv (Lib.Gaussian.Tx p X (Lib.Gaussian.Yhat (N := N) X y))) (Lib.OneStep.Sv (Lib.Gaussian.Tx p X (Lib.Gaussian.Yhat (N := N) X y))) *
        inner ℝ (Lib.OneStep.Sv (Lib.Gaussian.Tx q X (Lib.Gaussian.Yhat (N := N) X y))) (Lib.OneStep.Sv (Lib.Gaussian.Tx q X (Lib.Gaussian.Yhat (N := N) X y)))
        ∂(multivariateGaussian 0 (Lib.Gaussian.covX Γ X)) =
      (Fintype.card (LieIdx N) : ℝ) ^ 2 * curlCov Γ p p * curlCov Γ q q +
        2 * (Fintype.card (LieIdx N) : ℝ) * curlCov Γ p q ^ 2 := by
  simp_rw [Lib.Gaussian.inner_Sv_self X p hp, Lib.Gaussian.inner_Sv_self X q hq, Finset.sum_mul_sum]
  have hi : ∀ a b, Integrable (fun y : EuclideanSpace ℝ (X × LieIdx N) =>
      Lib.Gaussian.lf plaqSign (Lib.Gaussian.piP X p hp a) y * Lib.Gaussian.lf plaqSign (Lib.Gaussian.piP X p hp a) y *
        (Lib.Gaussian.lf plaqSign (Lib.Gaussian.piP X q hq b) y * Lib.Gaussian.lf plaqSign (Lib.Gaussian.piP X q hq b) y))
      (multivariateGaussian 0 (Lib.Gaussian.covX Γ X)) := fun a b => by
    simp_rw [← mul_assoc]
    exact integrable_lf4 hM hS _ _ _ _ _ _ _ _
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
  have hab : ∀ a b : LieIdx N, ∫ y, Lib.Gaussian.lf plaqSign (Lib.Gaussian.piP X p hp a) y * Lib.Gaussian.lf plaqSign (Lib.Gaussian.piP X p hp a) y *
      (Lib.Gaussian.lf plaqSign (Lib.Gaussian.piP X q hq b) y * Lib.Gaussian.lf plaqSign (Lib.Gaussian.piP X q hq b) y)
      ∂(multivariateGaussian 0 (Lib.Gaussian.covX Γ X)) =
      curlCov Γ p p * curlCov Γ q q + 2 * (if a = b then curlCov Γ p q ^ 2 else 0) := by
    intro a b
    simp_rw [← mul_assoc]
    rw [integral_lf4 hM hS]
    simp only [Lib.Gaussian.bil_piP]
    by_cases h : a = b
    · simp [h]; ring
    · simp [h]
  have hs : ∀ a : LieIdx N, ∫ y, ∑ b : LieIdx N, Lib.Gaussian.lf plaqSign (Lib.Gaussian.piP X p hp a) y * Lib.Gaussian.lf plaqSign (Lib.Gaussian.piP X p hp a) y *
      (Lib.Gaussian.lf plaqSign (Lib.Gaussian.piP X q hq b) y * Lib.Gaussian.lf plaqSign (Lib.Gaussian.piP X q hq b) y)
      ∂(multivariateGaussian 0 (Lib.Gaussian.covX Γ X)) =
      ∑ b, (curlCov Γ p p * curlCov Γ q q + 2 * (if a = b then curlCov Γ p q ^ 2 else 0)) := by
    intro a
    rw [integral_finsetSum _ fun b _ => hi a b]
    exact Finset.sum_congr rfl fun b _ => hab a b
  simp_rw [hs]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

/-- The leading term of order four of a product of two plaquette functions. -/
theorem formGauss_four (hN : N ≠ 0) (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {Γ : Kern}
    {X : Finset (Link ℤ)} (hS : (Lib.Gaussian.covX (N := N) Γ X).PosSemidef)
    (hG : ∀ (l : ℕ) (es : Fin l → Link ℤ), (covMat (N := N) Γ es).PosSemidef)
    (p q : Plaq ℤ) (hp : ∀ s, p.links s ∈ X) (hq : ∀ s, q.links s ∈ X) :
    formGaussExp (derivForm (fun U => wilsonCoverTerm (N := N) p U * wilsonCoverTerm q U) X 4) 0 Γ =
      6 * ((Fintype.card (LieIdx N) : ℝ) ^ 2 * curlCov Γ p p * curlCov Γ q q +
        2 * (Fintype.card (LieIdx N) : ℝ) * curlCov Γ p q ^ 2) := by
  rw [Lib.Gaussian.formGaussExp_eq_int hM hS hG _ (Or.inr rfl), ← lead4 hM hS p q hp hq, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have h := iFD_mul_four (Lib.Gaussian.contDiff_chart_one (N := N) p X) (Lib.Gaussian.contDiff_chart_one q X)
    (chart_one_zero hN p X) (chart_one_zero hN q X) (iFD_one_zero hN p X) (iFD_one_zero hN q X)
    (Lib.Gaussian.Yhat X y)
  rw [Lib.Gaussian.iFD_two_diag, Lib.Gaussian.iFD_two_diag] at h
  dsimp only
  rw [← mul_assoc, ← h]
  rfl

end YMFlow.M1.Plaquette
