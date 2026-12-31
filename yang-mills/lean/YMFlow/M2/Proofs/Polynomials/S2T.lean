module

public import YMFlow.M2.Proofs.Polynomials.S2Int
public import YMFlow.M2.Proofs.Polynomials.S2Decay

/-!
# Polynomials, helper (Step 2): the `L²` norms of the sizes of the derivatives of `𝓡`

At the argument of `f^ϑ` (the law `N(A_ϑ, (1-ϑ²)Γ)`, `S2Scale`): each `L²` norm is a term of the sum of
l.gaussaverage (`L2c_le_of_sum`, the weight `(1 + diam)^D ≥ 1`), and it is at most a pointwise bound of the size
(`L2c_le_of_pointwise`), such as the decay of (e.everyfield) (`cdm_le_decay`).
-/

@[expose] public section
noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open YMFlow MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {N : ℕ} {Lc Lf : ℕ+}

/-- **An `L²` norm from the sum of l.gaussaverage.** -/
theorem L2c_le_of_sum {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} (hΓ : CovPSDT N Γ)
    (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1)
    (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) {j : ℕ} {R : Field (Torus Lf) (Lie N) → ℝ}
    (hR : ContDiff ℝ (j + 1) R) {D' : ℝ} (hD' : 0 ≤ D') (e₁ : Link (Torus Lf)) (es : Fin j → Link (Torus Lf))
    {τ : ℝ≥0∞}
    (h : ∑ es' : Fin j → Link (Torus Lf),
      ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es' : Fin (j + 1) → Link (Torus Lf)) : ℝ)) ^ D') *
        (∫⁻ x, coordDerivMax (fun Xs => dirDeriv R (shiftT J ϑ A B + fieldOfCoord x)
          (Fin.cons e₁ es' : Fin (j + 1) → Link (Torus Lf)) Xs) ^ (2 : ℝ)
          ∂(multivariateGaussian 0 ((1 - ϑ ^ 2) • covMatT (N := N) Γ))) ^ ((1 : ℝ) / 2) ≤ τ) :
    L2c Γ J ϑ A B R (Fin.cons e₁ es : Fin (j + 1) → Link (Torus Lf)) ≤ τ := by
  have hm : Measurable fun Y => cdm R Y (Fin.cons e₁ es : Fin (j + 1) → Link (Torus Lf)) ^ (2 : ℝ) :=
    (measurable_cdm hR _).pow_const _
  unfold L2c
  rw [lintegral_thetaArg J hϑ A B hΓ hm]
  refine le_trans ?_ ((Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ es)).trans h)
  refine le_mul_of_one_le_left zero_le ?_
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal (Real.one_le_rpow ?_ hD')
  linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link (Torus Lf)) : ℝ))]

/-- **An `L²` norm from a pointwise bound.** -/
theorem L2c_le_of_pointwise (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (ϑ : ℝ) (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) {j : ℕ}
    (R : Field (Torus Lf) (Lie N) → ℝ) (es : Fin j → Link (Torus Lf)) {X : ℝ≥0∞} (h : ∀ Y, cdm R Y es ≤ X) :
    L2c Γ J ϑ A B R es ≤ X := by
  unfold L2c
  have h1 : ∫⁻ x, cdm R (thetaArg J ϑ A B (fieldOfCoord x)) es ^ (2 : ℝ)
      ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) ≤ X ^ (2 : ℝ) := by
    refine (lintegral_mono fun x => ENNReal.rpow_le_rpow (h _) (by norm_num)).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans (le_of_eq ?_)
  rw [← ENNReal.rpow_mul]
  norm_num

/-- **The decay of the derivatives of `𝓡`** (e.everyfield) as a bound of their sizes. -/
theorem cdm_le_decay {ε : ℝ} {K : Construction N ε} (hR : M2.Remainder.Stmt N ε K) {q : ℕ} {c' : ℝ}
    {Cj' : ℕ → ℝ} {c C : ℝ} (F : Flow K) (m : ℕ) (hm : F.Def m) (W : Fin (q + 1) → LocalAction N c' Cj')
    (hEF : EveryFieldFam c C (F.βs m) (F.remTerm m hm q W)) {j' : ℕ} (hj : j' < 6)
    (es : Fin (j' + 1) → Link (Torus (F.side m))) (k : Fin j') (Y : Field (Torus (F.side m)) (Lie N)) :
    cdm (remainderR F m hm W) Y es ≤ ENNReal.ofReal (max (C * F.βs m ^ C *
      Real.exp (-(c * (ldist (es 0) (es k.succ) : ℝ)) / (1 + Real.log (F.βs m) ^ 2))) 0) := by
  unfold cdm coordDerivMax
  refine iSup_le fun as => ?_
  have h := abs_dirDeriv_remainderR_decay hR F m hm W hEF Y hj es (fun i => lieBasis N (as i))
    (fun i => ((lieBasis N).orthonormal.1 (as i)).le) k
  have e : ((‖dirDeriv (remainderR F m hm W) Y es (fun i => lieBasis N (as i))‖₊ : ℝ≥0∞)) =
      ENNReal.ofReal |dirDeriv (remainderR F m hm W) Y es (fun i => lieBasis N (as i))| := by
    rw [← Real.enorm_eq_ofReal_abs]; rfl
  exact e.trans_le (ENNReal.ofReal_le_ofReal h)

end YMFlow.M2.Proofs.Polynomials
