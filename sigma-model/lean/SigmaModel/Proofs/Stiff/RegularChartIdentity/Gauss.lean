module

public import SigmaModel.Proofs.Bg.Gauss2.Wick.Step
public import SigmaModel.Defs.Stiff.Expansion

/-!
# Second order Gaussian terms under a formal change of variables (P2:L2731–2735)

Nothing here depends on the model. Let `μ` be the Gaussian with covariance `S = A⁻¹`. Two
actions which are related, through order two, by a change `y ↦ y + t φ(y) + t² ψ(y)` of
variables with its Jacobian, have the same `gaussianTerms`. The proof is integration by parts
for polynomials.
-/

@[expose] public section

open MeasureTheory MvPolynomial
open scoped Matrix

namespace SigmaModel.RegularChartIdentity

noncomputable section

variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [Fintype κ] in
/-- Partial derivatives of a polynomial commute. -/
theorem pderiv_comm' (i j : κ) (p : MvPolynomial κ ℝ) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  have h1 (i k : κ) : pderiv i (pderiv k (X k : MvPolynomial κ ℝ)) = 0 := by
    rw [pderiv_X_self, pderiv_one]
  have h2 (i j k : κ) : pderiv i (pderiv j (X k : MvPolynomial κ ℝ)) = 0 := by
    rw [pderiv_X, Pi.single_apply]
    split_ifs
    · rw [pderiv_one]
    · rw [map_zero]
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [pderiv_mul, map_add, h2, mul_zero, add_zero, hp]
    ring

/-- The linear form `(A z)_c`. -/
def linForm (A : Matrix κ κ ℝ) (c : κ) : MvPolynomial κ ℝ := ∑ k, C (A c k) * X k

/-- The adjoint of the gradient with respect to the Gaussian, on a vector field. -/
def adjoint (A : Matrix κ κ ℝ) (φ : κ → MvPolynomial κ ℝ) : MvPolynomial κ ℝ :=
  ∑ c, (linForm A c * φ c - pderiv c (φ c))

omit [DecidableEq κ] in
theorem eval_linForm (A : Matrix κ κ ℝ) (c : κ) (z : κ → ℝ) :
    eval z (linForm A c) = ∑ k, A c k * z k := by
  simp [linForm]

theorem pderiv_linForm (A : Matrix κ κ ℝ) (c i : κ) : pderiv i (linForm A c) = C (A c i) := by
  unfold linForm
  rw [map_sum]
  have h (k : κ) : pderiv i (C (A c k) * X k) = if k = i then C (A c i) else 0 := by
    rw [pderiv_C_mul, pderiv_X, Pi.single_apply]
    split_ifs with hk
    · rw [hk, mul_one]
    · rw [mul_zero]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem pderiv_adjoint (A : Matrix κ κ ℝ) (φ : κ → MvPolynomial κ ℝ) (i : κ) :
    pderiv i (adjoint A φ) =
      (∑ c, C (A c i) * φ c) + adjoint A (fun c => pderiv i (φ c)) := by
  unfold adjoint
  rw [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_sub, pderiv_mul, pderiv_linForm, pderiv_comm' i c]
  ring

section Expectation

variable {A S : Matrix κ κ ℝ} (hS : S.PosSemidef) (hAS : A * S = 1)

theorem isProbability_gaussianCoords (S : Matrix κ κ ℝ) :
    IsProbabilityMeasure (Bg.gaussianCoords 0 S) := by
  unfold Bg.gaussianCoords
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

include hS in
/-- Polynomials are integrable. -/
theorem integrable_eval (p : MvPolynomial κ ℝ) :
    Integrable (fun z => eval z p) (Bg.gaussianCoords 0 S) := by
  have := isProbability_gaussianCoords S
  cases isEmpty_or_nonempty κ with
  | inl _ =>
    have h : (fun z : κ → ℝ => eval z p) = fun _ => eval 0 p :=
      funext fun z => by rw [Subsingleton.elim z 0]
    rw [h]
    exact integrable_const _
  | inr h => exact (Bg.WickStep.proof S h.some p hS).1

/-- The Gaussian expectation of a polynomial. -/
def expect (hS : S.PosSemidef) : MvPolynomial κ ℝ →ₗ[ℝ] ℝ where
  toFun p := ∫ z, eval z p ∂Bg.gaussianCoords 0 S
  map_add' p q := by
    simp only [map_add]
    exact integral_add (integrable_eval hS p) (integrable_eval hS q)
  map_smul' r p := by
    simp only [smul_eval, RingHom.id_apply, smul_eq_mul]
    exact integral_const_mul r _

theorem expect_apply (p : MvPolynomial κ ℝ) :
    expect hS p = ∫ z, eval z p ∂Bg.gaussianCoords 0 S := rfl

theorem expect_C (r : ℝ) : expect hS (C r) = r := by
  have := isProbability_gaussianCoords S
  simp [expect_apply]

theorem expect_C_mul (r : ℝ) (p : MvPolynomial κ ℝ) :
    expect hS (C r * p) = r * expect hS p := by
  rw [C_mul', map_smul, smul_eq_mul]

include hAS

/-- Gaussian integration by parts. -/
theorem expect_linForm_mul (c : κ) (p : MvPolynomial κ ℝ) :
    expect hS (linForm A c * p) = expect hS (pderiv c p) := by
  have h (k : κ) : expect hS (X k * p) = ∑ j, S k j * expect hS (pderiv j p) := by
    rw [expect_apply]
    simp only [map_mul, eval_X]
    exact (Bg.WickStep.proof S k p hS).2
  unfold linForm
  rw [Finset.sum_mul, map_sum]
  simp only [mul_assoc, expect_C_mul, h, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 (j : κ) : ∑ k, A c k * (S k j * expect hS (pderiv j p)) =
      (1 : Matrix κ κ ℝ) c j * expect hS (pderiv j p) := by
    rw [← hAS, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
  simp only [h1, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- The adjoint of the gradient against a polynomial. -/
theorem expect_mul_adjoint (f : MvPolynomial κ ℝ) (φ : κ → MvPolynomial κ ℝ) :
    expect hS (f * adjoint A φ) = ∑ c, expect hS (pderiv c f * φ c) := by
  unfold adjoint
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h : f * (linForm A c * φ c - pderiv c (φ c)) =
      linForm A c * (f * φ c) - f * pderiv c (φ c) := by ring
  rw [h, map_sub, expect_linForm_mul hS hAS, pderiv_mul, map_add]
  ring

theorem expect_adjoint (φ : κ → MvPolynomial κ ℝ) : expect hS (adjoint A φ) = 0 := by
  have h := expect_mul_adjoint hS hAS 1 φ
  simpa only [one_mul, pderiv_one, zero_mul, map_zero, Finset.sum_const_zero] using h

/-- The second moment of the adjoint. -/
theorem expect_adjoint_sq (φ : κ → MvPolynomial κ ℝ) :
    expect hS (adjoint A φ * adjoint A φ) =
      ∑ i, ∑ c, expect hS (C (A c i) * φ c * φ i + pderiv c (φ i) * pderiv i (φ c)) := by
  rw [expect_mul_adjoint hS hAS]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_adjoint, add_mul, map_add, mul_comm (adjoint A _), expect_mul_adjoint hS hAS,
    Finset.sum_mul, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => (map_add _ _ _).symm

/-- The identity of the two second order expansions. The hypotheses are the relations of the
actions at orders one and two. -/
theorem expect_change (S₂ S₄ T₂ T₄ : MvPolynomial κ ℝ) (φ ψ : κ → MvPolynomial κ ℝ)
    (h2 : S₂ = T₂ + adjoint A φ)
    (h4 : S₄ = T₄ + (∑ c, pderiv c T₂ * φ c) + adjoint A ψ +
      C (1 / 2) * ∑ i, ∑ c, (C (A c i) * φ c * φ i + pderiv c (φ i) * pderiv i (φ c))) :
    expect hS S₂ = expect hS T₂ ∧
      expect hS S₄ - expect hS ((S₂ - C (expect hS S₂)) ^ 2) / 2 =
        expect hS T₄ - expect hS ((T₂ - C (expect hS T₂)) ^ 2) / 2 := by
  have h1 : expect hS S₂ = expect hS T₂ := by
    rw [h2, map_add, expect_adjoint hS hAS, add_zero]
  have hvar (f : MvPolynomial κ ℝ) : expect hS ((f - C (expect hS f)) ^ 2) =
      expect hS (f * f) - expect hS f ^ 2 := by
    have h : (f - C (expect hS f)) ^ 2 =
        f * f - C (2 * expect hS f) * f + C (expect hS f ^ 2) := by
      simp only [map_mul, map_pow, map_ofNat]
      ring
    rw [h, map_add, map_sub, expect_C_mul, expect_C]
    ring
  refine ⟨h1, ?_⟩
  have hsq : expect hS (S₂ * S₂) = expect hS (T₂ * T₂) +
      2 * (∑ c, expect hS (pderiv c T₂ * φ c)) +
      expect hS (adjoint A φ * adjoint A φ) := by
    have h : S₂ * S₂ = T₂ * T₂ + C 2 * (T₂ * adjoint A φ) + adjoint A φ * adjoint A φ := by
      rw [h2, map_ofNat]
      ring
    rw [h, map_add, map_add, expect_C_mul, expect_mul_adjoint hS hAS]
  have h4' : expect hS S₄ = expect hS T₄ + (∑ c, expect hS (pderiv c T₂ * φ c)) +
      expect hS (adjoint A φ * adjoint A φ) / 2 := by
    rw [h4, map_add, map_add, map_add, expect_adjoint hS hAS, expect_C_mul,
      expect_adjoint_sq hS hAS, map_sum, map_sum]
    simp only [map_sum (expect hS)]
    ring
  rw [hvar, hvar, h1, hsq, h4']
  ring

end Expectation

/-- `gaussianTerms` of two pairs of polynomial actions related by a change of variables. -/
theorem gaussianTerms_change {A S : Matrix κ κ ℝ} (hS : S.PosSemidef) (hAS : A * S = 1)
    (S₂ S₄ T₂ T₄ : MvPolynomial κ ℝ) (φ ψ : κ → MvPolynomial κ ℝ)
    (h2 : S₂ = T₂ + adjoint A φ)
    (h4 : S₄ = T₄ + (∑ c, pderiv c T₂ * φ c) + adjoint A ψ +
      C (1 / 2) * ∑ i, ∑ c, (C (A c i) * φ c * φ i + pderiv c (φ i) * pderiv i (φ c)))
    (F G : (κ → ℝ) → ℝ × ℝ) (hF : ∀ z, F z = (eval z S₂, eval z S₄))
    (hG : ∀ z, G z = (eval z T₂, eval z T₄)) :
    Stiff.gaussianTerms S F = Stiff.gaussianTerms S G := by
  have h := expect_change hS hAS S₂ S₄ T₂ T₄ φ ψ h2 h4
  have hterms (F : (κ → ℝ) → ℝ × ℝ) (P₂ P₄ : MvPolynomial κ ℝ)
      (hF : ∀ z, F z = (eval z P₂, eval z P₄)) :
      Stiff.gaussianTerms S F = (expect hS P₂,
        expect hS P₄ - expect hS ((P₂ - C (expect hS P₂)) ^ 2) / 2) := by
    unfold Stiff.gaussianTerms
    simp only [hF, expect_apply, map_pow, map_sub, eval_C]
  rw [hterms F S₂ S₄ hF, hterms G T₂ T₄ hG]
  exact Prod.ext h.1 h.2

end

end SigmaModel.RegularChartIdentity
