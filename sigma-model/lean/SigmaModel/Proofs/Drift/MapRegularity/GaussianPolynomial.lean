module

public import SigmaModel.Proofs.Bg.Gauss2.Wick.Wick
import SigmaModel.Proofs.Bg.Gauss2.Wick.Step
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Gaussian polynomial evaluation for `DriftMapRegularity`

Wick's formula in L2262 and L2300 expresses moments as polynomials
in the covariance entries and the remaining parameters.
-/

public section

open Finset MeasureTheory MvPolynomial

namespace SigmaModel.DriftMapRegularity

noncomputable section

private theorem monomialMomentPolynomial {κ : Type*} [Fintype κ] [DecidableEq κ]
    {m : ℕ} (a : Fin m → κ) :
    ∃ q : MvPolynomial (κ × κ) ℝ, ∀ (S : Matrix κ κ ℝ), S.PosSemidef →
      (∫ z, ∏ i, z (a i) ∂Bg.gaussianCoords 0 S) = q.eval (fun ij => S ij.1 ij.2) := by
  classical
  let pol (b : Finset (Fin m)) : MvPolynomial (κ × κ) ℝ :=
    if hb : b.Nonempty then X (a (b.min' hb), a (b.max' hb)) else 1
  refine ⟨∑ π ∈ (univ : Finset (Finpartition (univ : Finset (Fin m)))).filter Bg.IsPairing,
    ∏ b ∈ π.parts, pol b, ?_⟩
  intro S hS
  rw [(Bg.Wick.proof S hS m a).2.1]
  simp only [eval_sum, map_prod]
  refine sum_congr rfl fun π _ => prod_congr rfl fun b _ => ?_
  by_cases hb : b.Nonempty <;> simp [pol, hb]

private theorem listMomentPolynomial {κ : Type*} [Fintype κ] [DecidableEq κ] (l : List κ) :
    ∃ q : MvPolynomial (κ × κ) ℝ, ∀ (S : Matrix κ κ ℝ), S.PosSemidef →
      (∫ z, (l.map z).prod ∂Bg.gaussianCoords 0 S) = q.eval (fun ij => S ij.1 ij.2) := by
  obtain ⟨q, hq⟩ := monomialMomentPolynomial l.get
  use q
  intro S hS
  refine (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)).trans (hq S hS)
  rw [← List.prod_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]

private theorem integrable_eval_list {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : MvPolynomial (ι ⊕ κ) ℝ) (l : List κ) (b : ι → ℝ) (S : Matrix κ κ ℝ) :
    Integrable (fun z => p.eval (Sum.elim b z) * (l.map z).prod) (Bg.gaussianCoords 0 S) := by
  let e : (ι ⊕ κ) → MvPolynomial κ ℝ := Sum.elim (C ∘ b) X
  have h (z : κ → ℝ) : (eval z).comp (eval₂Hom C e) = eval (Sum.elim b z) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · rintro (i | i) <;> simp [e]
  have he (z : κ → ℝ) :
      (eval₂Hom C e p * (l.map X).prod).eval z = p.eval (Sum.elim b z) * (l.map z).prod := by
    rw [eval_mul]
    congr 1
    · exact DFunLike.congr_fun (h z) p
    · rw [map_list_prod, List.map_map]
      simp only [Function.comp_def, eval_X]
  exact (Bg.WickStep.integrableEval S (eval₂Hom C e p * (l.map X).prod)).congr
    (Filter.Eventually.of_forall he)

/-- Integrating any polynomial in parameters and centered Gaussian coordinates gives a
polynomial in the parameters and covariance matrix. -/
theorem gaussian_integral_polynomial {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : MvPolynomial (ι ⊕ κ) ℝ) :
    ∃ q : MvPolynomial (ι ⊕ (κ × κ)) ℝ, ∀ (b : ι → ℝ) (S : Matrix κ κ ℝ), S.PosSemidef →
      (∫ z, p.eval (Sum.elim b z) ∂Bg.gaussianCoords 0 S) =
        q.eval (Sum.elim b fun ij => S ij.1 ij.2) := by
  have h : ∀ (l : List κ), ∃ q : MvPolynomial (ι ⊕ (κ × κ)) ℝ,
      ∀ (b : ι → ℝ) (S : Matrix κ κ ℝ), S.PosSemidef →
      (∫ z, p.eval (Sum.elim b z) * (l.map z).prod ∂Bg.gaussianCoords 0 S) =
        q.eval (Sum.elim b fun ij => S ij.1 ij.2) := by
    induction p using MvPolynomial.induction_on with
    | C r =>
      intro l
      obtain ⟨q, hq⟩ := listMomentPolynomial l
      refine ⟨C r * rename Sum.inr q, fun b S hS => ?_⟩
      simp only [eval_C, integral_const_mul, hq S hS, eval_mul, eval_rename,
        Function.comp_def, Sum.elim_inr]
    | add p₁ p₂ ih₁ ih₂ =>
      intro l
      obtain ⟨q₁, hq₁⟩ := ih₁ l
      obtain ⟨q₂, hq₂⟩ := ih₂ l
      refine ⟨q₁ + q₂, fun b S hS => ?_⟩
      simp only [eval_add, add_mul]
      rw [integral_add (integrable_eval_list p₁ l b S) (integrable_eval_list p₂ l b S),
        hq₁ b S hS, hq₂ b S hS]
    | mul_X p i ih =>
      rcases i with i | i
      · intro l
        obtain ⟨q, hq⟩ := ih l
        refine ⟨C 1 * X (Sum.inl i) * q, fun b S hS => ?_⟩
        simp only [eval_mul, eval_X, Sum.elim_inl, eval_C, one_mul]
        simp_rw [show ∀ x y z : ℝ, x * y * z = y * (x * z) by intros; ring]
        rw [integral_const_mul, hq b S hS]
      · intro l
        obtain ⟨q, hq⟩ := ih (i :: l)
        refine ⟨q, fun b S hS => ?_⟩
        simpa only [eval_mul, eval_X, Sum.elim_inr, List.map_cons, List.prod_cons, mul_assoc]
          using hq b S hS
  simpa using h []

end

end SigmaModel.DriftMapRegularity
