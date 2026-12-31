module

public import SigmaModel.Proofs.Drift.MapRegularity.GaussianPolynomial
import SigmaModel.Proofs.Bg.Gauss2.Wick.Step
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Polynomial corrections for `DriftMapRegularity`

The two combinations in L2262 are polynomials in the covariance entries.
On a finite quotient, derivatives in the external directions preserve
smoothness in all other parameters.
-/

public section

open Finset MeasureTheory MvPolynomial

namespace SigmaModel.DriftMapRegularity

noncomputable section

private theorem centered_square {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ κ ℝ) (p : MvPolynomial κ ℝ) :
    let μ := Bg.gaussianCoords 0 S
    let a := ∫ z, p.eval z ∂μ
    (∫ z, (p.eval z - a) ^ 2 ∂μ) = (∫ z, p.eval z ^ 2 ∂μ) - a ^ 2 := by
  dsimp only
  let μ := Bg.gaussianCoords 0 S
  let a := ∫ z, p.eval z ∂μ
  have hprob := Bg.WickStep.coordsProbability (0 : κ → ℝ) S
  have h1 := Bg.WickStep.integrableEval S p
  have h2 : Integrable (fun z => p.eval z ^ 2) μ := by
    refine (Bg.WickStep.integrableEval S (p ^ 2)).congr (Filter.Eventually.of_forall ?_)
    intro z
    exact map_pow (eval z) p 2
  have he (z : κ → ℝ) : (p.eval z - a) ^ 2 =
      p.eval z ^ 2 - (2 * a) * p.eval z + a ^ 2 := by ring
  change (∫ z, (p.eval z - a) ^ 2 ∂μ) = (∫ z, p.eval z ^ 2 ∂μ) - a ^ 2
  simp only [he]
  have hmul : Integrable (fun z => (2 * a) * p.eval z) μ := h1.const_mul _
  have hsub : Integrable (fun z => p.eval z ^ 2 - (2 * a) * p.eval z) μ := h2.sub hmul
  have hconst : Integrable (fun _ : κ → ℝ => a ^ 2) μ := integrable_const _
  rw [integral_add hsub hconst, integral_sub h2 hmul, integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  change _ - 2 * a * a + a ^ 2 = _ - a ^ 2
  ring

/-- The first moment and the corrected second moment with external parameters. -/
theorem gaussian_correction_polynomials {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (p q : MvPolynomial (ι ⊕ κ) ℝ) :
    ∃ P Q : MvPolynomial (ι ⊕ (κ × κ)) ℝ,
      ∀ (b : ι → ℝ) (S : Matrix κ κ ℝ), S.PosSemidef →
        let μ := Bg.gaussianCoords 0 S
        let a := ∫ z, p.eval (Sum.elim b z) ∂μ
        (a, (∫ z, q.eval (Sum.elim b z) ∂μ) -
          (∫ z, (p.eval (Sum.elim b z) - a) ^ 2 ∂μ) / 2) =
        (P.eval (Sum.elim b fun ij => S ij.1 ij.2),
          Q.eval (Sum.elim b fun ij => S ij.1 ij.2)) := by
  obtain ⟨P, hP⟩ := gaussian_integral_polynomial p
  obtain ⟨Q, hQ⟩ := gaussian_integral_polynomial q
  obtain ⟨R, hR⟩ := gaussian_integral_polynomial (p ^ 2)
  refine ⟨P, Q - C (1 / 2) * (R - P ^ 2), fun b S hS => ?_⟩
  dsimp only
  let r : MvPolynomial κ ℝ := eval₂Hom C (Sum.elim (C ∘ b) X) p
  have hev (z : κ → ℝ) : r.eval z = p.eval (Sum.elim b z) := by
    have h : (eval z).comp (eval₂Hom C (Sum.elim (C ∘ b) X)) = eval (Sum.elim b z) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp
      · rintro (i | i) <;> simp
    exact DFunLike.congr_fun h p
  have hc := centered_square S r
  dsimp only at hc
  simp only [hev] at hc
  rw [hc]
  simp only [hP _ _ hS, hQ _ _ hS, map_sub, eval_mul, eval_C, map_pow,
    div_eq_inv_mul, mul_one]
  rw [show (∫ z, (p.eval (Sum.elim b z)) ^ 2 ∂Bg.gaussianCoords 0 S) =
      R.eval (Sum.elim b fun ij => S ij.1 ij.2) by simpa only [map_pow] using hR b S hS]

/-- A jet in one set of variables of a joint polynomial is smooth in the other variables. -/
theorem polynomial_jet_smooth {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {m : ℕ}
    (p : MvPolynomial (ι ⊕ κ) ℝ) (g : ℝ → ι → ℝ) (f : E → κ → ℝ)
    (u : ℝ) (v : E) (w : Fin m → E)
    (hg : ∀ i, ContDiffAt ℝ n (fun t => g t i) u)
    (hf : ∀ i, ContDiffAt ℝ m (fun v' => f v' i) v) :
    ContDiffAt ℝ n
      (fun t => iteratedFDeriv ℝ m (fun v' => p.eval (Sum.elim (g t) (f v'))) v w) u := by
  classical
  let A (e : (ι ⊕ κ) →₀ ℕ) (t : ℝ) := p.coeff e * ∏ i : ι, g t i ^ e (.inl i)
  let B (e : (ι ⊕ κ) →₀ ℕ) (v' : E) := ∏ i : κ, f v' i ^ e (.inr i)
  have hA (e : (ι ⊕ κ) →₀ ℕ) : ContDiffAt ℝ n (A e) u := by
    apply contDiffAt_const.mul
    exact contDiffAt_prod fun i _ => (hg i).pow _
  have hB (e : (ι ⊕ κ) →₀ ℕ) : ContDiffAt ℝ m (B e) v :=
    contDiffAt_prod fun i _ => (hf i).pow _
  have he (t : ℝ) (v' : E) : p.eval (Sum.elim (g t) (f v')) =
      ∑ e ∈ p.support, A e t * B e v' := by
    conv_lhs => rw [p.as_sum]
    simp only [eval_sum, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, A, B, mul_assoc]
  have hjet (t : ℝ) :
      iteratedFDeriv ℝ m (fun v' => p.eval (Sum.elim (g t) (f v'))) v w =
        ∑ e ∈ p.support, A e t * iteratedFDeriv ℝ m (B e) v w := by
    rw [funext (he t), iteratedFDeriv_fun_sum_apply
      (fun e _ => (contDiffAt_const (c := A e t)).mul (hB e)), _root_.sum_apply]
    apply sum_congr rfl
    intro e he
    rw [show (fun v' => A e t * B e v') = (fun v' => A e t • B e v') from rfl,
      iteratedFDeriv_const_smul_apply' (a := A e t) (hB e)]
    rfl
  rw [funext hjet]
  apply ContDiffAt.sum
  intro e _
  exact (hA e).mul contDiffAt_const

end

end SigmaModel.DriftMapRegularity

