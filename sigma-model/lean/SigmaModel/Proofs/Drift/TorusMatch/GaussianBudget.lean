module

public import SigmaModel.Proofs.Step.WindowRetained.WickMoment
import SigmaModel.Proofs.Tools.GramNorm.Evaluation
import SigmaModel.Proofs.Step.FormalBounds.GramWick
public import SigmaModel.Proofs.Step.FormalBounds.WickNorm

/-!
# Polynomial moment budget for the finite noise carrier, L2238–L2240

A single polynomial in the squared norms bounds every sampled noise
vector. Wick contraction gives a dimension-polynomial bound on any
fixed moment, allowing the spatial exponential gain to absorb the
carrier size.
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical MeasureTheory FormalBoundsEstimates StepEvaluation WindowRetained

variable {A : Type} [Fintype A] [DecidableEq A]

private noncomputable def budgetPoly (A : Type) [Fintype A] (Y : Type) :
    MvPolynomial (Sym2 (Leg A Y)) ℝ :=
  1 + ∑ a, letterPoly (.noise a) (.noise a)

omit [DecidableEq A] in
private theorem budget_eval {Y : Type} {n : ℕ} (e : Amb n) (v : Y → Amb n)
    (w : A → Amb n) :
    (budgetPoly A Y).eval (letterEval (legValue e v w)) =
      1 + ∑ a, ‖w a‖ ^ 2 := by
  unfold budgetPoly
  simp only [map_add, map_one, map_sum, letterPoly, MvPolynomial.eval_X,
    letterEval, Sym2.lift_mk, legValue, real_inner_self_eq_norm_sq]

omit [DecidableEq A] in
private theorem budget_norm (Y : Type) :
    Gram.NormLe (budgetPoly A Y : Gram A Y) (fun _ => 1)
      (1 + Fintype.card A) := by
  have h (a : A) : (letter (.noise a : Leg A Y) (.noise a)).NormLe (fun _ => 1) 1 := by
    simpa only [one_mul] using
      Tools.normLe_letter (ω := fun _ : Leg A Y => 1) (fun _ => zero_le_one) le_rfl
        (.noise a) (.noise a)
  have hs := normLe_sum (ω := fun _ : Leg A Y => 1) (fun _ => zero_le_one)
    Finset.univ (fun a _ => h a)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
  have hN := normLe_add (normLe_one (ω := fun _ : Leg A Y => 1) fun _ => zero_le_one) hs
  have heq : (budgetPoly A Y : Gram A Y) =
      1 + ∑ a : A, letter (.noise a) (.noise a) := by
    unfold budgetPoly letter
    exact (MvPolynomial.coeToMvPowerSeries.ringHom.map_add _ _).trans
      (by rw [map_one, map_sum]; rfl)
  rw [heq]
  exact hN

omit [DecidableEq A] in
private theorem budget_degree (Y : Type) : (budgetPoly A Y).totalDegree ≤ 1 := by
  unfold budgetPoly
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · simp
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro a _
    simp [letterPoly]

omit [DecidableEq A] in
private theorem budget_pow_norm (Y : Type) (p : ℕ) :
    Gram.NormLe (((budgetPoly A Y)^p : MvPolynomial _ ℝ) : Gram A Y) (fun _ => 1)
      ((1 + Fintype.card A : ℝ)^p) := by
  induction p with
  | zero =>
    rw [pow_zero, pow_zero, MvPolynomial.coe_one]
    exact normLe_one (fun _ => zero_le_one)
  | succ p ih =>
    simpa only [pow_succ, MvPolynomial.coe_mul] using normLe_mul ih (budget_norm (A := A) Y)

/-- All fixed moments of the quadratic noise budget admit polynomial
bounds in the number of sites of the common carrier. -/
theorem gaussian_budget_moment {n : ℕ} (e : Amb n) (he : ‖e‖ = 1)
    (C : Matrix A A ℝ) (hC : C.PosSemidef) {B : ℝ} (hB : 0 ≤ B)
    (hentry : ∀ a b, |C a b| ≤ B) (p : ℕ) :
    let μ := Bg.gaussianCoords 0 (Matrix.kronecker C (1 : Matrix (Fin n) (Fin n) ℝ))
    let b := fun z : A × Fin n → ℝ =>
      (1 + ∑ a : A, ‖(WithLp.toLp 2 (fun i => z (a,i)) : Amb n)‖^2)^p
    Integrable b μ ∧
      (∫ z, b z ∂μ) ≤ wickConstant n p B * (1 + Fintype.card A : ℝ)^p := by
  dsimp only
  let P := (budgetPoly A Unit)^p
  have hW := FormalExpectation.proof n A Unit C hC e 0 he (by simp) P
  dsimp only at hW
  have heval (w : A → Amb n) :
      P.eval (letterEval (legValue e (0 : Unit → Amb n) w)) =
        (1 + ∑ a, ‖w a‖^2)^p := by
    rw [show P = (budgetPoly A Unit)^p from rfl, map_pow, budget_eval]
  simp_rw [heval] at hW
  refine ⟨hW.1, ?_⟩
  rw [hW.2]
  have hD : LetterDegree p (P : Gram A Unit) := by
    apply LetterDegree.of_polynomial
    exact (MvPolynomial.totalDegree_pow _ _).trans
      (by simpa using Nat.mul_le_mul_left p (budget_degree (A := A) Unit))
  have hN := gramMean_bound (ω := fun _ : Leg A Unit => 1)
    (fun _ => le_rfl) hB hentry n p (budget_pow_norm (A := A) Unit p) hD
  have hval (a : Leg A Unit) : ‖legValue e (0 : Unit → Amb n) 0 a‖ ≤ 1 := by
    cases a <;> simp [legValue,he]
  have hE := Tools.normLe_eval hN.2 _ hval
  change (polyMean n (fun a b => C a b) P).eval _ ≤ _
  rw [← eval_polynomial, ← gramMean_polynomial]
  exact (le_abs_self _).trans ((Tools.abs_gramEval_le hE.1).trans hE.2)

end SigmaModel.DriftTorusMatch
