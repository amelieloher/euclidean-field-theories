module

public import Phi44Eps.Statements.Foundations.FndA.GeneralSpin
import Phi44Eps.Proofs.Foundations.Ginibre.Replica
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-!
# Ginibre's inequality and the inequalities of Griffiths for even spins

Paper `paper/phi44eps.tex`, lines 782–784, 958 and 2397–2412. Targets: `ginibreInequality` and `evenSpinGriffiths`.

The integrands are integrable because they are finite sums of products of a moment integrand of `φ` and one of `ψ` (`integrable_replica_list`). Then they are averaged over the symmetries
of the reference measure, by `integral_replica_poly_nonneg`. Products over `Fin m` are written as products over lists.
-/

open scoped NNReal
open MeasureTheory MvPolynomial

namespace Phi44Eps.Proofs

namespace Ginibre

variable {X : Type*}

private theorem prod_fin_eq_list {m : ℕ} (x : Fin m → X) (f : X → ℝ) : ∏ i, f (x i) = ((List.ofFn x).map f).prod := by
  rw [List.map_ofFn, List.prod_ofFn]
  rfl

private theorem evalPos_list {I : Type*} (i : X → I) (z : I → ℝ) (L : List X) :
    evalPos z (L.map fun x => (MvPolynomial.X (i x) : MvPolynomial I ℝ≥0)).prod = (L.map fun x => z (i x)).prod := by
  rw [map_list_prod, List.map_map]
  simp only [Function.comp_def, evalPos_X]

/-- The monomial of a list, for the first and for the second copy, is `E + O` and `E - O` with polynomials `E`, `O` in `φ ± ψ` with nonnegative coefficients. -/
private theorem exists_parts (L : List X) : ∃ E O : MvPolynomial (X ⊕ X) ℝ≥0, ∀ z : (X → ℝ) × (X → ℝ),
    (L.map z.1).prod = evalPos (replicaCoords z) E + evalPos (replicaCoords z) O ∧
      (L.map z.2).prod = evalPos (replicaCoords z) E - evalPos (replicaCoords z) O := by
  induction L with
  | nil => exact ⟨1, 0, fun z => by simp⟩
  | cons x L ih =>
    obtain ⟨E, O, h⟩ := ih
    refine ⟨C (1 / 2) * (MvPolynomial.X (.inl x) * E + MvPolynomial.X (.inr x) * O),
      C (1 / 2) * (MvPolynomial.X (.inl x) * O + MvPolynomial.X (.inr x) * E), fun z => ?_⟩
    simp only [List.map_cons, List.prod_cons, map_mul, map_add, evalPos_C, evalPos_X, replicaCoords, Sum.elim_inl, Sum.elim_inr, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat]
    constructor
    · rw [(h z).1]
      simp only [replicaCoords]
      ring
    · rw [(h z).2]
      simp only [replicaCoords]
      ring

variable [Fintype X] {ρ : X → Measure ℝ} [∀ x, SigmaFinite (ρ x)] {J : Matrix X X ℝ} {h : X → ℝ}

omit [∀ x, SigmaFinite (ρ x)] in
private theorem integrable_list (hm : HasSpinMoments ρ J h) (L : List X) :
    Integrable (fun φ : X → ℝ => (L.map φ).prod * Real.exp (ferroExponent J h φ)) (Measure.pi ρ) := by
  have := hm L.length fun i => L[i.1]
  simpa only [Fin.prod_univ_fun_getElem] using this

private theorem integrable_replica_list (hm : HasSpinMoments ρ J h) (M N : List X) : ∀ A B : List X,
    Integrable (fun z : (X → ℝ) × (X → ℝ) => (A.map z.1).prod * (B.map z.2).prod *
      ((M.map fun x => z.1 x + z.2 x).prod * (N.map fun x => z.1 x - z.2 x).prod) *
        (Real.exp (ferroExponent J h z.1) * Real.exp (ferroExponent J h z.2))) ((Measure.pi ρ).prod (Measure.pi ρ)) := by
  induction M with
  | nil =>
    induction N with
    | nil =>
      intro A B
      refine ((integrable_list hm A).mul_prod (integrable_list hm B)).congr (.of_forall fun z => ?_)
      simp only [List.map_nil, List.prod_nil]
      ring
    | cons x N ih =>
      intro A B
      refine ((ih (x :: A) B).sub (ih A (x :: B))).congr (.of_forall fun z => ?_)
      simp only [Pi.sub_apply, List.map_cons, List.prod_cons]
      ring
  | cons x M ih =>
    intro A B
    refine ((ih (x :: A) B).add (ih A (x :: B))).congr (.of_forall fun z => ?_)
    simp only [Pi.add_apply, List.map_cons, List.prod_cons]
    ring

/-- The second inequality of Griffiths, for the monomials of two lists. -/
private theorem list_correlation (hρ : IsEvenSpin ρ) (hJ : IsFerromagnetic J) (hh : ∀ x, 0 ≤ h x) (hm : HasSpinMoments ρ J h) (A B : List X) :
    (∫ φ, (A.map φ).prod * Real.exp (ferroExponent J h φ) ∂Measure.pi ρ) * ∫ φ, (B.map φ).prod * Real.exp (ferroExponent J h φ) ∂Measure.pi ρ ≤
      (∫ φ, (([] : List X).map φ).prod * Real.exp (ferroExponent J h φ) ∂Measure.pi ρ) *
        ∫ φ, ((A ++ B).map φ).prod * Real.exp (ferroExponent J h φ) ∂Measure.pi ρ := by
  let F (L : List X) (φ : X → ℝ) : ℝ := (L.map φ).prod * Real.exp (ferroExponent J h φ)
  have hF (L : List X) : Integrable (F L) (Measure.pi ρ) := integrable_list hm L
  have hP (L M : List X) : Integrable (fun z : (X → ℝ) × (X → ℝ) => F L z.1 * F M z.2) ((Measure.pi ρ).prod (Measure.pi ρ)) := (hF L).mul_prod (hF M)
  obtain ⟨E, O, hA⟩ := exists_parts A
  obtain ⟨E', O', hB⟩ := exists_parts B
  have he (z : (X → ℝ) × (X → ℝ)) : evalPos (replicaCoords z) ((O + O) * (O' + O')) *
      (Real.exp (ferroExponent J h z.1) * Real.exp (ferroExponent J h z.2)) =
        (F (A ++ B) z.1 * F [] z.2 - F A z.1 * F B z.2) - (F B z.1 * F A z.2 - F [] z.1 * F (A ++ B) z.2) := by
    simp only [F, List.map_append, List.prod_append, List.map_nil, List.prod_nil, (hA z).1, (hA z).2, (hB z).1, (hB z).2, map_mul, map_add]
    ring
  have h₁ := (hP (A ++ B) []).sub (hP A B)
  have h₂ := (hP B A).sub (hP [] (A ++ B))
  have h0 := integral_replica_poly_nonneg hρ hJ hh ((O + O) * (O' + O')) ((h₁.sub h₂).congr (.of_forall fun z => (he z).symm))
  have h₃ := integral_sub h₁ h₂
  have h₄ := integral_sub (hP (A ++ B) []) (hP A B)
  have h₅ := integral_sub (hP B A) (hP [] (A ++ B))
  simp only [Pi.sub_apply] at h₃
  simp only [he] at h0
  rw [h₃, h₄, h₅, integral_prod_mul, integral_prod_mul, integral_prod_mul, integral_prod_mul] at h0
  change (∫ φ, F A φ ∂Measure.pi ρ) * (∫ φ, F B φ ∂Measure.pi ρ) ≤ (∫ φ, F [] φ ∂Measure.pi ρ) * ∫ φ, F (A ++ B) φ ∂Measure.pi ρ
  linarith

end Ginibre

open Ginibre

/-- Ginibre's inequality for two copies of a ferromagnet with even single-spin measures. -/
public theorem ginibreInequality : GinibreInequality.Stmt := by
  intro X _ ρ _ J h hρ hJ hh hm m n x y G
  let p : MvPolynomial (X ⊕ X) ℝ≥0 :=
    ((List.ofFn x).map fun a => MvPolynomial.X (Sum.inl a)).prod * ((List.ofFn y).map fun a => MvPolynomial.X (Sum.inr a)).prod
  have hp (z : (X → ℝ) × (X → ℝ)) : evalPos (replicaCoords z) p =
      ((List.ofFn x).map fun a => z.1 a + z.2 a).prod * ((List.ofFn y).map fun a => z.1 a - z.2 a).prod := by
    simp only [p, map_mul, evalPos_list, replicaCoords, Sum.elim_inl, Sum.elim_inr]
  have hG : G = fun z => evalPos (replicaCoords z) p * (Real.exp (ferroExponent J h z.1) * Real.exp (ferroExponent J h z.2)) := by
    funext z
    simp only [G, hp, ← prod_fin_eq_list]
  have hi : Integrable G ((Measure.pi ρ).prod (Measure.pi ρ)) := by
    refine (integrable_replica_list hm (List.ofFn x) (List.ofFn y) [] []).congr (.of_forall fun z => ?_)
    simp only [hG, hp, List.map_nil, List.prod_nil, one_mul]
  refine ⟨hi, ?_⟩
  rw [hG] at hi ⊢
  exact integral_replica_poly_nonneg hρ hJ hh p hi

/-- The two inequalities of Griffiths for a ferromagnet with even single-spin measures. -/
public theorem evenSpinGriffiths : EvenSpinGriffiths.Stmt := by
  intro X _ ρ _ J h hρ hJ hh hm m n x y I
  constructor
  · let p : MvPolynomial X ℝ≥0 := ((List.ofFn x).map fun a => MvPolynomial.X (id a)).prod
    have hp (φ : X → ℝ) : ∏ i, φ (x i) = evalPos φ p := by
      rw [prod_fin_eq_list]
      exact (evalPos_list id φ (List.ofFn x)).symm
    have hi := hm m x
    simp only [hp] at hi
    simp only [I, hp]
    exact integral_poly_nonneg hρ hJ hh p hi
  · have hc := list_correlation hρ hJ hh hm (List.ofFn x) (List.ofFn y)
    simp only [List.map_append, List.prod_append, List.map_nil, List.prod_nil] at hc
    simpa only [I, prod_fin_eq_list] using hc

end Phi44Eps.Proofs
