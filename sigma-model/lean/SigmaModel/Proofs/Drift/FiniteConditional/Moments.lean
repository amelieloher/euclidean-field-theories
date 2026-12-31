module

public import SigmaModel.Proofs.Drift.FiniteConditional.Polynomial
public import SigmaModel.Proofs.Drift.PlaneMap.Polynomial
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.MvPolynomial.Rename

/-! # DriftFiniteConditional, L2257–2263. Polynomial Gaussian moments and time jets. -/

public section

open Filter Finset MeasureTheory MvPolynomial
open scoped Topology

namespace SigmaModel.DriftFiniteConditionalAux

noncomputable section

namespace PolyPath

variable {ι : Type} {n : ℕ} {f : ℝ → (ι → ℝ) → ℝ}

theorem eval {κ : Type*} (p : MvPolynomial κ ℝ)
    (a : ℝ → (ι → ℝ) → κ → ℝ) (ha : ∀ i, PolyPath n (fun t z => a t z i)) :
    PolyPath n (fun t z => p.eval (a t z)) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using const (ι := ι) (n := n) c
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | mul_X p i hp => simpa only [eval_mul, eval_X] using hp.mul (ha i)

private theorem param_combine {α β : Type} (p : MvPolynomial (α ⊕ ι) ℝ)
    (q : MvPolynomial (β ⊕ ι) ℝ) (a : α → ℝ) (b : β → ℝ) (z : ι → ℝ) :
    (rename (Sum.map Sum.inl id) p).eval (Sum.elim (Sum.elim a b) z) =
      p.eval (Sum.elim a z) ∧
    (rename (Sum.map Sum.inr id) q).eval (Sum.elim (Sum.elim a b) z) =
      q.eval (Sum.elim b z) := by
  constructor <;> rw [eval_rename] <;> congr 2 <;> funext i <;> cases i <;> rfl

/-- All smooth coefficients of a path can be treated as extra polynomial variables. -/
theorem parameters (hf : PolyPath n f) :
    ∃ (κ : Type) (p : MvPolynomial (κ ⊕ ι) ℝ) (a : ℝ → κ → ℝ),
      (∀ i, ContDiffAt ℝ n (fun t => a t i) 0) ∧
      ∀ t z, f t z = p.eval (Sum.elim (a t) z) := by
  induction hf with
  | poly p =>
    refine ⟨Empty, rename Sum.inr p, fun _ e => e.elim, (fun e => e.elim), ?_⟩
    intro t z
    simp only [eval_rename, Function.comp_def, Sum.elim_inr]
  | scalar a ha =>
    exact ⟨Unit, X (Sum.inl ()), fun t _ => a t, fun _ => ha,
      fun t z => by simp⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨α, p, a, ha, hpa⟩ := h₁
    obtain ⟨β, q, b, hb, hqb⟩ := h₂
    refine ⟨α ⊕ β, rename (Sum.map Sum.inl id) p + rename (Sum.map Sum.inr id) q,
      fun t => Sum.elim (a t) (b t), ?_, ?_⟩
    · rintro (i | i)
      · exact ha i
      · exact hb i
    · intro t z
      obtain ⟨hp, hq⟩ := param_combine p q (a t) (b t) z
      simp only [eval_add, hp, hq, hpa, hqb]
  | mul _ _ h₁ h₂ =>
    obtain ⟨α, p, a, ha, hpa⟩ := h₁
    obtain ⟨β, q, b, hb, hqb⟩ := h₂
    refine ⟨α ⊕ β, rename (Sum.map Sum.inl id) p * rename (Sum.map Sum.inr id) q,
      fun t => Sum.elim (a t) (b t), ?_, ?_⟩
    · rintro (i | i)
      · exact ha i
      · exact hb i
    · intro t z
      obtain ⟨hp, hq⟩ := param_combine p q (a t) (b t) z
      simp only [eval_mul, hp, hq, hpa, hqb]

theorem coeff_polynomial (hf : PolyPath 2 f) (j : ℕ) (hj : j = 1 ∨ j = 2) :
    ∃ p : MvPolynomial ι ℝ, ∀ z, driftFiniteCoeff j (fun t => f t z) = p.eval z := by
  obtain ⟨g, hg, hdg⟩ := hf.derivative (n := 1)
  obtain ⟨h, hh, hdh⟩ := hg.derivative (n := 0)
  rcases hj with rfl | rfl
  · obtain ⟨p, hp⟩ := hg.polynomial 0
    refine ⟨p, fun z => ?_⟩
    simpa only [driftFiniteCoeff, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one,
      (hdg.self_of_nhds z).deriv] using hp z
  · obtain ⟨p, hp⟩ := hh.polynomial 0
    refine ⟨C (1 / 2) * p, fun z => ?_⟩
    have he : deriv (fun t => f t z) =ᶠ[𝓝 0] fun t => g t z :=
      hdg.mono fun t ht => (ht z).deriv
    change iteratedDeriv (1 + 1) (fun t => f t z) 0 / ((2 : ℕ).factorial : ℝ) = _
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, he.deriv_eq,
      (hdh.self_of_nhds z).deriv, hp]
    norm_num [div_eq_mul_inv, mul_comm]

end PolyPath

theorem integrable_prod_polynomial {α κ : Type} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] (p : MvPolynomial (α ⊕ κ) ℝ)
    (A : Matrix α α ℝ) (C' : Matrix κ κ ℝ) :
    Integrable (fun z : (α → ℝ) × (κ → ℝ) => p.eval (Sum.elim z.1 z.2))
      ((Bg.gaussianCoords 0 A).prod (Bg.gaussianCoords 0 C')) := by
  classical
  let μ := Bg.gaussianCoords 0 A
  let ν := Bg.gaussianCoords 0 C'
  have he (z : (α → ℝ) × (κ → ℝ)) :
      p.eval (Sum.elim z.1 z.2) =
        ∑ m ∈ p.support, (p.coeff m * ∏ i : α, z.1 i ^ m (.inl i)) *
          ∏ i : κ, z.2 i ^ m (.inr i) := by
    conv_lhs => rw [p.as_sum]
    simp only [eval_sum, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, mul_assoc]
  rw [funext he]
  refine integrable_finsetSum _ fun m _ => ?_
  have h₁ := Bg.WickStep.integrableEval A (MvPolynomial.C (p.coeff m) *
    ∏ i : α, X i ^ m (.inl i))
  have h₂ := Bg.WickStep.integrableEval C' (∏ i : κ, X i ^ m (.inr i))
  simp only [eval_mul, eval_C, map_prod, map_pow, eval_X] at h₁ h₂
  exact h₁.mul_prod h₂

end

end SigmaModel.DriftFiniteConditionalAux

