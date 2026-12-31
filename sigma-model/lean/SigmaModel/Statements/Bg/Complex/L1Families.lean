module

public import SigmaModel.Statements.Bg.Complex.Basic

/-!
# b.l1-families

`x.s67.algebra`, `u.s67.trees`, `u.s67.square-average` and `p.step.poly/bounds` supply
absolutely summed source coefficients from L1899–L1962 and the weighted row estimates
from L1970–L1986. `u.s89.expand` uses the same evaluation for the weighted series in
L3472–L3487. This includes coefficients on plane displacements.
For the real core see
(`S67.hasSum_pi_prod`, `S67.famNorm_subst_le`, `S67.famEval_subst`).
-/

@[expose] public section

open scoped BigOperators

namespace SigmaModel.Bg

/-- Product of finitely many absolutely convergent sums, with the empty product one. -/
def FamilyProductSum.Stmt : Prop :=
  ∀ {κ J K : Type*} [Fintype κ] [NormedField K] [CompleteSpace K]
    (f : κ → J → K), (∀ j, Summable (fun b => ‖f j b‖)) →
      Summable (fun b : κ → J => ‖∏ j, f j (b j)‖) ∧
      HasSum (fun b : κ → J => ∏ j, f j (b j)) (∏ j, ∑' z, f j z)

/-- Inputs are dominated by the slot weights. Evaluation is absolutely convergent and
its norm bound has factor one. -/
def FamilyEval.Stmt : Prop :=
  ∀ {κ I K : Type*} [Fintype κ] [NormedField K] [CompleteSpace K]
    (w : κ → I → ℝ) (c : (κ → I) → K) (φ : κ → I → K),
      Summable (familyMajorant w c) → (∀ j x, ‖φ j x‖ ≤ w j x) →
      Summable (fun a => ‖familyTerm c φ a‖) ∧
      ‖∑' a, familyTerm c φ a‖ ≤ familyNorm w c

/-- The kernels have weighted row bounds `A j` for each slot. Their product is exactly
the norm factor, yielding `A ^ p` for a common row bound on `p` slots. Strictly positive
target weights give absolute convergence at every fixed tuple. -/
def FamilySubst.Stmt : Prop :=
  ∀ {κ I J K : Type*} [Fintype κ] [NormedField K] [CompleteSpace K]
    (w : κ → I → ℝ) (v : κ → J → ℝ) (A : κ → ℝ)
    (c : (κ → I) → K) (M : κ → I → J → K),
    (∀ j x, 0 ≤ w j x) → (∀ j z, 0 < v j z) → (∀ j, 0 ≤ A j) →
    Summable (familyMajorant w c) →
    (∀ j x, Summable (fun z => ‖M j x z‖ * v j z) ∧
      (∑' z, ‖M j x z‖ * v j z) ≤ A j * w j x) →
    (∀ b : κ → J, Summable (fun a => ‖c a * ∏ j, M j (a j) (b j)‖)) ∧
    Summable (familyMajorant v (familySubst M c)) ∧
    familyNorm v (familySubst M c) ≤ (∏ j, A j) * familyNorm w c ∧
    ∀ ψ : κ → J → K, (∀ j z, ‖ψ j z‖ ≤ v j z) →
      (∀ j x, Summable (fun z => ‖M j x z * ψ j z‖)) ∧
      let φ := fun j x => ∑' z, M j x z * ψ j z
      (∀ j x, ‖φ j x‖ ≤ A j * w j x) ∧
      Summable (fun a => ‖familyTerm c φ a‖) ∧
      Summable (fun b => ‖familyTerm (familySubst M c) ψ b‖) ∧
      (∑' b, familyTerm (familySubst M c) ψ b) = ∑' a, familyTerm c φ a

/-- Finite combinations of weighted families, with the triangle bound and linear evaluation.
The absolute values of the scalar multipliers enter with factor one. -/
def FamilySum.Stmt : Prop :=
  ∀ {κ I K η : Type*} [Fintype κ] [NormedField K] [CompleteSpace K]
    (S : Finset η) (w : κ → I → ℝ) (c : η → (κ → I) → K) (d : η → K),
    (∀ j x, 0 ≤ w j x) → (∀ i ∈ S, Summable (familyMajorant w (c i))) →
    let C := fun a => ∑ i ∈ S, d i * c i a
    Summable (familyMajorant w C) ∧
    familyNorm w C ≤ ∑ i ∈ S, ‖d i‖ * familyNorm w (c i) ∧
    ∀ φ : κ → I → K, (∀ j x, ‖φ j x‖ ≤ w j x) →
      (∑' a, familyTerm C φ a) = ∑ i ∈ S, d i * (∑' a, familyTerm (c i) φ a)

/-- Multiplication concatenates the independent slot lists, with the product bound
on the weighted norm and the product formula for evaluations. -/
def FamilyMul.Stmt : Prop :=
  ∀ {κ τ I K : Type*} [Fintype κ] [Fintype τ] [NormedField K] [CompleteSpace K]
    (w : κ → I → ℝ) (v : τ → I → ℝ) (c : (κ → I) → K) (d : (τ → I) → K),
    Summable (familyMajorant w c) → Summable (familyMajorant v d) →
    let W := Sum.elim w v
    let C := fun a : κ ⊕ τ → I => c (a ∘ Sum.inl) * d (a ∘ Sum.inr)
    Summable (familyMajorant W C) ∧
    familyNorm W C = familyNorm w c * familyNorm v d ∧
    ∀ (φ : κ → I → K) (ψ : τ → I → K),
      (∀ j x, ‖φ j x‖ ≤ w j x) → (∀ j x, ‖ψ j x‖ ≤ v j x) →
      (∑' a, familyTerm C (Sum.elim φ ψ) a) =
        (∑' a, familyTerm c φ a) * (∑' b, familyTerm d ψ b)

/-- Absolutely convergent sums of families over any index type (L1929–L1943). -/
def FamilyTsum.Stmt : Prop :=
  ∀ {κ I K η : Type*} [Fintype κ] [NormedField K] [CompleteSpace K]
    (w : κ → I → ℝ) (c : η → (κ → I) → K),
    (∀ j x, 0 ≤ w j x) → (∀ i, Summable (familyMajorant w (c i))) →
    Summable (fun i => familyNorm w (c i)) →
    let C := fun a => ∑' i, c i a
    (∀ a, (∀ j, 0 < w j (a j)) → Summable fun i => ‖c i a‖) ∧
    Summable (familyMajorant w C) ∧ familyNorm w C ≤ ∑' i, familyNorm w (c i) ∧
    ∀ φ : κ → I → K, (∀ j x, ‖φ j x‖ ≤ w j x) →
      Summable (fun i => ‖∑' a, familyTerm (c i) φ a‖) ∧
      (∑' a, familyTerm C φ a) = ∑' i, ∑' a, familyTerm (c i) φ a

/-- The slots `τ` are paired by a bounded function `g` of all of them, as in a Gaussian pairing (L1947). -/
def FamilyContract.Stmt : Prop :=
  ∀ {κ τ I K : Type*} [Fintype κ] [Fintype τ] [NormedField K] [CompleteSpace K]
    (w : κ → I → ℝ) (v : τ → I → ℝ) (c : (κ ⊕ τ → I) → K) (g : (τ → I) → K) (B : ℝ),
    (∀ j x, 0 ≤ w j x) → (∀ b, ‖g b‖ ≤ B * ∏ j, v j (b j)) →
    Summable (familyMajorant (Sum.elim w v) c) →
    let C := fun a : κ → I => ∑' b : τ → I, c (Sum.elim a b) * g b
    Summable (familyMajorant w C) ∧ familyNorm w C ≤ B * familyNorm (Sum.elim w v) c ∧
    ∀ φ : κ → I → K, (∀ j x, ‖φ j x‖ ≤ w j x) →
      (∑' a, familyTerm C φ a) =
        ∑' b : τ → I, (∑' a, familyTerm (fun a => c (Sum.elim a b)) φ a) * g b

end SigmaModel.Bg
