module

public import Phi44.Statements.Foundations.Fnd.Cumulants
import Phi44.Proofs.Foundations.Fnd.Cumul.Basic
import Phi44.Proofs.S7b.Ord5.Algebra
import Phi44.Proofs.S7b.Ord5.Degree
import Phi44.Proofs.S7b.Calc.Parameter
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Gaussian cumulants of homogeneous polynomials

The connected-pair count of Step 3 extends by multilinearity to
the cubic and quartic Taylor terms used in paper line 1513.
-/

open Filter MeasureTheory ProbabilityTheory Finset
open scoped NNReal Matrix

namespace Phi44.Proofs

private theorem ordFive_sum_factors_zero (hlin : JointCumulant.multilinear.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {l : ℕ} {I : Fin l → Type} [∀ j, Fintype (I j)] [∀ j, Nonempty (I j)]
    (G : (j : Fin l) → I j → Ω → ℝ) (c : (j : Fin l) → I j → ℝ)
    (hG : ∀ j i, ∀ p : ℝ≥0, MemLp (G j i) p μ)
    (hz : ∀ a : (j : Fin l) → I j, jointCumulant μ (fun j => G j (a j)) = 0) :
    jointCumulant μ (fun j x => ∑ i, c j i * G j i x) = 0 := by
  classical
  let F (A : Finset (Fin l)) (a : (j : Fin l) → I j) (j : Fin l) : Ω → ℝ :=
    if j ∈ A then fun x => ∑ i, c j i * G j i x else G j (a j)
  have hF (A : Finset (Fin l)) (a : (j : Fin l) → I j) (j : Fin l) (p : ℝ≥0) :
      MemLp (F A a j) p μ := by
    unfold F
    split_ifs
    · exact memLp_finsetSum _ fun i _ => (hG j i p).const_mul _
    · exact hG j (a j) p
  have hh (A : Finset (Fin l)) (a : (j : Fin l) → I j) : jointCumulant μ (F A a) = 0 := by
    induction A using Finset.induction_on generalizing a with
    | empty => simpa only [F, notMem_empty, ite_false] using hz a
    | insert j A hj ih =>
      have he : F (insert j A) a = Function.update (F A a) j (fun x => ∑ i, c j i * G j i x) := by
        funext k
        by_cases h : k = j
        · subst k
          simp [F]
        · simp only [Function.update_of_ne h, F, mem_insert, h, false_or]
      rw [he, ordFive_cumulant_update_sum hlin (F A a) j univ (G j) (c j) (hF A a) (hG j)]
      refine sum_eq_zero fun i _ => ?_
      have he' : Function.update (F A a) j (G j i) = F A (Function.update a j i) := by
        funext k
        by_cases h : k = j
        · subst k
          simp [F, hj]
        · simp only [Function.update_of_ne h, F]
      rw [he', ih, mul_zero]
  let a : (j : Fin l) → I j := fun j => Classical.choice inferInstance
  simpa only [F, mem_univ, ite_true] using hh univ a

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private theorem ordFive_coordinate_growth (x : X) : HasExpGrowth (fun z : X → ℝ => z x) := by
  refine ⟨continuous_apply x, 1, 1, fun z => ?_⟩
  rw [one_mul, one_mul, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm z x).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

private theorem ordFive_grouped_polynomial (hgauss : GaussianCumulants.Stmt)
    (hLS : LeonovShiryaev.Stmt)
    (m : X → ℝ) (S : Matrix X X ℝ) (hS : S.PosSemidef)
    (hMom : ∀ a : ℝ, Integrable (fun z : X → ℝ => Real.exp (a * ‖z‖))
      ((multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp))
    {l : ℕ} (hl : 1 ≤ l) (d : Fin l → ℕ) (hd : ∑ j, d j < 2 * (l - 1))
    (a : (j : Fin l) → Fin (d j) → X) :
    jointCumulant ((multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp)
      (fun j (z : X → ℝ) => ∏ i, z (a j i)) = 0 := by
  classical
  let e : (Σ j, Fin (d j)) ≃ Fin (∑ j, d j) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simp)
  have he (j : Fin l) (z : X → ℝ) :
      ∏ i, z (a j i) =
        ∏ i ∈ univ.filter (fun i => (e.symm i).1 = j), z (a (e.symm i).1 (e.symm i).2) := by
    rw [prod_filter, ← e.prod_comp, Fintype.prod_sigma]
    simp only [Equiv.symm_apply_apply]
    symm
    rw [prod_eq_single j]
    · simp only [ite_true]
      refine prod_congr rfl fun i _ => ?_
      congr 1
      exact congrArg (fun c : Σ j, Fin (d j) => a c.1 c.2) (e.symm_apply_apply ⟨j, i⟩)
    · intro k _ hkj
      simp only [hkj, ite_false, prod_const_one]
    · simp
  simp_rw [he]
  exact ordFive_gaussian_products_zero hgauss hLS m S hS
    (fun i => a (e.symm i).1 (e.symm i).2) (fun i => (e.symm i).1) hl hd
    (fun i => ordFive_memLp hMom (ordFive_coordinate_growth (a (e.symm i).1 (e.symm i).2)))

/-- The degree bound at line 1465 for a family of homogeneous polynomials
written as sums of coordinate monomials. -/
public theorem ordFive_gaussian_polynomial_zero (hgauss : GaussianCumulants.Stmt)
    (hLS : LeonovShiryaev.Stmt) (hlin : JointCumulant.multilinear.Stmt)
    (m : X → ℝ) (S : Matrix X X ℝ) (hS : S.PosSemidef)
    (hMom : ∀ a : ℝ, Integrable (fun z : X → ℝ => Real.exp (a * ‖z‖))
      ((multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp))
    {l : ℕ} (hl : 1 ≤ l) (d : Fin l → ℕ) (hd : ∑ j, d j < 2 * (l - 1))
    (I : Fin l → Type) [∀ j, Fintype (I j)] [∀ j, Nonempty (I j)]
    (a : (j : Fin l) → I j → Fin (d j) → X)
    (c : (j : Fin l) → I j → ℝ) :
    jointCumulant ((multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp)
      (fun j (z : X → ℝ) => ∑ i, c j i * ∏ t, z (a j i t)) = 0 := by
  refine ordFive_sum_factors_zero hlin (fun j i (z : X → ℝ) => ∏ t, z (a j i t)) c
    (fun j i => ordFive_memLp hMom (calcExpGrowth_prod _ (fun t => ordFive_coordinate_growth (a j i t)) univ))
    (fun t => ordFive_grouped_polynomial hgauss hLS m S hS hMom hl d hd (fun j => a j (t j)))

end Phi44.Proofs
