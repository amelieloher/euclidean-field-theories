module

public import Phi44Eps.Defs.S5.Moments
public import Phi44Eps.Defs.Core.FreeState
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# The upper bound for covariances is inherited by linear forms

Paper `paper/phi44eps.tex`, line 766: "an inequality between moments that is linear in every spin, with nonnegative coefficients, passes from signs to quartic spins". If a law
satisfies `CovarianceBound`, then the bound holds for products of linear forms `∑_v c(v) φ(v)` with `c ≥ 0` (`covarianceBound_linear`): both sides are linear in every form.
-/

public section

open Finset MeasureTheory ProbabilityTheory

namespace Phi44Eps.Proofs.Lebowitz

variable {V : Type*} [Fintype V] {μ : Measure (V → ℝ)}

/-- Products of spins are of exponential growth. -/
theorem expBounded_prod {ι : Type*} (s : Finset ι) (x : ι → V) : ExpBounded fun φ : V → ℝ => ∏ i ∈ s, φ (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using expBounded_const (X := V) 1
  | insert i s hi ih =>
    simp only [prod_insert hi]
    refine expBounded_mul ⟨1, fun φ => ?_⟩ ih
    have h1 : |φ (x i)| ≤ ∑ y, |φ y| := single_le_sum (f := fun y => |φ y|) (fun y _ => abs_nonneg _) (mem_univ (x i))
    linarith [Real.add_one_le_exp (1 * ∑ y, |φ y|)]

theorem integrable_of_expBounded (hμ : HasExpMoments μ) {F : (V → ℝ) → ℝ} (hF : Continuous F) (hb : ExpBounded F) : Integrable F μ := by
  obtain ⟨C, hC⟩ := hb
  exact ((hμ.2 univ C).const_mul C).mono' hF.aestronglyMeasurable (ae_of_all _ fun φ => hC φ)

theorem integrable_prod_mul_prod (hμ : HasExpMoments μ) {ι κ : Type*} (s : Finset ι) (t : Finset κ) (x : ι → V) (y : κ → V) :
    Integrable (fun φ => (∏ i ∈ s, φ (x i)) * ∏ j ∈ t, φ (y j)) μ :=
  integrable_of_expBounded hμ (by fun_prop) (expBounded_mul (expBounded_prod s x) (expBounded_prod t y))

theorem integrable_spinProd (hμ : HasExpMoments μ) {ι : Type*} (s : Finset ι) (x : ι → V) : Integrable (fun φ => ∏ i ∈ s, φ (x i)) μ :=
  integrable_of_expBounded hμ (by fun_prop) (expBounded_prod s x)

private theorem memLp_spinProd (hμ : HasExpMoments μ) {ι : Type*} [Fintype ι] (x : ι → V) : MemLp (fun φ : V → ℝ => ∏ i, φ (x i)) 2 μ := by
  rw [memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))]
  simp_rw [pow_two]
  exact integrable_prod_mul_prod hμ univ univ x x

theorem covariance_spinProd (hμ : HasExpMoments μ) {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → V) (y : κ → V) :
    cov[fun φ => ∏ i, φ (x i), fun φ => ∏ j, φ (y j); μ] =
      ∫ φ, (∏ i, φ (x i)) * ∏ j, φ (y j) ∂μ - (∫ φ, ∏ i, φ (x i) ∂μ) * ∫ φ, ∏ j, φ (y j) ∂μ := by
  have := hμ.1
  rw [covariance_eq_sub (memLp_spinProd hμ x) (memLp_spinProd hμ y)]
  simp only [Pi.mul_apply]

/-! ### Expansion of products of linear forms -/

private theorem prod_linear {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → V → ℝ) (φ : V → ℝ) :
    ∏ i, ∑ v, c i v * φ v = ∑ α : ι → V, (∏ i, c i (α i)) * ∏ i, φ (α i) := by
  classical
  rw [prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun α _ => prod_mul_distrib

/-- One of the forms is read at another field. -/
private theorem prod_linear_erase {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → V → ℝ) (i : ι) (φ ψ : V → ℝ) :
    (∑ v, c i v * φ v) * ∏ i' ∈ univ.erase i, ∑ v, c i' v * ψ v =
      ∑ α : ι → V, (∏ i, c i (α i)) * (φ (α i) * ∏ i' ∈ univ.erase i, ψ (α i')) := by
  classical
  have h (f g : ι → ℝ) : f i * ∏ i' ∈ univ.erase i, g i' = ∏ i', if i' = i then f i' else g i' := by
    rw [← mul_prod_erase univ _ (mem_univ i), ite_eq_left rfl]
    congr 1
    exact prod_congr rfl fun i' hi' => (ite_eq_right (ne_of_mem_erase hi')).symm
  rw [h (fun i => ∑ v, c i v * φ v) fun i' => ∑ v, c i' v * ψ v]
  have h' (i' : ι) : (if i' = i then ∑ v, c i' v * φ v else ∑ v, c i' v * ψ v) = ∑ v, c i' v * if i' = i then φ v else ψ v := by
    split_ifs <;> rfl
  simp only [h']
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun α _ => ?_
  rw [prod_mul_distrib, h (fun i => φ (α i)) fun i' => ψ (α i')]

omit [Fintype V] in
private theorem integral_sum_sum {A B : Type*} [Fintype A] [Fintype B] (K : A → B → ℝ) {f : A → B → (V → ℝ) → ℝ}
    (hf : ∀ a b, Integrable (f a b) μ) : ∫ φ, ∑ a, ∑ b, K a b * f a b φ ∂μ = ∑ a, ∑ b, K a b * ∫ φ, f a b φ ∂μ := by
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hf a b).const_mul _]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => (hf a b).const_mul _]
  exact sum_congr rfl fun b _ => integral_const_mul _ _

/-- The moment of a product of linear forms. -/
theorem integral_prod_linear (hμ : HasExpMoments μ) {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → V → ℝ) :
    ∫ φ, ∏ i, ∑ v, c i v * φ v ∂μ = ∑ α : ι → V, (∏ i, c i (α i)) * ∫ φ, ∏ i, φ (α i) ∂μ := by
  simp only [prod_linear]
  rw [integral_finsetSum _ fun a _ => (integrable_spinProd hμ univ a).const_mul _]
  exact sum_congr rfl fun a _ => integral_const_mul _ _

private theorem integral_pair_linear (hμ : HasExpMoments μ) {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (c : ι → V → ℝ) (d : κ → V → ℝ) (i : ι) (j : κ) :
    (∫ φ, (∑ v, c i v * φ v) * ∑ v, d j v * φ v ∂μ) *
        ∫ φ, (∏ i' ∈ univ.erase i, ∑ v, c i' v * φ v) * ∏ j' ∈ univ.erase j, ∑ v, d j' v * φ v ∂μ =
      ∑ α : ι → V, ∑ β : κ → V, ((∏ i, c i (α i)) * ∏ j, d j (β j)) *
        (pairMoment μ (α i) (β j) * ∫ φ, (∏ i' ∈ univ.erase i, φ (α i')) * ∏ j' ∈ univ.erase j, φ (β j') ∂μ) := by
  have hpt (φ ψ : V → ℝ) : (∑ v, c i v * φ v) * (∑ v, d j v * φ v) *
      ((∏ i' ∈ univ.erase i, ∑ v, c i' v * ψ v) * ∏ j' ∈ univ.erase j, ∑ v, d j' v * ψ v) =
      ∑ α : ι → V, ∑ β : κ → V, ((∏ i, c i (α i)) * ∏ j, d j (β j)) *
        (φ (α i) * φ (β j) * ((∏ i' ∈ univ.erase i, ψ (α i')) * ∏ j' ∈ univ.erase j, ψ (β j'))) := by
    rw [mul_mul_mul_comm, prod_linear_erase, prod_linear_erase, sum_mul_sum]
    exact sum_congr rfl fun α _ => sum_congr rfl fun β _ => by ring
  have hpair (α : ι → V) (β : κ → V) : Integrable (fun φ : V → ℝ => φ (α i) * φ (β j)) μ := by
    simpa using integrable_prod_mul_prod hμ {i} {j} α β
  rw [← integral_mul_const]
  simp only [← integral_const_mul, hpt]
  have h1 (φ : V → ℝ) := integral_sum_sum (μ := μ) (fun (α : ι → V) (β : κ → V) => (∏ i, c i (α i)) * ∏ j, d j (β j))
    (f := fun α β ψ => φ (α i) * φ (β j) * ((∏ i' ∈ univ.erase i, ψ (α i')) * ∏ j' ∈ univ.erase j, ψ (β j')))
    fun α β => (integrable_prod_mul_prod hμ _ _ α β).const_mul _
  simp only [h1, integral_const_mul]
  rw [integral_sum_sum _ fun α β => (hpair α β).mul_const _]
  simp only [integral_mul_const, pairMoment]

/-- **The upper bound for covariances of products of linear forms** with nonnegative coefficients. -/
theorem covarianceBound_linear (hμ : HasExpMoments μ) (hcov : CovarianceBound μ) {m n : ℕ} {c : Fin m → V → ℝ} {d : Fin n → V → ℝ}
    (hc : ∀ i v, 0 ≤ c i v) (hd : ∀ j v, 0 ≤ d j v) :
    ∫ φ, (∏ i, ∑ v, c i v * φ v) * ∏ j, ∑ v, d j v * φ v ∂μ - (∫ φ, ∏ i, ∑ v, c i v * φ v ∂μ) * ∫ φ, ∏ j, ∑ v, d j v * φ v ∂μ ≤
      ∑ i, ∑ j, (∫ φ, (∑ v, c i v * φ v) * ∑ v, d j v * φ v ∂μ) *
        ∫ φ, (∏ i' ∈ univ.erase i, ∑ v, c i' v * φ v) * ∏ j' ∈ univ.erase j, ∑ v, d j' v * φ v ∂μ := by
  have hpt (φ : V → ℝ) : (∏ i, ∑ v, c i v * φ v) * ∏ j, ∑ v, d j v * φ v =
      ∑ α : Fin m → V, ∑ β : Fin n → V, ((∏ i, c i (α i)) * ∏ j, d j (β j)) * ((∏ i, φ (α i)) * ∏ j, φ (β j)) := by
    rw [prod_linear, prod_linear, sum_mul_sum]
    exact sum_congr rfl fun α _ => sum_congr rfl fun β _ => by ring
  simp only [integral_pair_linear hμ, hpt]
  rw [integral_sum_sum _ fun α β => integrable_prod_mul_prod hμ univ univ α β, integral_prod_linear hμ, integral_prod_linear hμ, sum_mul_sum,
    ← sum_sub_distrib]
  have hswap : ∑ i, ∑ j, ∑ α : Fin m → V, ∑ β : Fin n → V, ((∏ i, c i (α i)) * ∏ j, d j (β j)) *
        (pairMoment μ (α i) (β j) * ∫ φ, (∏ i' ∈ univ.erase i, φ (α i')) * ∏ j' ∈ univ.erase j, φ (β j') ∂μ) =
      ∑ α : Fin m → V, ∑ β : Fin n → V, ((∏ i, c i (α i)) * ∏ j, d j (β j)) * ∑ i, ∑ j,
        (pairMoment μ (α i) (β j) * ∫ φ, (∏ i' ∈ univ.erase i, φ (α i')) * ∏ j' ∈ univ.erase j, φ (β j') ∂μ) := by
    simp only [mul_sum]
    rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
    refine sum_congr rfl fun α _ => ?_
    rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
  rw [hswap]
  refine sum_le_sum fun α _ => ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun β _ => ?_
  have h := hcov m n α β
  rw [covariance_spinProd hμ] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (mul_nonneg (prod_nonneg fun i _ => hc i _) (prod_nonneg fun j _ => hd j _)))
  ring

end Phi44Eps.Proofs.Lebowitz
