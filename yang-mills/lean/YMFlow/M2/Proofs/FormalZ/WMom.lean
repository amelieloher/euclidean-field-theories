module

public import YMFlow.M2.Proofs.FormalZ.WPsd
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import YMFlow.Lib.Gaussian.Gaussian01
import YMFlow.Lib.Gaussian.Gaussian03

/-!
# x.formalz, helper (`PartWick`): moments of the Gaussian terms

For a positive semidefinite `S` with diagonal at most `σ`, `N(0,S)` is the image of the standard Gaussian under
a matrix `A` with `‖A z‖ ≤ √(|ι| σ) ‖z‖`, so a function bounded by `K(1 + a‖x‖)^q` is integrable with
`∫ |g| dN(0,S) ≤ K (1 + a√(|ι|σ))^q ∫ (1+‖z‖)^q`. A term `F(μ_{e_1} + x_1, …)` of a Gaussian polynomial is bounded so.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace YMFlow.M2.Proofs.FormalZ

open YMFlow YMFlow.M2

variable {N : ℕ}

section Mom

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `∫ (1 + ‖z‖)^q` for the standard Gaussian. -/
def Mstd (ι : Type) [Fintype ι] (q : ℕ) : ℝ := ∫ z, (1 + ‖z‖) ^ q ∂(stdGaussian (EuclideanSpace ℝ ι))

omit [DecidableEq ι] in
theorem integrable_one_add_pow (q : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ ι => (1 + ‖z‖) ^ q) (stdGaussian (EuclideanSpace ℝ ι)) :=
  Lib.Gaussian.integrable_std_of_bound (by fun_prop) 1 q fun z => by
    rw [Real.norm_of_nonneg (by positivity), one_mul]

theorem norm_matCLM_le (A : Matrix ι ι ℝ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : ∀ i, (A * A.transpose) i i ≤ σ)
    (z : EuclideanSpace ℝ ι) : ‖matCLM A z‖ ≤ Real.sqrt (Fintype.card ι * σ) * ‖z‖ := by
  have h2 : ‖matCLM A z‖ ^ 2 ≤ (Fintype.card ι * σ) * ‖z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [matCLM_apply, Matrix.mulVec, dotProduct]
    calc ∑ i, (∑ j, A i j * z.ofLp j) ^ 2 ≤ ∑ i, (∑ j, A i j ^ 2) * ∑ j, z.ofLp j ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ ∑ _i : ι, σ * ∑ j, z.ofLp j ^ 2 := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine le_trans (le_of_eq ?_) (hσ i)
          simp [Matrix.mul_apply, sq]
      _ = (Fintype.card ι * σ) * ∑ j, z.ofLp j ^ 2 := by simp [Finset.sum_const, mul_assoc]
  have hs : (Real.sqrt (Fintype.card ι * σ) * ‖z‖) ^ 2 = (Fintype.card ι * σ) * ‖z‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (hs ▸ h2)

theorem one_add_mul_le {a r t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (h : r ≤ a * t) :
    1 + r ≤ (1 + a) * (1 + t) := by nlinarith [mul_nonneg ha ht]

/-- **Moments of `N(0, S)`.** -/
theorem mvG_abs_le {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : ∀ i, S i i ≤ σ)
    {g : EuclideanSpace ℝ ι → ℝ} (hg : Continuous g) {K a : ℝ} {q : ℕ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hb : ∀ x, |g x| ≤ K * (1 + a * ‖x‖) ^ q) :
    Integrable g (multivariateGaussian 0 S) ∧
      ∫ x, |g x| ∂(multivariateGaussian 0 S) ≤
        K * (1 + a * Real.sqrt (Fintype.card ι * σ)) ^ q * Mstd ι q := by
  obtain ⟨A, hA⟩ := Lib.Gaussian.exists_factor hS
  have hr := Lib.Gaussian.realize 0 A S hA
  have hm : Measurable fun z : EuclideanSpace ℝ ι => 0 + matCLM A z :=
    (continuous_const.add (matCLM A).continuous).measurable
  set s := Real.sqrt (Fintype.card ι * σ)
  have hbd : ∀ z, |g (0 + matCLM A z)| ≤ K * (1 + a * s) ^ q * (1 + ‖z‖) ^ q := by
    intro z
    refine (hb _).trans ?_
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ q) hK
    rw [zero_add]
    exact one_add_mul_le (by positivity) (norm_nonneg z)
      ((mul_le_mul_of_nonneg_left (norm_matCLM_le A hσ0 (fun i => by rw [hA]; exact hσ i) z) ha).trans
        (le_of_eq (by ring)))
  have hint : Integrable (fun z => g (0 + matCLM A z)) (stdGaussian (EuclideanSpace ℝ ι)) := by
    refine ((integrable_one_add_pow q).const_mul (K * (1 + a * s) ^ q)).mono'
      (hg.comp (continuous_const.add (matCLM A).continuous)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]; exact hbd z
  rw [← hr]
  refine ⟨(integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable).2 hint, ?_⟩
  rw [integral_map hm.aemeasurable hg.abs.aestronglyMeasurable, Mstd, ← integral_const_mul]
  exact integral_mono hint.abs ((integrable_one_add_pow q).const_mul _) hbd

end Mom

/-- `‖Σ_a x_{(i,a)} t_a‖ ≤ |basis| ‖x‖`. -/
theorem norm_comb_le {l : ℕ} (x : EuclideanSpace ℝ (Fin l × LieIdx N)) (i : Fin l) :
    ‖∑ a, x (i, a) • lieBasis N a‖ ≤ Fintype.card (LieIdx N) * ‖x‖ := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a, ‖x (i, a) • lieBasis N a‖ ≤ ∑ _a : LieIdx N, ‖x‖ := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_smul, OrthonormalBasis.norm_eq_one, mul_one]
        exact PiLp.norm_apply_le x (i, a)
    _ = Fintype.card (LieIdx N) * ‖x‖ := by simp

/-- The bound of a term of a Gaussian polynomial. -/
theorem gterm_le {l : ℕ} (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) (μ : Fin l → Lie N) {R : ℝ}
    (hR : 0 ≤ R) (hμ : ∀ i, ‖μ i‖ ≤ R) (x : EuclideanSpace ℝ (Fin l × LieIdx N)) :
    |F (fun i => μ i + ∑ a, x (i, a) • lieBasis N a)| ≤
      ‖F‖ * (1 + R) ^ l * (1 + Fintype.card (LieIdx N) * ‖x‖) ^ l := by
  rw [← Real.norm_eq_abs, mul_assoc, ← mul_pow]
  refine (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  calc ∏ i, ‖μ i + ∑ a, x (i, a) • lieBasis N a‖ ≤ ∏ _i : Fin l, (1 + R) * (1 + Fintype.card (LieIdx N) * ‖x‖) := by
        refine Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_
        refine (norm_add_le _ _).trans ?_
        have h1 := hμ i
        have h2 := norm_comb_le x i
        have h3 : 0 ≤ (Fintype.card (LieIdx N) : ℝ) * ‖x‖ := by positivity
        nlinarith [mul_nonneg hR h3]
    _ = ((1 + R) * (1 + Fintype.card (LieIdx N) * ‖x‖)) ^ l := by simp

/-- The constant of the moments of the terms of order `l`. -/
def momC (N l : ℕ) (σ : ℝ) : ℝ :=
  (1 + Fintype.card (LieIdx N) * Real.sqrt (Fintype.card (Fin l × LieIdx N) * σ)) ^ l * Mstd (Fin l × LieIdx N) l

/-- **A term of a Gaussian polynomial is integrable, with a moment bound uniform in the links.** -/
theorem gterm_bound (Γ : Kern) {l : ℕ} (es : Fin l → Link ℤ) (hS : (covMatGen (N := N) (scalarCov Γ) es).PosSemidef)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : ∀ e, Γ e e ≤ σ) (μ : Field ℤ (Lie N)) {R : ℝ} (hR : 0 ≤ R)
    (hμ : ∀ i, ‖μ (es i)‖ ≤ R) (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) :
    Integrable (fun x => F (fun i => μ (es i) + ∑ a, x (i, a) • lieBasis N a))
        (multivariateGaussian 0 (covMatGen (scalarCov Γ) es)) ∧
      ∫ x, |F (fun i => μ (es i) + ∑ a, x (i, a) • lieBasis N a)|
          ∂(multivariateGaussian 0 (covMatGen (scalarCov Γ) es)) ≤ ‖F‖ * (1 + R) ^ l * momC N l σ := by
  have h := mvG_abs_le hS hσ0 (fun p => by simp [covMatGen, scalarCov, hσ])
    (continuous_gaussIntegrand (fun i => μ (es i)) (lieBasis N) F) (by positivity) (by positivity)
    (gterm_le F (fun i => μ (es i)) hR hμ)
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  unfold momC
  ring

end YMFlow.M2.Proofs.FormalZ
