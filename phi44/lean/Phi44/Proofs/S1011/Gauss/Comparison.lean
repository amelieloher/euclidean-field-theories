module

public import Phi44.Statements.S1011.TunedEnergies
public import Phi44.Statements.S1011.TwoChains
public import Phi44.Statements.Foundations.Fnd.Gaussian
import Phi44.Proofs.S8a.StepA.Quadratic

/-! Quadratic derivatives and moment bounds for the Gaussian comparison of Lemma 11.3. -/

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped Matrix ContDiff ENNReal

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]
private theorem entry_one (H : TorusField N → ℝ) (φ : TorusField N) (x : TorusSite N) :
    derivEntry 1 H φ ![x] = sitePartial x H φ := by
  rw [derivEntry, iteratedFDeriv_one_apply, Matrix.cons_val_zero]
  rfl

private theorem refQuad_gradient (A : Matrix (TorusSite N) (TorusSite N) ℝ) (hA : A.IsSymm)
    (φ : TorusField N) (x : TorusSite N) :
    derivEntry 1 (fun ψ => 1 / 2 * (ψ ⬝ᵥ (A *ᵥ ψ))) φ ![x] = (A *ᵥ φ) x := by
  classical
  let L : TorusField N →L[ℝ] TorusField N := A.mulVecLin.toContinuousLinearMap
  have hd (i : TorusSite N) :
      HasFDerivAt (fun ψ : TorusField N => ψ i * (L ψ) i)
        (φ i • ((ContinuousLinearMap.proj i).comp L) + (L φ) i • (ContinuousLinearMap.proj i)) φ :=
    (ContinuousLinearMap.proj i).hasFDerivAt.mul ((ContinuousLinearMap.proj i).comp L).hasFDerivAt
  have hd' := (HasFDerivAt.fun_sum (u := univ) (fun i _ => hd i)).const_mul (1 / 2 : ℝ)
  rw [entry_one, sitePartial]
  change fderiv ℝ (fun ψ : TorusField N => (1 / 2 : ℝ) * ∑ i, ψ i * (L ψ) i) φ (Pi.single x 1) = _
  rw [hd'.fderiv]
  simp only [_root_.smul_apply, _root_.sum_apply, _root_.add_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, sum_add_distrib, L, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, Matrix.mulVec_single, mul_one, Pi.single_apply, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, ite_true]
  have hs : ∑ i, φ i * A i x = (A *ᵥ φ) x :=
    sum_congr rfl fun i _ => by
      change φ i * A i x = A x i * φ i
      rw [hA.apply i x, mul_comm]
  simp only [show MulOpposite.op (1 : ℝ) = 1 from rfl, one_smul, Matrix.col_apply]
  rw [hs]
  ring

public theorem gauss_difference_deriv {H : TorusField N → ℝ} (hH : ContDiff ℝ ∞ H)
    {A : Matrix (TorusSite N) (TorusSite N) ℝ} (hA : A.IsSymm) {ρ a : ℝ}
    (h₁ : ∀ φ x, |derivEntry 1 H φ ![x] - (A *ᵥ φ) x| ≤ a * envGrowth ρ 1 ![x] φ)
    (h₂ : ∀ φ x y, |hessian H φ x y - A x y| ≤ a * envGrowth ρ 1 ![x, y] φ) :
    let Hd := fun φ : TorusField N => H φ - 1 / 2 * (φ ⬝ᵥ (A *ᵥ φ))
    DerivBound ρ 1 Hd a ∧ DerivBound ρ 2 Hd a := by
  let Q := fun φ : TorusField N => (1 / 2 : ℝ) * (φ ⬝ᵥ (A *ᵥ φ))
  have hQ : ContDiff ℝ ∞ Q := stepA_quad_smooth A
  have he (k : ℕ) (φ : TorusField N) (xs : Fin k → TorusSite N) :
      derivEntry k (fun ψ => H ψ - Q ψ) φ xs = derivEntry k H φ xs - derivEntry k Q φ xs := by
    unfold derivEntry
    rw [fun_iteratedFDeriv_sub_apply (hH.of_le (by simp)).contDiffAt (hQ.of_le (by simp)).contDiffAt]
    rfl
  constructor
  · intro φ xs
    have hx : ![xs 0] = xs := by ext i; fin_cases i; rfl
    rw [← hx, he, refQuad_gradient A hA]
    exact h₁ φ (xs 0)
  · intro φ xs
    have hx : ![xs 0, xs 1] = xs := by ext i; fin_cases i <;> rfl
    rw [← hx, he]
    change |hessian H φ (xs 0) (xs 1) - hessian Q φ (xs 0) (xs 1)| ≤ _
    rw [stepA_quad_hessian A hA]
    exact h₂ φ (xs 0) (xs 1)

public theorem gauss_quadratic_law (h : GibbsLaw.quadratic.Stmt)
    {b m : ℕ} [NeZero b] {ν t : ℝ} (hC : (refCov b m N ν t).PosDef) :
    gibbsLaw (fun φ => 1 / 2 * (φ ⬝ᵥ ((refCov b m N ν t)⁻¹ *ᵥ φ))) =
      refLaw b m N ν t := by
  have he := (h (TorusSite N) (refCov b m N ν t)⁻¹ 0 hC.inv).2
  simpa only [mulVec_zero, zero_dotProduct, sub_zero, Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit), WithLp.toLp_zero, refLaw] using he

public theorem gauss_ref_lintegral {b m : ℕ} [NeZero b] {ν t C : ℝ}
    (hC : (refCov b m N ν t).PosDef) (x : TorusSite N) (hdiag : refCov b m N ν t x x ≤ C) :
    ∫⁻ φ, ENNReal.ofReal (Real.exp (8 * |φ x|)) ∂refLaw b m N ν t ≤
      ENNReal.ofReal (2 * Real.exp (32 * C)) := by
  let S := refCov b m N ν t
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (TorusSite N)) S
  let v := (S x x).toNNReal
  have hmap := (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (TorusSite N)))
    hC.posSemidef (i := x)).map_eq
  have hmap' : μ.map (fun p => p x) = gaussianReal 0 v := by
    simpa only [PiLp.zero_apply] using hmap
  unfold refLaw
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  change (∫⁻ φ, ENNReal.ofReal (Real.exp (8 * |φ x|)) ∂μ) ≤ _
  rw [← lintegral_map (μ := μ) (f := fun z : ℝ => ENNReal.ofReal (Real.exp (8 * |z|)))
    (by fun_prop) (by fun_prop), hmap']
  have hb (s : ℝ) (hs : s = 8 ∨ s = -8) :
      ∫⁻ z, ENNReal.ofReal (Real.exp (s * z)) ∂gaussianReal 0 v ≤
        ENNReal.ofReal (Real.exp (32 * C)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal s)
      (ae_of_all _ fun _ => Real.exp_nonneg _)]
    change ENNReal.ofReal (mgf id (gaussianReal 0 v) s) ≤ _
    rw [mgf_id_gaussianReal]
    have hv : (v : ℝ) ≤ C := by rwa [Real.coe_toNNReal _ (hC.posSemidef.diag_nonneg (i := x))]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rcases hs with rfl | rfl <;> linarith
  calc
    _ ≤ ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (8 * z)) +
          ENNReal.ofReal (Real.exp (-8 * z)) ∂gaussianReal 0 v := by
        apply lintegral_mono
        intro z
        dsimp only
        rcases le_total 0 z with hz | hz
        · rw [abs_of_nonneg hz]
          exact le_self_add
        · rw [abs_of_nonpos hz, mul_neg, ← neg_mul]
          exact le_add_self
    _ ≤ _ := by
      rw [lintegral_add_left (by fun_prop), two_mul, ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
      exact add_le_add (hb 8 (Or.inl rfl)) (hb (-8) (Or.inr rfl))

end Phi44.Proofs
