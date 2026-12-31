module

public import Phi44.Proofs.S7b.Ord5.GaussianIdentity
import Phi44.Proofs.S7b.Ord5.Contraction
import Phi44.Proofs.S7b.Ord5.GaussianMean
import Phi44.Proofs.S7b.Adm.Calculus

/-!
# The leading Gaussian fifth-order term

Paper lines 1507–1509 and 1513. Exponential moments are taken at the
mean before applying the column contraction.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- The averaged fine tensor can be contracted after integration.
The uniform diagonal covariance bound supplies the cost of averaging. -/
public theorem ordFive_gaussian_contraction
    (hcoarse : JointCumulant.DerivCoarse.Stmt) (hexp : GibbsLaw.ExpMoments.Stmt)
    {V F : TorusField (b * N) → ℝ} (hV : HasBoundedHigherDerivs V) {c : ℝ} (hc : 0 < c)
    (hGE : ∀ z', HessianGE c (conditionalPotential b V z'))
    (S : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (hS : S.PosSemidef) {B : ℝ} (hB : ∀ x, S x x ≤ B)
    (J : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (hLaw : ∀ z', conditionalLaw b V z' =
      (multivariateGaussian (WithLp.toLp 2 (J *ᵥ z')) S).map WithLp.ofLp)
    (hF : HasBoundedHigherDerivs F) {r a K : ℝ} (ha : 0 < a)
    {w : TorusField (b * N)} (hw : ∀ x, 0 ≤ w x)
    (hdom : ∀ z xs, |derivEntry 5 F z xs| ≤ a * envGrowth r w xs z)
    (z' : TorusField N) (ys : Fin 5 → TorusSite N)
    (hcontract : ∀ T : (Fin 5 → TorusSite (b * N)) → ℝ,
      (∀ xs, |T xs| ≤ envGrowth r w xs (J *ᵥ z')) →
      |contract (fun _ => J) T ys| ≤ K) :
    |jointCumulant (conditionalLaw b V z')
      (Fin.append (fun _ : Fin 1 => F) (fun i z => (blockAvg b N *ᵥ z) (ys i)))| ≤
      (2 * Real.exp (B / 2)) * a * K := by
  let L : TorusField N →L[ℝ] TorusField (b * N) := J.mulVecLin.toContinuousLinearMap
  let μ := conditionalLaw b V z'
  let T (xs : Fin 5 → TorusSite (b * N)) := ∫ z, derivEntry 5 F z xs ∂μ
  let E := 2 * Real.exp (B / 2)
  have he : 0 < E * a := mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) ha
  have : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (conditionalLaw b V z')
    rw [hLaw]
    infer_instance
  have hi (xs : Fin 5 → TorusSite (b * N)) : Integrable (fun z => derivEntry 5 F z xs) μ := by
    obtain ⟨C, hC⟩ := hF.bounded 5 (by decide)
    let e : Fin 5 → TorusField (b * N) := fun i => Pi.single (xs i) 1
    have hcont : Continuous fun z => derivEntry 5 F z xs :=
      (ContinuousMultilinearMap.apply ℝ _ ℝ e).continuous.comp
        (hF.contDiff.continuous_iteratedFDeriv (by simp))
    apply (integrable_const (C * ∏ i, ‖e i‖)).mono' hcont.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z =>
      ((iteratedFDeriv ℝ 5 F z).le_opNorm e).trans
        (mul_le_mul_of_nonneg_right (hC z) (prod_nonneg fun _ _ => norm_nonneg _))
  have havg (x : TorusSite (b * N)) : Integrable (fun z => Real.exp |z x|) μ ∧
      (∫ z, Real.exp |z x| ∂μ) ≤ E * Real.exp |(J *ᵥ z') x| := by
    change _ ∧ (∫ z, Real.exp |z x| ∂conditionalLaw b V z') ≤ _
    simpa only [μ, hLaw, E] using ordFive_gaussian_abs_exp (J *ᵥ z') S hS x (hB x)
  have hT (xs : Fin 5 → TorusSite (b * N)) :
      |T xs| ≤ E * a * envGrowth r w xs (J *ᵥ z') :=
    ordFive_average_envelope ha.le hw xs _ (hi xs) (fun z => hdom z xs)
      (fun x => (havg x).1) (fun x => (havg x).2)
  have hv (i : Fin 5) (x : TorusSite (b * N)) :
      L (Pi.single (ys i) 1) x = J x (ys i) := by
    change (J *ᵥ Pi.single (ys i) 1) x = _
    simp
  rw [ordFive_gaussian_identity hcoarse hexp hV hc hGE S L hLaw F hF]
  simp_rw [adm_tensor_expand, hv]
  rw [integral_finsetSum _ (fun xs _ => (hi xs).const_mul _)]
  simp_rw [integral_const_mul, mul_comm (∏ i : Fin 5, _)]
  change |contract (fun _ => J) T ys| ≤ E * a * K
  have hscaled := hcontract (fun xs => T xs / (E * a)) fun xs => by
    rw [abs_div, abs_of_pos he, div_le_iff₀ he, mul_comm]
    exact hT xs
  have hscale : contract (fun _ => J) (fun xs => T xs / (E * a)) ys =
      contract (fun _ => J) T ys / (E * a) := by
    unfold contract
    rw [sum_div]
    exact sum_congr rfl fun xs _ => div_mul_eq_mul_div _ _ _
  rw [hscale, abs_div, abs_of_pos he, div_le_iff₀ he] at hscaled
  exact hscaled.trans_eq (mul_comm K (E * a))

end Phi44.Proofs
