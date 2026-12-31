module

public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Phi44.Statements.Foundations.Fnd.Gaussian
import Phi44.Proofs.S7b.Ord5.GaussianIdentity
import Phi44.Proofs.S7b.Adm.Calculus

/-!
# Entrywise contraction of a Gaussian expectation

In e.gauss (paper lines 1460–1463), the constant mean columns can be
taken outside the expectation. The integrals are of bounded derivative
entries.
-/

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs.Ord24

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- At every order at least two, the Gaussian cumulant of one energy
factor and the observations is the contracted averaged derivative. -/
public theorem gaussianContraction
    (hcoarse : JointCumulant.DerivCoarse.Stmt) (hexp : GibbsLaw.ExpMoments.Stmt)
    {V F : TorusField (b * N) → ℝ} (hV : HasBoundedHigherDerivs V) {c : ℝ} (hc : 0 < c)
    (hGE : ∀ z', HessianGE c (conditionalPotential b V z'))
    (S : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (J : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (hLaw : ∀ z', conditionalLaw b V z' =
      (multivariateGaussian (WithLp.toLp 2 (J *ᵥ z')) S).map WithLp.ofLp)
    (hF : HasBoundedHigherDerivs F)
    {k : ℕ} (hk : 2 ≤ k) (p : TorusField N) (ys : Fin k → TorusSite N) :
    jointCumulant (conditionalLaw b V p)
      (Fin.append (fun _ : Fin 1 => F) (fun i z => (blockAvg b N *ᵥ z) (ys i))) =
      contract (fun _ => J) (fun xs => ∫ z, derivEntry k F z xs ∂conditionalLaw b V p) ys := by
  let L : TorusField N →L[ℝ] TorusField (b * N) := J.mulVecLin.toContinuousLinearMap
  let μ := conditionalLaw b V p
  let _ : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (conditionalLaw b V p)
    rw [hLaw]
    infer_instance
  have hi (xs : Fin k → TorusSite (b * N)) : Integrable (fun z => derivEntry k F z xs) μ := by
    obtain ⟨C, hC⟩ := hF.bounded k hk
    let e : Fin k → TorusField (b * N) := fun i => Pi.single (xs i) 1
    have hcont : Continuous fun z => derivEntry k F z xs :=
      (ContinuousMultilinearMap.apply ℝ _ ℝ e).continuous.comp
        (hF.contDiff.continuous_iteratedFDeriv (by simp))
    exact (integrable_const (C * ∏ i, ‖e i‖)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ((iteratedFDeriv ℝ k F z).le_opNorm e).trans
        (mul_le_mul_of_nonneg_right (hC z) (prod_nonneg fun _ _ => norm_nonneg _)))
  have hv (i : Fin k) (x : TorusSite (b * N)) : L (Pi.single (ys i) 1) x = J x (ys i) := by
    change (J *ᵥ Pi.single (ys i) 1) x = _
    simp
  rw [ordFive_gaussian_identity hcoarse hexp hV hc hGE S L hLaw F hF]
  simp_rw [adm_tensor_expand, hv]
  rw [integral_finsetSum _ (fun xs _ => (hi xs).const_mul _)]
  simp_rw [integral_const_mul, mul_comm (∏ i : Fin k, _)]
  rfl

end Phi44.Proofs.Ord24
