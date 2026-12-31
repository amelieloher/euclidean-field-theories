module

public import Phi44.Defs.S7b.ModeShift
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.Ring

/-!
# Mixtures for the Gaussian interpolation in Proposition 7.13

Paper lines 1412–1417 and 1453. The Gaussian endpoint is a mixture
of the quadratic components at zero and at the mode. The interpolation
to the shifted energy stays in the same class and is stationary at zero.
-/

open scoped Matrix

namespace Phi44.Proofs

variable {N b m : ℕ} [NeZero b] [NeZero N] {K : AdmConstants} {ε ε₀ : ℝ}

private theorem ordFive_mixture_component {V : TorusField N → ℝ}
    (hV : IsMixtureComponent K b m N ε₀ V) : IsMixture K b m N ε₀ V :=
  ⟨0, by
    simp only [add_zero]
    exact subset_convexHull ℝ {G | IsMixtureComponent K b m N ε₀ G} hV⟩

/-- An admissible energy is a mixture, using the shift with zero displacement
and zero linear term. -/
public theorem ordFive_mixture_base {H : TorusField N → ℝ}
    (hε : ε ≤ ε₀) (hH : IsStepAdmissible K b m N ε H) :
    IsMixture K b m N ε₀ H := by
  exact ordFive_mixture_component (by
    simpa only [add_zero, zero_dotProduct, sub_zero] using
      IsMixtureComponent.shifted H ε 0 0 hε hH)

/-- Mixtures are closed under affine interpolation on the unit interval. -/
public theorem ordFive_mixture_convex {V W : TorusField N → ℝ}
    (hV : IsMixture K b m N ε₀ V) (hW : IsMixture K b m N ε₀ W) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsMixture K b m N ε₀ (fun x => (1 - t) * V x + t * W x) := by
  obtain ⟨a, ha⟩ := hV
  obtain ⟨d, hd⟩ := hW
  refine ⟨(1 - t) * a + t * d, ?_⟩
  have hc := (convex_convexHull ℝ {G | IsMixtureComponent K b m N ε₀ G}) ha hd
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  convert hc using 1
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The quadratic part (Q_u) of the even mixture, paper line 1453. -/
@[expose] public noncomputable def ordFiveQuadratic {N : ℕ} [NeZero N]
    (H : TorusField N → ℝ) (φ : TorusField N) (u : ℝ) (x : TorusField N) : ℝ :=
  (1 - u) * (1 / 2 * (x ⬝ᵥ (hessian H 0 *ᵥ x))) + u * (1 / 2 * (x ⬝ᵥ (hessian H φ *ᵥ x)))

/-- (Q_u) is a mixture of the quadratic parts of the same input energy. -/
public theorem ordFive_mixture_quadratic {H : TorusField N → ℝ}
    (hε : ε ≤ ε₀) (hH : IsStepAdmissible K b m N ε H) (φ : TorusField N)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    IsMixture K b m N ε₀ (ordFiveQuadratic H φ u) :=
  ordFive_mixture_convex
    (ordFive_mixture_component (IsMixtureComponent.quadratic H ε 0 hε hH))
    (ordFive_mixture_component (IsMixtureComponent.quadratic H ε φ hε hH)) hu

private theorem ordFive_quadratic_fderiv_zero (A : Matrix (TorusSite N) (TorusSite N) ℝ) :
    HasFDerivAt (fun x : TorusField N => 1 / 2 * (x ⬝ᵥ (A *ᵥ x))) (0 : TorusField N →L[ℝ] ℝ) 0 := by
  let L (y : TorusSite N) : TorusField N →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj y).comp A.mulVecLin.toContinuousLinearMap
  have h (y : TorusSite N) : HasFDerivAt
      (fun x : TorusField N => x y * L y x) (0 : TorusField N →L[ℝ] ℝ) 0 := by
    simpa only [Pi.zero_apply, ContinuousLinearMap.proj_apply, map_zero, zero_smul, add_zero] using
      ((ContinuousLinearMap.proj y).hasFDerivAt (x := (0 : TorusField N))).fun_mul
        ((L y).hasFDerivAt (x := (0 : TorusField N)))
  have hsum : HasFDerivAt (fun x : TorusField N => ∑ y, x y * L y x) (0 : TorusField N →L[ℝ] ℝ) 0 := by
    simpa only [Finset.sum_const_zero] using HasFDerivAt.fun_sum (u := Finset.univ) (fun y _ => h y)
  simpa only [smul_zero, L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, dotProduct] using
    hsum.const_mul (1 / 2 : ℝ)

/-- The quadratic mixture has zero first derivative at zero. -/
public theorem ordFive_stationary_quadratic (H : TorusField N → ℝ) (φ : TorusField N) (u : ℝ) :
    HasFDerivAt (ordFiveQuadratic H φ u) (0 : TorusField N →L[ℝ] ℝ) 0 := by
  unfold ordFiveQuadratic
  simpa only [smul_zero, add_zero] using
    ((ordFive_quadratic_fderiv_zero (hessian H 0)).const_mul (1 - u)).fun_add
      ((ordFive_quadratic_fderiv_zero (hessian H φ)).const_mul u)

end Phi44.Proofs
