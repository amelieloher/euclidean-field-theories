module

public import KPZ.Defs.Plane
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The Laplacian is nonpositive at a local maximum

For a `C²` function `f` of the plane with a local maximum at `x₀`: `∇f(x₀) = 0` (Fermat) and
`Δf(x₀) ≤ 0`. The second statement reduces, along the coordinate directions, to the one-variable
fact that `g''(0) ≤ 0` at a local maximum `0` of a `C²` function `g` (if `g''(0) > 0` then `g' > 0`
on a right neighbourhood `(0, ε)`, so `g` increases there, against the maximum).
-/

public section

open Filter Set
open scoped Topology Laplacian

namespace KPZ.Foundations.Tools

theorem deriv_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hmax : IsLocalMax g 0) :
    deriv (deriv g) 0 ≤ 0 := by
  by_contra hpos
  replace hpos := not_le.1 hpos
  have hder : deriv g 0 = 0 := hmax.deriv_eq_zero
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := deriv g) (x₀ := 0) hpos hder
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), g x ≤ g 0 ∧ 0 < deriv g x := by
    have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), g x ≤ g 0 := nhdsWithin_le_nhds hmax
    have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < deriv g x := by
      filter_upwards [nhdsWithin_le_nhds hsign, self_mem_nhdsWithin] with x hx hx0
      have : SignType.sign (x - 0) = 1 := by
        rw [sub_zero]; exact sign_pos hx0
      rw [this] at hx
      exact sign_eq_one_iff.1 hx
    exact h1.and h2
  obtain ⟨ε, hε, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  have hε' : 0 < ε := hε
  set x₁ := ε / 2 with hx₁
  have hx₁pos : 0 < x₁ := by simp only [hx₁]; positivity
  have hx₁ε : x₁ < ε := by simp only [hx₁]; linarith
  have hmono : StrictMonoOn g (Icc 0 x₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x₁) hg.continuous.continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    exact (hsub ⟨hx.1, hx.2.trans hx₁ε⟩).2
  have := hmono (left_mem_Icc.2 hx₁pos.le) (right_mem_Icc.2 hx₁pos.le) hx₁pos
  exact absurd (hsub ⟨hx₁pos, hx₁ε⟩).1 (not_le.2 this)

theorem iteratedFDeriv_two_diag {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (x e : Plane) :
    iteratedFDeriv ℝ 2 f x ![e, e] = deriv (deriv fun s : ℝ => f (x + s • e)) 0 := by
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hdf1 : Differentiable ℝ (fderiv ℝ f) := hf1.differentiable (by norm_num)
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • e) e s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const e).const_add x
  have h1 : (deriv fun s : ℝ => f (x + s • e)) = fun s => fderiv ℝ f (x + s • e) e := by
    funext s
    exact ((hdf (x + s • e)).hasFDerivAt.comp_hasDerivAt s (hline s)).deriv
  rw [h1, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • e)) (fderiv ℝ (fderiv ℝ f) x e) 0 := by
    have := (hdf1 (x + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hline 0)
    simp only [zero_smul, add_zero] at this
    exact this
  have h3 := h2.clm_apply (hasDerivAt_const (0 : ℝ) e)
  simpa using h3.deriv.symm

theorem laplacian_nonpos_of_isLocalMax {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) {x : Plane}
    (hmax : IsLocalMax f x) : Δ f x ≤ 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  refine Finset.sum_nonpos fun i _ => ?_
  rw [iteratedFDeriv_two_diag hf]
  refine deriv_deriv_nonpos_of_isLocalMax ?_ ?_
  · exact hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  · have hc : Continuous fun s : ℝ => x + s • (EuclideanSpace.basisFun (Fin 2) ℝ) i := by fun_prop
    exact IsLocalMax.comp_continuous (g := fun s : ℝ => x + s • (EuclideanSpace.basisFun (Fin 2) ℝ) i)
      (b := 0) (by simpa using hmax) hc.continuousAt

end KPZ.Foundations.Tools
