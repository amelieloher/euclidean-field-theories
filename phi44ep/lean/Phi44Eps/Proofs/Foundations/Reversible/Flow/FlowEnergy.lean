module

public import Phi44Eps.Proofs.Foundations.Reversible.Energy.Potential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Energy estimates for derivative flows

The bound for the variational equation and the contraction of two solutions with the same driver.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open Set InnerProductSpace
open scoped Gradient

namespace Phi44Eps.Proofs.Reversible.Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A differentiable trajectory with `⟪v,v'⟫ ≤ -κ‖v‖²` contracts at rate
`exp(-κt)`. The sign of `κ` is unrestricted. -/
theorem semigroupFlow_norm_le_exp {v v' : ℝ → E} {κ T : ℝ} (hT : 0 ≤ T)
    (hv : ∀ t ∈ Icc 0 T, HasDerivWithinAt v (v' t) (Icc 0 T) t)
    (he : ∀ t ∈ Ioo 0 T, ⟪v t, v' t⟫_ℝ ≤ -κ * ‖v t‖ ^ 2) :
    ‖v T‖ ≤ Real.exp (-κ * T) * ‖v 0‖ := by
  let F (t : ℝ) := Real.exp (2 * κ * t) * ‖v t‖ ^ 2
  have hvC : ContinuousOn v (Icc 0 T) := fun t ht => (hv t ht).continuousWithinAt
  have hc : ContinuousOn F (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hvC.norm.pow 2)
  have hD (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt F
      (Real.exp (2 * κ * t) * (2 * κ * ‖v t‖ ^ 2 + 2 * ⟪v t, v' t⟫_ℝ)) t := by
    have hl := ((hasDerivAt_id t).const_mul (2 * κ)).exp
    have hr := ((hv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).norm_sq
    have hd := hl.mul hr
    simp only [id_eq, mul_one] at hd
    rw [show Real.exp (2 * κ * t) * (2 * κ * ‖v t‖ ^ 2 + 2 * ⟪v t, v' t⟫_ℝ) =
      Real.exp (2 * κ * t) * (2 * κ) * ‖v t‖ ^ 2 + Real.exp (2 * κ * t) * (2 * ⟪v t, v' t⟫_ℝ)
        by ring]
    exact hd
  have hm : AntitoneOn F (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hc ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hD t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hD t ht).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith only [he t ht])
  have hs : Real.exp (2 * κ * T) * ‖v T‖ ^ 2 ≤ ‖v 0‖ ^ 2 := by
    simpa only [F, mul_zero, Real.exp_zero, one_mul] using
      hm (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  have hs' := mul_le_mul_of_nonneg_left hs (Real.exp_pos (-κ * 2 * T)).le
  have hid : Real.exp (-κ * 2 * T) * Real.exp (2 * κ * T) = 1 := by
    rw [← Real.exp_add, show -κ * 2 * T + 2 * κ * T = 0 by ring, Real.exp_zero]
  rw [← mul_assoc, hid, one_mul] at hs'
  apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  rwa [mul_pow, pow_two (Real.exp _), ← Real.exp_add,
    show -κ * T + -κ * T = -κ * 2 * T by ring]

/-- The weighted operator norm in DF(iii). Self-adjointness of `ρ` permits moving it
across the inner product in the printed coercivity condition. The estimate applies
to every path and includes positive diagonal weights. -/
theorem conditionalDerivativeFlow_weightedNorm [CompleteSpace E] [FiniteDimensional ℝ E]
    {Ψ : E → ℝ} (X : ℝ → E) (A : ℝ → E →L[ℝ] E)
    (ρ : E ≃L[ℝ] E)
    (hρ : ∀ u v : E, ⟪ρ u, v⟫_ℝ = ⟪u, ρ v⟫_ℝ)
    {κ T : ℝ} (hT : 0 ≤ T)
    (hess : ∀ x u : E, κ * ‖u‖ ^ 2 ≤
      ⟪ρ u, Energy.hess Ψ x (ρ.symm u)⟫_ℝ)
    (hA₀ : A 0 = ContinuousLinearMap.id ℝ E)
    (hA : ∀ t ∈ Icc 0 T, HasDerivWithinAt A
      (-(Energy.hess Ψ (X t)).comp (A t)) (Icc 0 T) t) :
    ‖ρ.toContinuousLinearMap.comp ((A T).comp ρ.symm.toContinuousLinearMap)‖ ≤
      Real.exp (-κ * T) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro u
  let v (t : ℝ) := ρ (A t (ρ.symm u))
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt v (-(ρ (Energy.hess Ψ (X t) (ρ.symm (v t))))) (Icc 0 T) t := by
    refine (ρ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
      ((hA t ht).clm_apply (hasDerivWithinAt_const t (Icc 0 T) (ρ.symm u)))).congr_deriv ?_
    simp only [neg_apply, ContinuousLinearMap.comp_apply, map_zero, add_zero,
      ContinuousLinearEquiv.coe_coe, map_neg, v, ContinuousLinearEquiv.symm_apply_apply]
  have henergy (t : ℝ) (_ : t ∈ Ioo 0 T) :
      ⟪v t, -(ρ (Energy.hess Ψ (X t) (ρ.symm (v t))))⟫_ℝ ≤ -κ * ‖v t‖ ^ 2 := by
    rw [inner_neg_right, ← hρ]
    linarith only [hess (X t) (v t)]
  have h := semigroupFlow_norm_le_exp hT hd henergy
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, v, hA₀,
    ContinuousLinearMap.id_apply, ContinuousLinearEquiv.apply_symm_apply] using h

/-- A lower Hessian bound implies the one-sided Lipschitz bound for the negative gradient.
The constant is suitable for common-noise comparison of two trajectories. -/
theorem semigroupHessian_gradient_sub [CompleteSpace E] [FiniteDimensional ℝ E]
    {Ψ : E → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    {κ : ℝ} (hκ : ∀ x u : E, κ * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)
    (x y : E) : κ * ‖x - y‖ ^ 2 ≤ ⟪x - y, ∇ Ψ x - ∇ Ψ y⟫_ℝ := by
  let d := x - y
  let z (t : ℝ) := y + t • d
  let F (t : ℝ) := ⟪d, ∇ Ψ (z t)⟫_ℝ - (κ * ‖d‖ ^ 2) * t
  have hD (t : ℝ) : HasDerivAt F
      (⟪d, Energy.hess Ψ (z t) d⟫_ℝ - κ * ‖d‖ ^ 2) t := by
    have hz : HasDerivAt z d t := by
      have hz := (hasDerivAt_const t y).add ((hasDerivAt_id t).smul_const d)
      have he : z = (fun _ : ℝ => y) + fun s => id s • d := by
        funext s
        simp only [z, Pi.add_apply, id_eq]
      rw [he]
      simpa only [zero_add, one_smul] using hz
    have h := ((Energy.contDiff_gradient hΨ (m := 1) (by norm_num)).differentiable
      (by norm_num) (z t)).hasFDerivAt.comp_hasDerivAt t hz
    have he : F = (fun s => ⟪d, (∇ Ψ ∘ z) s⟫_ℝ) - fun s => κ * ‖d‖ ^ 2 * id s := by
      funext s
      simp only [F, Pi.sub_apply, Function.comp_apply, id_eq]
    rw [he]
    simpa only [Energy.hess, inner_zero_left, add_zero, mul_one] using
      (((hasDerivAt_const t d).inner ℝ h).sub ((hasDerivAt_id t).const_mul (κ * ‖d‖ ^ 2)))
  have hm := monotone_of_hasDerivAt_nonneg hD fun t => sub_nonneg.mpr (hκ (z t) d)
  have he := hm (show (0 : ℝ) ≤ 1 by norm_num)
  have hz : z 1 = x := by simp [z, d]
  simp only [F, hz, mul_one, mul_zero, sub_zero, show z 0 = y by simp [z]] at he
  rw [inner_sub_right]
  exact le_sub_comm.mp he

/-- Two trajectories driven by the same additive signal contract according to the
one-sided Hessian bound. The derivatives here are those of the paths after
subtracting the common signal. -/
theorem semigroupSynchronous_norm_le [CompleteSpace E] [FiniteDimensional ℝ E]
    {Ψ : E → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    {κ : ℝ} (hκ : ∀ x u : E, κ * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)
    {T : ℝ} (hT : 0 ≤ T) (w y z : ℝ → E)
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (-∇ Ψ (y t + w t)) (Icc 0 T) t)
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (-∇ Ψ (z t + w t)) (Icc 0 T) t) :
    ‖y T - z T‖ ≤ Real.exp (-κ * T) * ‖y 0 - z 0‖ := by
  apply semigroupFlow_norm_le_exp hT (fun t ht => (hy t ht).sub (hz t ht))
  intro t _
  have h := semigroupHessian_gradient_sub hΨ hκ (y t + w t) (z t + w t)
  rw [show y t + w t - (z t + w t) = y t - z t by abel] at h
  change ⟪y t - z t, -∇ Ψ (y t + w t) - -∇ Ψ (z t + w t)⟫_ℝ ≤ _
  rw [show -∇ Ψ (y t + w t) - -∇ Ψ (z t + w t) =
    -(∇ Ψ (y t + w t) - ∇ Ψ (z t + w t)) by abel, inner_neg_right]
  simp only [Pi.sub_apply]
  linarith only [h]

end Phi44Eps.Proofs.Reversible.Flow
