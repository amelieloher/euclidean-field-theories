module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import YMFlow.Lib.Taylor.Taylor02

/-!
# l.fixedfield, helper: nested derivatives in two real variables

`∂_s∂_τ H(s,τ) = D²H(0)[e₁,e₂]` for `H` of class `C²` near `0` (`nested_fd2`), hence the order of the two
derivatives does not matter (`nested_swap`); a summand not depending on the inner variable drops out
(`nested_drop`); the mixed derivative of `Q ∘ L` for a linear `L` (`fd2_line`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

open YMFlow.Lib.Taylor (iteratedFDeriv_comp_clm_at)

namespace YMFlow.M2.Proofs.FixedField.S4

theorem fderiv_apply_const {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → E →L[ℝ] F} {x : E} (hf : DifferentiableAt ℝ f x) (v w : E) :
    fderiv ℝ (fun y => f y v) x w = fderiv ℝ f x w v := by
  rw [fderiv_clm_apply hf (differentiableAt_const v)]
  simp

/-- `∂_s∂_τ H(s,τ)|₀ = D²H(0)[e₁,e₂]`. -/
theorem nested_fd2 {H : ℝ × ℝ → ℝ} (hH : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ 2 H x) :
    deriv (fun s => deriv (fun τ => H (s, τ)) 0) 0 = fderiv ℝ (fderiv ℝ H) 0 (1, 0) (0, 1) := by
  have hs : ∀ᶠ s in 𝓝 (0 : ℝ), deriv (fun τ => H (s, τ)) 0 = fderiv ℝ H (s, 0) ((0 : ℝ), (1 : ℝ)) := by
    have hc : Tendsto (fun s : ℝ => ((s, (0 : ℝ)) : ℝ × ℝ)) (𝓝 0) (𝓝 0) := by
      have : Continuous (fun s : ℝ => ((s, (0 : ℝ)) : ℝ × ℝ)) := by fun_prop
      exact this.tendsto 0
    filter_upwards [hc.eventually hH] with s hs
    have hd : HasFDerivAt H (fderiv ℝ H (s, 0)) (s, (0 : ℝ)) :=
      (hs.differentiableAt (by norm_num)).hasFDerivAt
    have hl : HasDerivAt (fun τ : ℝ => ((s, τ) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' 0)
    exact (hd.comp_hasDerivAt (0 : ℝ) hl).deriv
  rw [Filter.EventuallyEq.deriv_eq (show (fun s => deriv (fun τ => H (s, τ)) 0) =ᶠ[𝓝 0]
    fun s => fderiv ℝ H (s, 0) ((0 : ℝ), (1 : ℝ)) from hs)]
  have h0 := hH.self_of_nhds
  have hD : DifferentiableAt ℝ (fderiv ℝ H) (0 : ℝ × ℝ) :=
    (h0.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hF : DifferentiableAt ℝ (fun x => fderiv ℝ H x ((0 : ℝ), (1 : ℝ))) (0 : ℝ × ℝ) :=
    hD.clm_apply (differentiableAt_const _)
  have hl : HasDerivAt (fun s : ℝ => ((s, (0 : ℝ)) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) 0 :=
    (hasDerivAt_id' 0).prodMk (hasDerivAt_const _ _)
  have h1 := (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((s, (0 : ℝ)) : ℝ × ℝ)) (0 : ℝ)
    hF.hasFDerivAt hl).deriv
  rw [show (fun s => fderiv ℝ H (s, 0) ((0 : ℝ), (1 : ℝ))) =
    (fun x => fderiv ℝ H x ((0 : ℝ), (1 : ℝ))) ∘ fun s : ℝ => ((s, (0 : ℝ)) : ℝ × ℝ) from rfl, h1]
  exact fderiv_apply_const hD _ _

/-- The second derivative of `Q ∘ L` for a linear `L`. -/
theorem fd2_comp_clm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Q : F → ℝ} (L : E →L[ℝ] F) {x : E} (hQ : ContDiffAt ℝ 2 Q (L x)) (v w : E) :
    fderiv ℝ (fderiv ℝ (Q ∘ L)) x v w = fderiv ℝ (fderiv ℝ Q) (L x) (L v) (L w) := by
  have h := iteratedFDeriv_comp_clm_at L hQ (le_refl 2)
  have h2 := congrArg (fun M => M ![v, w]) h
  simp only [iteratedFDeriv_two_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply] at h2
  simpa using h2

/-- The order of the two derivatives does not matter. -/
theorem nested_swap {H : ℝ × ℝ → ℝ} (hH : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ 2 H x) :
    deriv (fun τ => deriv (fun s => H (s, τ)) 0) 0 = deriv (fun s => deriv (fun τ => H (s, τ)) 0) 0 := by
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hL : ∀ x, L x = (x.2, x.1) := fun x => rfl
  have hH' : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ 2 (H ∘ L) x := by
    have hc : Tendsto L (𝓝 0) (𝓝 0) := by
      have := L.continuous.tendsto 0
      rwa [map_zero] at this
    filter_upwards [hc.eventually (hH.eventually_nhds)] with x hx
    exact hx.self_of_nhds.comp x L.contDiff.contDiffAt
  have h1 := nested_fd2 hH'
  have h2 := nested_fd2 hH
  simp only [Function.comp_apply, hL] at h1
  rw [h1, h2, fd2_comp_clm L (by rw [map_zero]; exact hH.self_of_nhds), map_zero, hL, hL]
  exact (hH.self_of_nhds.isSymmSndFDerivAt (by simp)).eq _ _

/-- A summand which does not depend on the inner variable drops out of the nested derivative. -/
theorem nested_drop (A : ℝ → ℝ) (R : ℝ × ℝ → ℝ) {H : ℝ × ℝ → ℝ}
    (hH : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), H x = A x.1 + R x) :
    deriv (fun τ => deriv (fun s => H (τ, s)) 0) 0 = deriv (fun τ => deriv (fun s => R (τ, s)) 0) 0 := by
  have h0 : ∀ᶠ x in 𝓝 ((0 : ℝ), (0 : ℝ)), H x = A x.1 + R x := hH
  rw [nhds_prod_eq] at h0
  have h1 := h0.curry
  have h2 : (fun τ => deriv (fun s => H (τ, s)) 0) =ᶠ[𝓝 0] fun τ => deriv (fun s => R (τ, s)) 0 := by
    filter_upwards [h1] with τ hτ
    rw [Filter.EventuallyEq.deriv_eq (show (fun s => H (τ, s)) =ᶠ[𝓝 0] fun s => A τ + R (τ, s) from hτ)]
    exact deriv_const_add _
  exact h2.deriv_eq

/-- A function of the outer variable alone has nested derivative `0`. -/
theorem nested_outer (A B : ℝ → ℝ) {H : ℝ × ℝ → ℝ} (hH : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), H x = A x.1 + B x.2) :
    deriv (fun τ => deriv (fun s => H (τ, s)) 0) 0 = 0 := by
  rw [nested_drop A (fun x => B x.2) hH]
  simp

end YMFlow.M2.Proofs.FixedField.S4
