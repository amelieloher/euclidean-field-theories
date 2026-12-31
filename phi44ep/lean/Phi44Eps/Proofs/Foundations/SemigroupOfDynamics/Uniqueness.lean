module

public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# Uniqueness of the evolution of a resolvent

Let `R = κ(κ - 𝓛)⁻¹` be the resolvent of a nonpositive self-adjoint operator `𝓛`. A curve `w` with `w' = 𝓛 w` satisfies `(R w)' = -κ (1 - R) w`, an equation in which only bounded operators occur. If it
holds against every vector and `w(0) = 0`, then `‖R w‖²` does not increase, since `⟨R x, x - R x⟩ ≥ 0`; so `R w = 0`. This replaces the uniqueness of the Laplace transform.

Background for paper `paper/phi44eps.tex`, lines 5673, 8106.
-/

public section

open Set Filter
open scoped Topology InnerProductSpace

namespace Phi44Eps.Proofs.SemigroupOfDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A curve which starts at `0` and satisfies `(R w)' = -κ (1 - R) w` weakly is annihilated by `R`. -/
theorem resolvent_apply_eq_zero {R : H →L[ℝ] H} {κ : ℝ} (hκ : 0 < κ) (hs : ∀ x y, ⟪x, R y⟫_ℝ = ⟪R x, y⟫_ℝ) (hp : ∀ x, 0 ≤ ⟪R x, x - R x⟫_ℝ) {w : ℝ → H}
    (hc : ContinuousOn w (Ici 0)) (h0 : w 0 = 0) (hd : ∀ h, ∀ t : ℝ, 0 < t → HasDerivAt (fun s => ⟪R h, w s⟫_ℝ) (-κ * ⟪h - R h, w t⟫_ℝ) t) {t : ℝ} (ht : 0 ≤ t) : R (w t) = 0 := by
  -- the curve, continued by its value at `0`
  let w' : ℝ → H := fun s => w (max s 0)
  have hc' : Continuous w' := hc.comp_continuous (continuous_id.max continuous_const) fun s => le_max_right s 0
  have hw' {s : ℝ} (h : 0 ≤ s) : w' s = w s := by simp only [w', max_eq_left h]
  let D : ℝ → H := fun s => κ • (w' s - R (w' s))
  have hD : Continuous D := (hc'.sub (R.continuous.comp hc')).const_smul κ
  let I : ℝ → H := fun s => ∫ r in (0 : ℝ)..s, D r
  have hI (s : ℝ) : HasDerivAt I (D s) s := hD.integral_hasStrictDerivAt 0 s |>.hasDerivAt
  have hIc : Continuous I := continuous_iff_continuousAt.2 fun s => (hI s).continuousAt
  -- the integrated equation
  have key {s : ℝ} (h : 0 ≤ s) : R (w' s) = -I s := by
    refine eq_neg_of_add_eq_zero_left (ext_inner_left ℝ fun x => ?_)
    let G : ℝ → ℝ := fun r => ⟪x, R (w' r) + I r⟫_ℝ
    have hG : Continuous G := continuous_const.inner ((R.continuous.comp hc').add hIc)
    have hGd (r : ℝ) (hr : 0 < r) : HasDerivAt G 0 r := by
      have h1 : HasDerivAt (fun q => ⟪R x, w' q⟫_ℝ) (-κ * ⟪x - R x, w r⟫_ℝ) r :=
        (hd x r hr).congr_of_eventuallyEq ((lt_mem_nhds hr).mono fun q hq => by beta_reduce; rw [hw' hq.le])
      have h2 : HasDerivAt (fun q => ⟪x, I q⟫_ℝ) ⟪x, D r⟫_ℝ r := by
        simpa using (hasDerivAt_const r x).inner ℝ (hI r)
      have h3 := h1.add h2
      have e : -κ * ⟪x - R x, w r⟫_ℝ + ⟪x, D r⟫_ℝ = 0 := by
        simp only [D, hw' hr.le, real_inner_smul_right, inner_sub_left, inner_sub_right, hs]
        ring
      rw [e] at h3
      refine h3.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
      simp only [G, inner_add_right, hs, Pi.add_apply]
    have hmono : ∀ r ∈ Ici (0 : ℝ), G r = G 0 := by
      have hdif : DifferentiableOn ℝ G (interior (Ici 0)) := fun r hr => by
        rw [interior_Ici] at hr
        exact (hGd r hr).differentiableAt.differentiableWithinAt
      have hz : ∀ r ∈ interior (Ici (0 : ℝ)), deriv G r = 0 := fun r hr => by
        rw [interior_Ici] at hr
        exact (hGd r hr).deriv
      have a1 := antitoneOn_of_deriv_nonpos (convex_Ici 0) hG.continuousOn hdif fun r hr => (hz r hr).le
      have a2 := monotoneOn_of_deriv_nonneg (convex_Ici 0) hG.continuousOn hdif fun r hr => (hz r hr).ge
      exact fun r hr => le_antisymm (a1 self_mem_Ici hr hr) (a2 self_mem_Ici hr hr)
    have h00 : G 0 = 0 := by simp [G, I, w', h0]
    rw [inner_zero_right]
    exact (hmono s h).trans h00
  -- the energy
  let N : ℝ → ℝ := fun s => ‖I s‖ ^ 2
  have hNd (s : ℝ) : HasDerivAt N (2 * ⟪I s, D s⟫_ℝ) s := (hI s).norm_sq
  have hN : AntitoneOn N (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (hIc.norm.pow 2).continuousOn (fun s _ => (hNd s).differentiableAt.differentiableWithinAt) fun s hs' => ?_
    rw [interior_Ici] at hs'
    have e : I s = -R (w' s) := by rw [key (le_of_lt hs'), neg_neg]
    rw [(hNd s).deriv, e, inner_neg_left, real_inner_smul_right]
    have := mul_nonneg hκ.le (hp (w' s))
    linarith only [this]
  have hle := hN self_mem_Ici ht ht
  have hN0 : N 0 = 0 := by simp [N, I]
  have hIt : I t = 0 := by
    have : ‖I t‖ ^ 2 = 0 := le_antisymm (hle.trans_eq hN0) (sq_nonneg _)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  rw [← hw' ht, key ht, hIt, neg_zero]

end Phi44Eps.Proofs.SemigroupOfDynamics
