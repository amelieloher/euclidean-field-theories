module

public import Phi44Eps.Statements.Foundations.FndB.Stationary
public import Phi44Eps.Proofs.Foundations.Reversible.Wiener.Basic
import Phi44Eps.Proofs.Foundations.DiffusionGradient.Flow
import Phi44Eps.Proofs.Foundations.DiffusionPath.ExistsUnique
import Phi44Eps.Proofs.Foundations.TwoSided.Contraction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The flow with a contraction

Paper `paper/phi44eps.tex`, line 8398. `IsStableFlow B U S c`: `S t u G` is the solution at the time `t` with the initial value `u` and the noise `G`; it keeps the law `e^{-U}`; two solutions with the same increments of the
noise approach each other at the rate `c > 0`. Such a flow exists for the energies of the statement (`exists_stableFlow`), and it has the flow property for the restarted noise (`IsStableFlow.restart`).
-/

open MeasureTheory Set
open scoped NNReal Matrix

namespace Phi44Eps.Proofs.TwoSided

open Reversible Reversible.Wiener

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The flow of the diffusion, with the contraction. -/
public structure IsStableFlow (B : Matrix X X ℝ) (U : (X → ℝ) → ℝ) (S : ℝ≥0 → (X → ℝ) → WienerPath X → X → ℝ) (c : ℝ) : Prop where
  measurable : ∀ t, Measurable fun p : (X → ℝ) × WienerPath X => S t p.1 p.2
  invariant : ∀ t, ((gibbsMeasure U).prod (wienerMeasure X)).map (fun p => S t p.1 p.2) = gibbsMeasure U
  start : ∀ u G, S 0 u G = u
  solution : ∀ u G, IsDiffusionPath B U (fun x t => G t x) fun t => S t u G
  pos : 0 < c
  contraction : ∀ (w₁ w₂ : X → ℝ≥0 → ℝ) (u v : ℝ≥0 → X → ℝ) (T : ℝ≥0), IsDiffusionPath B U w₁ u → IsDiffusionPath B U w₂ v →
    (∀ t ≤ T, ∀ x, w₁ x t - w₁ x 0 = w₂ x t - w₂ x 0) → ‖u T - v T‖ ≤ Real.exp (-c * T) * ‖u 0 - v 0‖

public theorem exists_stableFlow {B D Pbar : Matrix X X ℝ} {G : (X → ℝ) → Matrix X X ℝ} {U : (X → ℝ) → ℝ} (hD : Bᵀ * B = D) (h : IsPositivePerturbation D Pbar G U) :
    ∃ S c, IsStableFlow B U S c := by
  have hB : IsUnit B.det := by
    have h1 := h.posDef.det_pos.ne'
    rw [← hD, Matrix.det_mul] at h1
    exact isUnit_iff_ne_zero.2 (right_ne_zero_of_mul h1)
  obtain ⟨S, hS, hid, -⟩ := DiffusionGradient.exists_randomFlow hB h.energy
  obtain ⟨c, hc, hcon⟩ := exists_contraction hD h
  have hsol (u : X → ℝ) (G : WienerPath X) : S 0 u G = u ∧ IsDiffusionPath B U (fun x t => G t x) fun t => S t u G := by
    have hw (x : X) : Continuous fun s => G s x := (PiLp.continuous_apply 2 (fun _ : X => ℝ) x).comp G.continuous
    obtain ⟨v, ⟨hv0, hv⟩, -⟩ := (diffusionPathExistsUnique X B U hB h.energy.contDiff h.energy.semiconvex).2 (fun x s => G s x) hw u
    have he : v = fun t => S t u G := funext fun t => hv0 ▸ hid (fun x s => G s x) G (fun _ => rfl) v hv t
    exact ⟨(congrFun he 0).symm.trans hv0, he ▸ hv⟩
  exact ⟨S, c, fun t => hS.measurable t, hS.invariant, fun u G => (hsol u G).1, fun u G => (hsol u G).2, hc, hcon⟩

/-- A solution, seen from the time `a` on, is a solution with the shifted noise. -/
private theorem isDiffusionPath_shift {B : Matrix X X ℝ} {U : (X → ℝ) → ℝ} (hU : Continuous (diffusionDrift B U)) {w : X → ℝ≥0 → ℝ} {u : ℝ≥0 → X → ℝ} (h : IsDiffusionPath B U w u) (a : ℝ≥0) :
    IsDiffusionPath B U (fun x t => w x (a + t)) fun t => u (a + t) where
  continuous := h.continuous.comp (continuous_const.add continuous_id)
  integral_eq t x := by
    have hc : Continuous fun s : ℝ => diffusionDrift B U (u s.toNNReal) x := (continuous_apply x).comp (hU.comp (h.continuous.comp continuous_real_toNNReal))
    have h1 := h.integral_eq (a + t) x
    have h2 := h.integral_eq a x
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) 0 a) (hc.intervalIntegrable a (a + t : ℝ))
    have h4 : ∫ s in (0 : ℝ)..t, diffusionDrift B U (u (a + s.toNNReal)) x = ∫ s in (a : ℝ)..(a + t : ℝ), diffusionDrift B U (u s.toNNReal) x := by
      have h5 := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := t) (fun s : ℝ => diffusionDrift B U (u s.toNNReal) x) (a : ℝ)
      rw [add_zero] at h5
      rw [← h5]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le t.coe_nonneg] at hs
      rw [Real.toNNReal_add a.coe_nonneg hs.1, Real.toNNReal_coe]
    rw [NNReal.coe_add, ← h3] at h1
    simp only [add_zero]
    rw [h4]
    linarith only [h1, h2]

namespace IsStableFlow

variable {B : Matrix X X ℝ} {U : (X → ℝ) → ℝ} {S : ℝ≥0 → (X → ℝ) → WienerPath X → X → ℝ} {c : ℝ}

/-- Two solutions with the same increments of the noise up to the time `T`. -/
public theorem norm_sub_le (h : IsStableFlow B U S c) {G₁ G₂ : WienerPath X} {T : ℝ≥0} (hG : ∀ t ≤ T, ∀ x, G₁ t x - G₁ 0 x = G₂ t x - G₂ 0 x) (u v : X → ℝ) :
    ‖S T u G₁ - S T v G₂‖ ≤ Real.exp (-c * T) * ‖u - v‖ := by
  have h1 := h.contraction _ _ _ _ T (h.solution u G₁) (h.solution v G₂) hG
  rwa [h.start, h.start] at h1

/-- The solution at the time `T` depends only on the increments of the noise up to `T`. -/
public theorem congr_noise (h : IsStableFlow B U S c) {G₁ G₂ : WienerPath X} {T : ℝ≥0} (hG : ∀ t ≤ T, ∀ x, G₁ t x - G₁ 0 x = G₂ t x - G₂ 0 x) (u : X → ℝ) : S T u G₁ = S T u G₂ := by
  have h1 := h.norm_sub_le hG u u
  rw [sub_self, norm_zero, mul_zero] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

public theorem continuous_initial (h : IsStableFlow B U S c) (T : ℝ≥0) (G : WienerPath X) : Continuous fun u => S T u G :=
  (LipschitzWith.of_dist_le_mul (K := (Real.exp (-c * T)).toNNReal) fun u v => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos _).le]
    exact h.norm_sub_le (fun _ _ _ => rfl) u v).continuous

/-- The solution at `a + r` is the solution at `r` from the value at `a`, with the increments of the noise after `a`. -/
public theorem restart (h : IsStableFlow B U S c) (hU : Continuous (diffusionDrift B U)) {G G' : WienerPath X} (a r : ℝ≥0) (hG : ∀ t x, G (a + t) x - G a x = G' t x - G' 0 x) (u : X → ℝ) :
    S (a + r) u G = S r (S a u G) G' := by
  have h1 := h.contraction _ _ _ _ r (isDiffusionPath_shift hU (h.solution u G) a) (h.solution (S a u G) G') fun t _ x => by
    rw [add_zero]
    exact hG t x
  rw [add_zero, h.start, sub_self, norm_zero, mul_zero] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

end IsStableFlow

end Phi44Eps.Proofs.TwoSided
