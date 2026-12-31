module

public import SigmaModel.Proofs.Lift.Uncut.WordGerm
public import SigmaModel.Proofs.Tools.History.RotationDerivative
public import SigmaModel.Proofs.Lift.Growth.WordBounds
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! PinSourceDivergence, L4436–L4453. Local smooth extensions and rotation
derivatives of traces. The extension argument adapts LocNear.extend_at
in SigmaModel/Proofs/Loc/Near/Ambient.lean to arbitrary smoothness order. -/

public section

namespace SigmaModel.PinSourceDivergenceProof

open Bg Filter
open scoped Topology

/-- Extend a smooth germ to the whole finite-dimensional ambient space. -/
theorem extend_smooth_germ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {f : V → ℝ} {x : V}
    {s : Set V} (hs : s ∈ 𝓝 x) (hfs : ContDiffOn ℝ (⊤ : ENat) f s) :
    ∃ g : V → ℝ, ContDiff ℝ (⊤ : ENat) g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp hs
  let χ : ContDiffBump x := ⟨R / 2, R, by positivity, by linarith⟩
  let a : V → V := fun y => x + χ y • (y - x)
  have ha : ContDiff ℝ (⊤ : ENat) a := contDiff_const.add
    (χ.contDiff.smul (contDiff_id.sub contDiff_const))
  have ham (y : V) : a y ∈ Metric.ball x R := by
    rw [Metric.mem_ball, dist_eq_norm, show a y - x = χ y • (y - x) by simp [a]]
    by_cases hy : y ∈ Metric.ball x R
    · have h := (norm_smul_le (χ y) (y - x)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (by
          rw [Real.norm_of_nonneg χ.nonneg]
          exact χ.le_one))
      exact h.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
    · have hzero : χ y = 0 := Function.notMem_support.mp (by simpa only [χ.support_eq] using hy)
      simpa [hzero] using hR
  refine ⟨f ∘ a, contDiff_iff_contDiffAt.mpr fun y => ?_, ?_⟩
  · exact ((hfs.mono hsub).contDiffAt (Metric.isOpen_ball.mem_nhds (ham y))).comp y
      ha.contDiffAt
  · have hx : x ∈ Metric.ball x χ.rIn := Metric.mem_ball_self χ.rIn_pos
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    simp only [Function.comp_apply, a, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy),
      one_smul]
    congr 1
    abel

/-- A basis rotation derivative only sees the germ on the spin product. -/
theorem basisDeriv_germ {X : Type} [Fintype X] {n : ℕ} (a : LiftLabel X n)
    (q : Config X n) {F : Config X n → ℝ} {G : (X → Amb n) → ℝ}
    (he : ∀ᶠ v in 𝓝 q, G (ambientConfig v) = F v) (hG : Differentiable ℝ G) :
    liftBasisDeriv a F q = by
      classical
      exact rotDeriv a.1 (planeGenerator a.2) G (ambientConfig q) := by
  classical
  unfold liftBasisDeriv
  rw [LiftUncutSmoothProof.local_ambient_word _ ?_ q G F he]
  · exact Tools.liftBasisDeriv_eq_rotDeriv a hG q
  · intro b hb
    simp only [List.mem_singleton] at hb
    subst b
    exact LiftGrowth.plane_unit a.2

/-- Two functions agreeing near a spin configuration have the same basis derivative. -/
theorem basisDeriv_congr {X : Type} [Fintype X] {n : ℕ} (a : LiftLabel X n)
    (q : Config X n) {F G : Config X n → ℝ} (he : F =ᶠ[𝓝 q] G) :
    liftBasisDeriv a F q = liftBasisDeriv a G q := by
  let w : LocWord X n := [(a.1, planeGenerator a.2)]
  have hw : w.IsUnit := by
    intro b hb
    simp only [w, List.mem_singleton] at hb
    subst b
    exact LiftGrowth.plane_unit a.2
  let ψ := fun t => locSpinFlow w t q
  have hψA : Continuous (fun t => ambientConfig (ψ t)) := by
    simp only [ψ, LocNear.spin_flow_ambient w hw]
    exact (LocNear.smooth_ambient_flow w 0).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hψ : Continuous ψ := by
    refine continuous_pi fun i => continuous_induced_rng.mpr ?_
    exact (continuous_apply i).comp hψA
  have h0 : ψ 0 = q := by
    funext i
    exact Subtype.ext (congrFun (LocNear.zero_ambient_flow w hw q) i)
  have ht : Tendsto ψ (𝓝 0) (𝓝 q) := h0 ▸ hψ.continuousAt.tendsto
  have h := (he.comp_tendsto ht).iteratedFDeriv ℝ w.length
  exact congrArg (fun A => A (fun j => Pi.single j 1)) h.eq_of_nhds

section Joint

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

omit [Fintype Y] in
theorem leftDerivative_eventuallyEq (a : LiftLabel X n)
    {p : Config X n × Config Y n} {F G : Config X n → Config Y n → ℝ}
    (he : Function.uncurry F =ᶠ[𝓝 p] Function.uncurry G) :
    (fun v : Config X n × Config Y n => liftBasisDeriv a (fun q => F q v.2) v.1)
      =ᶠ[𝓝 p]
    (fun v : Config X n × Config Y n => liftBasisDeriv a (fun q => G q v.2) v.1) := by
  filter_upwards [he.eventuallyEq_nhds] with v hv
  apply basisDeriv_congr
  exact hv.comp_tendsto (continuousAt_id.prodMk continuousAt_const).tendsto

omit [Fintype X] in
theorem rightDerivative_eventuallyEq (a : LiftLabel Y n)
    {p : Config X n × Config Y n} {F G : Config X n → Config Y n → ℝ}
    (he : Function.uncurry F =ᶠ[𝓝 p] Function.uncurry G) :
    (fun v : Config X n × Config Y n => liftBasisDeriv a (F v.1) v.2)
      =ᶠ[𝓝 p]
    (fun v : Config X n × Config Y n => liftBasisDeriv a (G v.1) v.2) := by
  filter_upwards [he.eventuallyEq_nhds] with v hv
  apply basisDeriv_congr
  exact hv.comp_tendsto (continuousAt_const.prodMk continuousAt_id).tendsto

end Joint

end SigmaModel.PinSourceDivergenceProof
