module

public import SigmaModel.Proofs.Step.Orbit.Composition
public import SigmaModel.Defs.Exp.Step

/-! Order-dependent bounds in the fixed-pole graph chart, for L1818 and L1859–L1862. -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore Filter
open scoped Topology

/-- The fixed graph chart has uniform geometric derivative bounds on a smaller tangent ball.
The linear input can carry arbitrary coordinate weights. -/
theorem fixed_graph_chart (n r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
      (e : Sph n) (L : D →L[ℝ] Amb n) (x : D),
      (∀ z, inner ℝ (e : Amb n) (L z) = 0) → ‖L x‖ ≤ 1 / 2 →
        ContDiffAt ℝ r (fun z => (chartSpin e (L z) : Amb n)) x ∧
        ∀ j ≤ r, ‖iteratedFDeriv ℝ j (fun z => (chartSpin e (L z) : Amb n)) x‖ ≤
          C * ‖L‖ ^ j := by
  let K := Metric.closedBall (0 : Amb n) 1 ×ˢ Metric.closedBall (0 : Amb n) (1 / 2)
  let g : Amb n × Amb n → Amb n := fun p => √(1 - ‖p.2‖ ^ 2) • p.1 + p.2
  have hg (p : Amb n × Amb n) (hp : p ∈ K) : ContDiffAt ℝ r g p := by
    have hp' : ‖p.2‖ ≤ 1 / 2 := by simpa [K, Metric.mem_closedBall] using hp.2
    have hpos : 0 < 1 - ‖p.2‖ ^ 2 := by nlinarith [norm_nonneg p.2]
    exact ((contDiffAt_const.sub (contDiffAt_snd.norm_sq ℝ)).sqrt hpos.ne').smul
      contDiffAt_fst |>.add contDiffAt_snd
  obtain ⟨B, hB, hb⟩ := JetAt.compact ((isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _)) hg
  have hfac : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  refine ⟨r.factorial * B, one_le_mul_of_one_le_of_one_le hfac hB, ?_⟩
  intro D _ _ e L x htan hL
  let f : D → Amb n × Amb n := fun z => (e, L z)
  let M : D →L[ℝ] Amb n × Amb n := (0 : D →L[ℝ] Amb n).prod L
  have hM : ‖M‖ ≤ ‖L‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    apply max_le
    · simp [M]
      positivity
    · exact L.le_opNorm y
  have he : f = (M : D → Amb n × Amb n) + fun _ => ((e : Amb n), (0 : Amb n)) := by
    funext y
    simp [f, M]
  have hf : ContDiffAt ℝ r f x := contDiffAt_const.prodMk L.contDiff.contDiffAt
  have hfd (j : ℕ) (hj : j ≤ r) (hjp : 0 < j) :
      ‖iteratedFDeriv ℝ j f x‖ ≤ ‖L‖ ^ j := by
    rw [he, iteratedFDeriv_add_apply M.contDiff.contDiffAt contDiffAt_const,
      iteratedFDeriv_const_of_ne hjp.ne', Pi.zero_apply, add_zero]
    cases j with
    | zero => omega
    | succ j =>
      rw [← norm_iteratedFDeriv_fderiv,
        show fderiv ℝ (⇑M) = fun _ => M from funext fun _ => M.fderiv]
      cases j with
      | zero => simpa [norm_iteratedFDeriv_zero] using hM
      | succ j => simp [iteratedFDeriv_succ_const]
  have hfx : f x ∈ K := ⟨by simp [f], by simpa [f, Metric.mem_closedBall] using hL⟩
  have hgx := hb _ hfx
  have hcomp := JetAt.comp_geometric hf hgx hfd
  have hfun : (fun z => (chartSpin e (L z) : Amb n)) =ᶠ[𝓝 x] g ∘ f := by
    filter_upwards [L.continuous.continuousAt.norm.eventually_lt continuousAt_const
      (show ‖L x‖ < 1 by linarith)] with z hz
    have htz : tang (e : Amb n) (L z) = L z := by simp [tang, htan]
    rw [chartSpin, dite_eq_left (by simpa only [htz] using hz.le)]
    simp [htz, g, f]
  refine ⟨(hgx.smooth.comp x hf).congr_of_eventuallyEq hfun, fun j hj => ?_⟩
  rw [(hfun.iteratedFDeriv ℝ j).eq_of_nhds]
  exact (hcomp j hj).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) (by linarith))
    (by positivity))

end SigmaModel.Orbit
