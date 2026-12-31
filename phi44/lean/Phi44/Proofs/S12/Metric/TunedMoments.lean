module

public import Phi44.Defs.S9.TunedFlow
public import Phi44.Statements.S8b.Exports
public import Phi44.Proofs.S12.Metric.SiteMoments
import Phi44.Proofs.S12.Metric.ConditionalMoments

/-!
# Site exponential moments of the tuned level laws

The polynomial moments in (S3) apply at every level on the tuned
torus. This supplies all the first and second exponential moments
of fine and coarse sites used in (e.Qsize) and (e.meanstep).
-/

open Filter MeasureTheory Real
open scoped ENNReal Topology

namespace Phi44.Proofs

/-- Apply (S3) at the terminal stop of each tuned mass. -/
public theorem metric_tuned_site_moments (hFlow : FlowExports.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ T : TunedFlow D g, ∀ M : ℕ, 1 ≤ M →
        (∀ j ≤ M, IsProbabilityMeasure (T.law M j)) ∧
          SubGaussianMoments D.b D.Q M C (T.lam M) g M := by
  obtain ⟨_, _, hFlow⟩ := hFlow
  obtain ⟨r, hFlow⟩ := hFlow.exists
  unfold TunedSetup.Eventually
  filter_upwards [] with κ
  filter_upwards [hFlow, eventually_ge_atTop (3 : ℕ)] with b hFlow hb
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  filter_upwards [hFlow hodd] with θ hFlow
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  filter_upwards [hFlow Q hratio] with Cbar hFlow
  filter_upwards [hFlow] with K' hFlow
  obtain ⟨C, hC, hFlow⟩ := hFlow
  refine ⟨C, hC, ?_⟩
  filter_upwards [hFlow] with g hFlow
  intro T M hM
  let s := Stop.last b θ M hM hb hodd hratio.1
  obtain ⟨rem, hcoords⟩ := T.isFlowCoords M hM
  have hc : IsFlowCoords b Q M θ g s.sched s.n {T.lam M} (fun m _ => T.nu M m)
      rem (fun m _ => T.coup M m) := by
    change IsFlowCoords b Q M θ g (schedAt b M θ) M {T.lam M}
      (fun m _ => T.nu M m) rem (fun m _ => T.coup M m)
    exact hcoords
  have hr := hFlow M s (T.lam M) (T.isTunedMass M hM)
    (fun m _ => T.nu M m) rem (fun m _ => T.coup M m) hc 0 (Nat.zero_le _)
  exact ⟨hr.1, hr.2.2.1⟩

/-- A single law in (S3) has genuine first and second exponential
moments with constants depending on the (S3) constant and the power. -/
public theorem metric_level_exponential_moments {b Q M : ℕ} [NeZero b] [NeZero Q]
    {C mass g : ℝ} (hC : 0 < C) (hS : SubGaussianMoments b Q M C mass g M)
    (j : ℕ) (hj : j ≤ M)
    [IsProbabilityMeasure (levelLaw b Q M mass g j)]
    (x : TorusSite (levelSide Q b M j)) (t : ℝ) :
    let μ := levelLaw b Q M mass g j
    let F := fun φ : TorusField (levelSide Q b M j) => exp (t * |φ x|)
    (Integrable F μ ∧ ∫ φ, F φ ∂μ ≤ 2 * exp (t ^ 2 * C ^ 2 * exp 1)) ∧
    MemLp F 2 μ ∧ lpNorm F 2 μ ≤ √(2 * exp ((2 * t) ^ 2 * C ^ 2 * exp 1)) := by
  intro μ F
  let f := fun φ : TorusField (levelSide Q b M j) => φ x
  have hf : Measurable f := measurable_pi_apply x
  have hh (s : ℝ) (hs : 2 ≤ s) :
      (∫⁻ φ, ‖f φ‖ₑ ^ s ∂μ) ^ (1 / s) ≤ ENNReal.ofReal (C * √s) :=
    (hS s hs).1 j hj x
  have h₁ := metric_site_exponential hf hC hh (t := t)
  have h₂ := metric_site_exponential hf hC hh (t := 2 * t)
  have he (φ) : F φ ^ 2 = exp ((2 * t) * |f φ|) := by
    dsimp only [F, f]
    rw [sq, ← exp_add]
    congr 1
    ring
  have hFm : Continuous F :=
    continuous_exp.comp (continuous_const.mul (continuous_apply x).abs)
  refine ⟨h₁, metric_second_norm hFm.aestronglyMeasurable
    (by simpa only [he] using h₂.1) (sqrt_nonneg _) ?_⟩
  simp only [he, sq_sqrt (by positivity : 0 ≤ 2 * exp ((2 * t) ^ 2 * C ^ 2 * exp 1))]
  exact h₂.2

end Phi44.Proofs
