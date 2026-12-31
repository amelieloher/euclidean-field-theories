module

public import Phi44.Defs.S9.TunedFlow
public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S8b.TunedMass
import Phi44.Proofs.S12.Metric.WaveDomain

/-!
# Mean Hessian of a tuned energy

The (S3) and (S4) estimates on the tuned torus give the quadratic form
bound of paper line 3990, uniformly in the level and the depth.
-/

open Filter MeasureTheory
open scoped Matrix Topology ENNReal

namespace Phi44.Proofs

/-- At every tuned level, the mean Hessian differs from the reference
precision by order g² in quadratic form. -/
public theorem metric_tuned_mean_hessian (hAlias : GaussianReference.alias.Stmt)
    (hFlow : FlowExports.Stmt) (hTune : TunedMass.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ T : TunedFlow D g, ∀ M : ℕ, 1 ≤ M → ∀ j ≤ M,
      let H := flowEnergy D.b D.Q M (T.lam M) g j
      let μ := levelLaw D.b D.Q M (T.lam M) g j
      let P := (refCov D.b j (levelSide D.Q D.b M j) (T.nu M j) (schedAt D.b M D.θ j))⁻¹
      ∀ v : TorusField (levelSide D.Q D.b M j),
        |v ⬝ᵥ ((Matrix.of (fun x y => ∫ φ, hessian H φ x y ∂μ) - P) *ᵥ v)| ≤
          C * (T.coup M j) ^ 2 * ∑ x, v x ^ 2 := by
  obtain ⟨_, _, hFlow⟩ := hFlow
  obtain ⟨ϱ, hTune⟩ := hTune.exists
  unfold TunedSetup.Eventually
  filter_upwards [hTune] with κ hTune
  obtain ⟨δ, hTune⟩ := hTune.exists
  obtain ⟨Λ, hTune⟩ := hTune.exists
  obtain ⟨ϱ', hTune, hFlow⟩ := (hTune.and hFlow).exists
  filter_upwards [hTune, hFlow, eventually_ge_atTop (3 : ℕ)] with b hTune hFlow hb
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  filter_upwards [hTune hodd, hFlow hodd] with θ hTune hFlow
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  obtain ⟨Λ', hTune⟩ := hTune.exists
  obtain ⟨ς, hTune⟩ := hTune.exists
  obtain ⟨K, hTune⟩ := (hTune Q hratio).exists
  obtain ⟨_, _, _, _, hTune⟩ := hTune
  filter_upwards [hTune, hFlow Q hratio] with Cbar hTune hFlow
  filter_upwards [hTune, hFlow] with K' hTune hFlow
  obtain ⟨C, hC, hFlow⟩ := hFlow
  refine ⟨C + (5 * C) ^ 2, by positivity, ?_⟩
  have hsmall : ∀ᶠ g : ℝ in 𝓝[>] (0 : ℝ), g < 1 / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [hTune, hFlow, hsmall] with g hTune hFlow hg
  intro T M hM j hj
  let s := Stop.last b θ M hM hb hodd hratio.1
  have htune := (hTune M s).2 (T.lam M) (T.isTunedMass M hM)
  obtain ⟨α, β, hα, hβ, hUniq, hInfo⟩ := htune
  obtain ⟨ν, rem, gm, hCoords⟩ := hUniq.exists_isFlowCoords
  obtain ⟨rem', hTCoords⟩ := T.isFlowCoords M hM
  have hEq : (ν j (T.lam M), rem j (T.lam M), gm j (T.lam M)) =
      (T.nu M j, rem' j (T.lam M), T.coup M j) := by
    have htc : IsCoords b j (levelSide Q b M j) θ (s.sched j)
        (flowEnergy b Q M (T.lam M) g j) (T.nu M j) (rem' j (T.lam M)) (T.coup M j) := by
      simpa only [s, Stop.sched_eq, Stop.last] using
        hTCoords j hj (T.lam M) (Set.mem_singleton (T.lam M))
    exact (hUniq j hj (T.lam M) ⟨hα, hβ⟩).unique (hCoords j hj (T.lam M) ⟨hα, hβ⟩) htc
  have hInfo' := hInfo ν rem gm hCoords
  have hAt := (hInfo'.1 j hj).2.2.2 (T.lam M) ⟨hα, hβ⟩
  have hExports := hFlow M s (T.lam M) (T.isTunedMass M hM)
    (fun m _ => T.nu M m) rem' (fun m _ => T.coup M m)
    hTCoords j hj
  have hProb := hExports.1 j hj
  have hD : HasGibbsDensity (flowEnergy b Q M (T.lam M) g j) := by
    rw [hasGibbsDensity_iff_integrable]
    by_contra hn
    have hz : levelLaw b Q M (T.lam M) g j = 0 := tilted_of_not_integrable hn
    have hw := hProb.measure_univ
    rw [hz] at hw
    simp at hw
  have hν := (hInfo'.2.2.2.2 j hj).1.1
  have ht := (hInfo'.2.2.2.2 j hj).1.2.1.1
  have hν' : ν j (T.lam M) = T.nu M j := congrArg Prod.fst hEq
  have hg' : gm j (T.lam M) = T.coup M j := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hEq
  rw [hν'] at hν
  have hpos := hAt.2.2.2.2.1.le
  have hle := hAt.2.2.2.2.2.1
  rw [hg'] at hpos hle
  have hle' : T.coup M j ≤ 1 := by linarith only [hle, hg]
  have hform := metric_level_mean_hessian_form hAlias hb hodd hratio.2.2.1 hC.le hj
    hExports.2.2.1 hν ht hpos hle' hAt.2.1.2.1 hD hExports.2.2.2.1
  simpa only [s, Stop.sched_eq, Stop.last] using hform

end Phi44.Proofs
