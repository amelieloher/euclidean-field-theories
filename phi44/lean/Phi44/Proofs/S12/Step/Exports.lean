module

public import Phi44.Statements.S8b.Exports
public import Phi44.Defs.S9.TunedFlow
import Phi44.Proofs.S12.Step.Force
import Phi44.Proofs.S8b.Exports.WaveGenerator

/-! The tuned form of (S3) and (S4) at the arbitrary momentum used in
Theorem 12.9. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology ContDiff Matrix

namespace Phi44.Proofs.S12Step

private theorem wick_continuous {b N : ℕ} [NeZero b] [NeZero N] (m : ℕ)
    (ν t : ℝ) (j : TorusSite N) : Continuous (wickCube b m N ν t j) := by
  unfold wickCube Matrix.mulVec dotProduct
  fun_prop

theorem tuned_response_exports (h : FlowExports.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M →
      IsProbabilityMeasure (T.gibbs M) ∧ SubGaussianMoments D.b D.Q M C (T.lam M) g M ∧
      ∀ j ≤ M,
        let μ := T.law M j
        let H := flowEnergy D.b D.Q M (T.lam M) g j
        IsProbabilityMeasure μ ∧ ContDiff ℝ 8 H ∧ IsLatticeSymmetric H ∧
        ∀ p : TorusSite (D.levSide M j), let Y := wave p
        let LY := generator H Y
        MemLp Y 2 μ ∧ 0 < sqNorm μ Y ∧
        (0 ≤ T.coup M j → T.coup M j ≤ 1 →
          MemLp LY 2 μ ∧ Real.sqrt (sqNorm μ (perpPart μ Y LY)).toReal ≤ 5 * C * T.coup M j) := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨ρ, hρ⟩ := h.exists
  unfold TunedSetup.Eventually
  refine Eventually.of_forall fun kap => ?_
  filter_upwards [hρ, eventually_ge_atTop (3 : ℕ)] with b hb hb3
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  filter_upwards [hb hodd] with θ hθ
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  filter_upwards [hθ Q hratio] with Cbar hCbar
  filter_upwards [hCbar] with K' hK'
  obtain ⟨C, hC, hsmall⟩ := hK'
  refine ⟨C, hC, ?_⟩
  filter_upwards [hsmall] with g hg
  intro T M hM
  let s := Stop.last b θ M hM hb3 hodd hratio.1
  obtain ⟨r, hr⟩ := T.isFlowCoords M hM
  have hh (j : ℕ) (hj : j ≤ M) :=
    hg M s (T.lam M) (T.isTunedMass M hM) _ r _ hr j hj
  refine ⟨(hh 0 (Nat.zero_le _)).2.1, (hh 0 (Nat.zero_le _)).2.2.1, ?_⟩
  intro j hj μ H
  have hco := hr j hj (T.lam M) (Set.mem_singleton _)
  have hc : ContDiff ℝ 8 H := hco.1.2.2.1
  have hsym : IsLatticeSymmetric H := hco.1.2.2.2.2.1
  refine ⟨(hh j hj).1 j hj, hc, hsym, ?_⟩
  intro p Y LY
  change TorusSite (levelSide Q b M j) at p
  obtain ⟨hY, hYpos, hmix, _, hwick⟩ := (hh j hj).2.2.2.1 p
  refine ⟨hY, hYpos, fun hγ hγ₁ => ?_⟩
  have h_gen : Continuous LY := by
    have hgen : LY = fun φ => -∑ x, (sitePartial x H φ : ℂ) * waveCoeff p x :=
      funext (exports_generator_wave H p)
    rw [hgen]
    refine (continuous_finsetSum _ fun x _ => ?_).neg
    have hc' : ContDiff ℝ 1 H := hc.of_le (by norm_num)
    have hcont : Continuous (sitePartial x H) :=
      (hc'.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact (Complex.continuous_ofReal.comp hcont).mul continuous_const
  have hwick_cont := wick_continuous (b := b) j (T.nu M j) (schedAt b M θ j) p
  exact projected_force_from_exports hY h_gen.aestronglyMeasurable hwick_cont.aestronglyMeasurable
    hco.2.1 hγ hγ₁ hC.le hwick hmix

end Phi44.Proofs.S12Step
