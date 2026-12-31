module

public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.Foundations.S1011.LevelLaw
import Phi44.Proofs.S12.Testing.Tuning
import Phi44.Proofs.S12.Testing.ForceBound
import Phi44.Proofs.S12.Testing.WaveGenerator
import Phi44.Proofs.Closed.ProofsMixtureCoercivity
import Phi44.Proofs.S8b.Exports.ScoreIntegrability
import Phi44.Proofs.S1314.TwoGrad.ChainLaw
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm

/-! Regularity, links and coarse wave bounds at the tuned masses,
from Step 1 and the wave projection in Step 2 of Lemma 13.4. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.Source

private theorem coordinate_memLp {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    (x : TorusSite N) (h : ∫⁻ φ, ‖φ x‖ₑ ^ 2 ∂μ ≠ ∞) :
    MemLp (fun φ => φ x) 2 μ := by
  have hm : AEStronglyMeasurable (fun φ : TorusField N => φ x) μ :=
    (continuous_apply x).aestronglyMeasurable
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hm]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) h

/-- At the tuned masses all the posterior links exist, the coarse waves
have uniformly positive norm and their projected forces are of order g_j. -/
public theorem tuned_level_data (hE : FlowExports.Stmt) (hT : TunedMass.Stmt)
    (hChain : LevelLawChain.Stmt) (hJ : TransferMatrix.ExistsUnique.Stmt) (hW : SpinPotential.Regular.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∃ P > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M →
      let Ch := depthChain D.b D.Q M (T.lam M) g
      (∃ J : Ch.LinkFamily, Ch.IsLinkFamily J) ∧
      SubGaussianMoments D.b D.Q M C (T.lam M) g M ∧
      ∀ j ≤ M,
        IsRegularEnergy (Ch.H j) ∧ 0 < T.coup M j ∧ T.coup M j ≤ 2 * g ∧
        ∀ q : TorusSite (D.levSide M j),
          let Y := wave q
          let μ := T.law M j
          let LY := generator (Ch.H j) Y
          IsWeakGenerator μ Y (fun _ => waveCoeff q) LY ∧ 0 < (sqNorm μ Y).toReal ∧
          (Real.sqrt (sqNorm μ Y).toReal)⁻¹ ≤ B ∧
          Real.sqrt (sqNorm μ (perpPart μ Y LY)).toReal ≤ P * T.coup M j := by
  have hD := TwoGrad.flowDomain_from_levelLaw hChain
  have hR := S12Testing.tunedStepRegular mixtureCoercivity hT
  obtain ⟨_, _, hE⟩ := hE
  obtain ⟨ρ, hE⟩ := hE.exists
  unfold TunedSetup.Eventually at hR ⊢
  filter_upwards [hR] with κ hR
  filter_upwards [hR, hE, eventually_ge_atTop (3 : ℕ)] with b hR hE hb
  intro bpos ho
  let : NeZero b := ⟨bpos.ne'⟩
  have hθ : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ≤ 1 :=
    nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num))
  filter_upwards [hR bpos ho, hE ho, hθ] with θ hR hE hθ
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  filter_upwards [hR Q Qpos hratio, hE Q hratio] with Cbar hR hE
  filter_upwards [hR, hE] with K' hR hE
  obtain ⟨C, hC, hE⟩ := hE
  refine ⟨C, hC, 5 * C, by positivity, Real.sqrt (52224 + C), by positivity, ?_⟩
  filter_upwards [hR, hE, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with g hR hE hg
  intro T M hM Ch
  let s := Stop.last b θ M hM hb ho hratio.1
  let mass := T.lam M
  obtain ⟨hmass, hRegular, hStep⟩ := hR T M hM
  obtain ⟨J, hLinks⟩ := S12Testing.linkFamily_of_step_hessian hJ hW Ch hg.1 hmass
    (fun j hj => (hStep j hj).1) (fun j hj => (hStep j hj).2)
  obtain ⟨rem, hCoords⟩ := T.isFlowCoords M hM
  have hOut (j : ℕ) (hj : j ≤ M) :=
    hE M s mass (T.isTunedMass M hM) _ rem _ hCoords j hj
  refine ⟨⟨J, hLinks⟩, (hOut 0 (Nat.zero_le _)).2.2.1, ?_⟩
  intro j hj
  obtain ⟨hReg, hPos, hUpper⟩ := hRegular j hj
  refine ⟨hReg, hPos, hUpper, ?_⟩
  intro q Y μ LY
  have hDom := (hD b Q M mass g hg.1).2.2.1 j hj
  let : IsProbabilityMeasure μ := hDom.isProbabilityMeasure
  obtain ⟨hY, hYpos, hForce, hInv, hWick⟩ := (hOut j hj).2.2.2.1 q
  have hYreal : 0 < (sqNorm μ Y).toReal :=
    ENNReal.toReal_pos hYpos.ne' (TwoGrad.scalar_sqNorm_ne_top hY)
  have hCoords' (x : TorusSite (levelSide Q b M j)) : MemLp (fun φ => φ x) 2 μ := by
    have hMem : MemLp (fun φ => φ x) 2 (levelLaw b Q M mass g j) := by
      refine coordinate_memLp x ?_
      have h := ((hOut j hj).2.2.1 2 le_rfl).1 j hj x
      simp only [ENNReal.rpow_ofNat] at h
      intro ht
      rw [ht, ENNReal.top_rpow_of_pos (by norm_num)] at h
      exact ENNReal.ofReal_ne_top (top_le_iff.mp h)
    exact hMem
  have hScores := exports_regular_energy_integrability (μ := μ) hReg hCoords'
  have hGen : IsWeakGenerator μ Y (fun _ => waveCoeff q) LY :=
    S12Testing.wave_weakGenerator hReg.1 hDom q hY hScores.1
  have hSmall : T.coup M j ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hPos.le, hUpper.trans (by linarith only [hg.2])⟩
  have hν := (hCoords j hj mass rfl).2.1
  have hτ : s.sched j ∈ Set.Ioc 0 1 :=
    ⟨(hCoords j hj mass rfl).1.1.1, (hCoords j hj mass rfl).1.1.2.trans hθ⟩
  have hEven : Even (levelSide Q b M j) := hratio.2.2.1.mul_right _
  have hI := S12Testing.wave_inverse_norm (μ := levelLaw b Q M mass g j) hb ho hEven j hν hτ hSmall hC.le
    (q : TorusSite (levelSide Q b M j))
    (by simpa only [Complex.ofReal_inv] using hInv)
  let W := wickCube b j (levelSide Q b M j) (T.nu M j) (s.sched j) q
  have hWM : Continuous W := by
    unfold W wickCube Matrix.mulVec dotProduct
    fun_prop
  refine ⟨hGen, hYreal, hI, ?_⟩
  exact S12Testing.projected_force_norm hC.le hν hSmall hY hGen.2.1 hWM.aestronglyMeasurable hForce hWick

end Phi44.Proofs.Source
