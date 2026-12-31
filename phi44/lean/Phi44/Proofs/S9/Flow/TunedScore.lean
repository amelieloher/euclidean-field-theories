module

public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Defs.S9.FiniteVolume
public import Phi44.Defs.P1.LatticeOps
public import Phi44.Defs.S8a.Symbols
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Phi44.Defs.P1.Gibbs
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Phi44.Proofs.S9.Flow.LevelLocal
import Phi44.Proofs.S9.Flow.LevelWeak
import Phi44.Proofs.S9.Flow.PeriodicSupport
import Phi44.Proofs.S9.Flow.ScoreBound
import Mathlib.Tactic.FunProp

/-!
# Limits of the positive-level tuned scores

At every fixed positive level, the weighted weak limit has full
support because the last noise is standard Gaussian. Integration by
parts then identifies the compact-uniform score limit of Step 2.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Matrix Topology

namespace Phi44.Proofs

private theorem subGaussian_two {b Q M : ℕ} [NeZero b] [NeZero Q]
    {C mass g : ℝ} {m k : ℕ} (hm : m ≤ k) (h : SubGaussianMoments b Q M C mass g k)
    (j : TorusSite (levelSide Q b M m)) :
    eLpNorm (fun z : TorusField (levelSide Q b M m) => z j) 2 (levelLaw b Q M mass g m) ≤
      ENNReal.ofReal (C * Real.sqrt 2) := by
  have hc : Continuous (fun z : TorusField (levelSide Q b M m) => z j) := continuous_apply j
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hc.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat, one_div] using (h 2 le_rfl).1 m hm j

variable [MeasurableSpace (lp (fun _ : Site => ℝ) 1)] [BorelSpace (lp (fun _ : Site => ℝ) 1)]

/-- Compact-uniform convergence of the actual positive-level scores for
any expanding sequence of tuned tori with the uniform site bounds. -/
public theorem criticalFlow_tunedScore_limit {b Q : ℕ} [NeZero b] [NeZero Q]
    (hb : 1 < b) (ho : Odd b) (hChain : LevelLawChain.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℕ → ℝ) {ρ : Measure Field}
    (hSpin : ConvergesLocallyWithMoments
      (fun M => torusLaw (levelSide Q b M 0) (spinLaw b Q M (lam M) g)) ρ)
    (m : ℕ) {D : ℕ → ℕ} (hD : Tendsto D atTop atTop) (hm : ∀ n, m + 1 ≤ D n)
    {C : ℝ} (hC : 0 ≤ C) (hMom : ∀ n, SubGaussianMoments b Q (D n) C (lam (D n)) g (D n))
    {a r : ℝ} (ha : 0 < a) (har : a ≤ r) {K : ℝ≥0}
    (hH : ∀ n, ContDiff ℝ 2 (flowEnergy b Q (D n) (lam (D n)) g (m + 1)))
    (hEven : ∀ n z, flowEnergy b Q (D n) (lam (D n)) g (m + 1) (-z) =
      flowEnergy b Q (D n) (lam (D n)) g (m + 1) z)
    (hHess : ∀ n z i, |hessian (flowEnergy b Q (D n) (lam (D n)) g (m + 1)) z i 0| ≤
      (K : ℝ) * Real.exp (-r * torusDist i 0)) :
    let S (n : ℕ) (x : (lp (fun _ : Site => ℝ) 1)) := sitePartial 0 (flowEnergy b Q (D n) (lam (D n)) g (m + 1))
      (fun j => x (torusLift j) / Real.exp (-a * siteNorm (torusLift j)))
    (∀ n, LipschitzWith K (S n) ∧ S n 0 = 0) ∧
    ∃ s : (lp (fun _ : Site => ℝ) 1) → ℝ, LipschitzWith K s ∧ s 0 = 0 ∧
      ∀ T : Set (lp (fun _ : Site => ℝ) 1), IsCompact T → TendstoUniformlyOn S s atTop T := by
  intro S
  let N (n : ℕ) := levelSide Q b (D n) (m + 1)
  let H (n : ℕ) := flowEnergy b Q (D n) (lam (D n)) g (m + 1)
  let γ (n : ℕ) := levelLaw b Q (D n) (lam (D n)) g (m + 1)
  have hN : Tendsto N atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_)
      ((tendsto_pow_atTop_atTop_of_one_lt hb).comp ((tendsto_sub_atTop_nat (m + 1)).comp hD))
    exact Nat.le_mul_of_pos_left _ (NeZero.pos Q)
  have hDom (n : ℕ) : HasGibbsDensity (H n) :=
    (hChain b Q (D n) (lam (D n)) g hg).2.1.1 _ (hm n)
  let : ∀ n, IsProbabilityMeasure (γ n) := fun n => (hDom n).isProbabilityMeasure
  have hLocal (s : Finset Site) (a : Site → ℝ) :
      ∃ l : ℂ, Tendsto (fun n => ∫ z, criticalFlow_fourierTest s a (periodize (N n) z) ∂γ n)
        atTop (𝓝 l) := by
    obtain ⟨l, hl⟩ := criticalFlow_levelFourier_limit hb ho hChain hg lam hSpin (m + 1) s a
    exact ⟨l, hl.comp hD⟩
  let w (z : Site) := Real.exp (-a * siteNorm z)
  let hw := criticalFlow_exponentialWeight_summable ha
  have hw₀ (z : Site) : w z ≠ 0 := (Real.exp_pos _).ne'
  obtain ⟨μ, ξ, B, hμ, hMap, hB, hξ₁, hξ₂⟩ :=
    criticalFlow_levelWeighted_limit γ hLocal (mul_nonneg hC (Real.sqrt_nonneg _))
      (fun n i => subGaussian_two (hm n) (hMom n) i) ha
  let X (n : ℕ) := TorusField (b * N n)
  let E (n : ℕ) := (levelSide_succ Q b (D n) m (hm n)).symm
  let η (n : ℕ) : Measure (X n) := (levelLaw b Q (D n) (lam (D n)) g m).map
    (fun z => z ∘ siteCast (E n))
  let : ∀ n, IsProbabilityMeasure (η n) := fun n => by
    let : IsProbabilityMeasure (levelLaw b Q (D n) (lam (D n)) g m) :=
      ((hChain b Q (D n) (lam (D n)) g hg).2.1.1 m (by have := hm n; omega)).isProbabilityMeasure
    change IsProbabilityMeasure (Measure.map _ (levelLaw b Q (D n) (lam (D n)) g m))
    infer_instance
  let L (n : ℕ) (x : X n) := blockAvg b (N n) *ᵥ x
  have hL (n : ℕ) : Measurable (L n) := by unfold L; fun_prop
  have hMap' (n : ℕ) : (μ n : Measure (lp (fun _ : Site => ℝ) 1)) = ((η n).prod (stdGaussianField (TorusSite (N n)))).map
      (fun p => criticalFlow_periodicField w hw (L n p.1 + p.2)) := by
    have hh := (hChain b Q (D n) (lam (D n)) g hg).2.2.2.2 m (hm n)
    change γ n = ((η n).prod (stdGaussianField (TorusSite (N n)))).map
      (fun p => L n p.1 + p.2) at hh
    have hAdd : Measurable (fun p : X n × TorusField (N n) => L n p.1 + p.2) :=
      ((hL n).comp measurable_fst).add measurable_snd
    rw [hMap n, hh, Measure.map_map (criticalFlow_periodicField_continuous hw).measurable hAdd]
    rfl
  let : (ξ : Measure (lp (fun _ : Site => ℝ) 1)).IsOpenPosMeasure :=
    criticalFlow_periodicNoise_support hN hw hw₀ η L hL hμ hMap'
  have hLip n : LipschitzWith K (S n) ∧ S n 0 = 0 :=
    criticalFlow_weightedScore (hH n) (hEven n) har (hHess n)
  have hEven_zero (n : ℕ) : sitePartial 0 (H n) 0 = 0 := by
    simpa only [S, lp.coeFn_zero, Pi.zero_apply, zero_div, Pi.zero_def, H] using (hLip n).2
  refine ⟨hLip, ?_⟩
  exact criticalFlow_periodicScore_limit hN hw hw₀ H
    (fun n => (hH n).differentiable (by norm_num)) hDom hμ hMap
    (fun n => (hB n).1) hξ₁ (fun n => (hB n).2) hξ₂ (fun n => (hLip n).1) hEven_zero

end Phi44.Proofs
