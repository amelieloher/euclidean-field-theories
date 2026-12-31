module

public import Phi44.Proofs.P1.DynExist.Target2
public import Phi44.Proofs.P1.DynExist.NoiseCont
public import Phi44.Proofs.P1.DynExist.LimitProps
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Descent from the product space

For almost every value `u` of the extra randomness, the paths `ω ↦ Y(·, (ω, u))` solve the equation at every `t ≥ 0`: the
equation holds a.s. at the rational times (Fubini), and passes to every time by continuity of the paths and of the Brownian
motions in probability.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology unitInterval

namespace Phi44.Proofs.DynExist

theorem continuousOn_driftIntegral {F : ℝ → Field} (hF : ∀ y, ContinuousOn (fun s => F s y) (Set.Ici 0)) (m g : ℝ)
    (x : Site) : ContinuousOn (fun s => ∫ r in (0 : ℝ)..s, langevinDrift m g (F r) x) (Set.Ici 0) := by
  have hd := continuousOn_langevinDrift hF m g x
  have hd' : Continuous fun r => langevinDrift m g (F (max r 0)) x :=
    hd.comp_continuous (continuous_id.max continuous_const) (fun r => le_max_right r 0)
  have hp := intervalIntegral.continuous_primitive (μ := (volume : Measure ℝ))
    (fun a b => hd'.intervalIntegrable a b) 0
  refine hp.continuousOn.congr fun s hs => ?_
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [Set.uIcc_of_le hs] at hr
  simp only [max_eq_left hr.1]

theorem exists_rat_seq {t : ℝ} (ht : 0 ≤ t) :
    ∃ r : ℕ → ℚ, (∀ n, 0 ≤ (r n : ℝ)) ∧ Tendsto (fun n => (r n : ℝ)) atTop (𝓝 t) := by
  have h : ∀ n : ℕ, ∃ q : ℚ, t < q ∧ (q : ℝ) < t + 1 / ((n : ℝ) + 1) := fun n =>
    exists_rat_btwn (by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                        linarith)
  choose r hr1 hr2 using h
  refine ⟨r, fun n => (ht.trans (hr1 n).le), ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => (hr1 n).le)
    (fun n => (hr2 n).le)
  simpa using (tendsto_const_nhds (x := t)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : (ℝ × Site → ℝ) → Ω → ℝ}

theorem exists_good_slice (hξ : IsWhiteNoise latticeNoiseIntensity ξ P) {Y : ℝ → Ω × Rnd → Field} {c g : ℝ}
    {μ : Measure Field} (hY : IsLangevinSolution c g μ (liftNoise ξ) Y (P.prod rnd)) {φ₀ : Ω → Field}
    (hY0 : ∀ᵐ q ∂(P.prod rnd), Y 0 q = φ₀ q.1) :
    ∃ u : Rnd, (∀ᵐ ω ∂P, Y 0 (ω, u) = φ₀ ω) ∧
      (∀ᵐ ω ∂P, ∀ x, ContinuousOn (fun t => Y t (ω, u) x) (Set.Ici 0)) ∧
      (∀ᵐ ω ∂P, ∀ t, weightedPathSize (fun s => Y s (ω, u)) t < ⊤) ∧
      ∀ t, 0 ≤ t → ∀ x, ∀ᵐ ω ∂P, Y t (ω, u) x = Y 0 (ω, u) x +
        (∫ s in (0 : ℝ)..t, langevinDrift c g (Y s (ω, u)) x) + √2 * ξ (timeSiteIndicator t x) ω := by
  have hrat : ∀ᵐ q ∂(P.prod rnd), ∀ (r : ℚ) (x : Site), 0 ≤ (r : ℝ) → Y r q x = Y 0 q x +
      (∫ s in (0 : ℝ)..r, langevinDrift c g (Y s q) x) + √2 * liftNoise ξ (timeSiteIndicator r x) q := by
    rw [ae_all_iff]; intro r
    rw [ae_all_iff]; intro x
    by_cases hr : 0 ≤ (r : ℝ)
    · filter_upwards [hY.integral_eq r hr x] with q hq _ using hq
    · exact Filter.Eventually.of_forall fun q h => absurd h hr
  obtain ⟨u, hu⟩ := (((ae_slice hY0).and (ae_slice hY.continuous)).and
    ((ae_slice hY.growth).and (ae_slice hrat))).exists
  refine ⟨u, hu.1.1, hu.1.2, hu.2.1, fun t ht x => ?_⟩
  obtain ⟨r, hr0, hrt⟩ := exists_rat_seq ht
  obtain ⟨ns, hns, hnoise⟩ := exists_subseq_ae_noise hξ ht x hr0 hrt
  filter_upwards [hu.1.2, hu.2.2, hnoise] with ω hc hrat' hn
  have hR : ContinuousOn (fun s => Y s (ω, u) x - Y 0 (ω, u) x -
      ∫ s' in (0 : ℝ)..s, langevinDrift c g (Y s' (ω, u)) x) (Set.Ici 0) :=
    (((hc x).sub continuousOn_const).sub (continuousOn_driftIntegral hc c g x))
  have e1 : ∀ i, Y (r (ns i)) (ω, u) x - Y 0 (ω, u) x - ∫ s' in (0 : ℝ)..(r (ns i) : ℝ),
      langevinDrift c g (Y s' (ω, u)) x = √2 * ξ (timeSiteIndicator (r (ns i)) x) ω := fun i => by
    have := hrat' (r (ns i)) x (hr0 _)
    simp only [liftNoise] at this
    linarith
  have h1 : Tendsto (fun i => Y (r (ns i)) (ω, u) x - Y 0 (ω, u) x - ∫ s' in (0 : ℝ)..(r (ns i) : ℝ),
      langevinDrift c g (Y s' (ω, u)) x) atTop (𝓝 (Y t (ω, u) x - Y 0 (ω, u) x -
        ∫ s' in (0 : ℝ)..t, langevinDrift c g (Y s' (ω, u)) x)) := by
    have hseq : Tendsto (fun i => (r (ns i) : ℝ)) atTop (𝓝[Set.Ici 0] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hrt.comp hns.tendsto_atTop)
        (Filter.Eventually.of_forall fun i => Set.mem_Ici.mpr (hr0 _))
    exact (hR t (Set.mem_Ici.mpr ht)).tendsto.comp hseq
  have h2 : Tendsto (fun i => √2 * ξ (timeSiteIndicator (r (ns i)) x) ω) atTop
      (𝓝 (√2 * ξ (timeSiteIndicator t x) ω)) := hn.const_mul _
  have := tendsto_nhds_unique (h1.congr e1) h2
  linarith

end Phi44.Proofs.DynExist
