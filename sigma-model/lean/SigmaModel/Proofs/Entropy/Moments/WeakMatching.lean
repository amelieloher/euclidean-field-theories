module

public import SigmaModel.Proofs.Entropy.Moments.Matching
public import SigmaModel.Proofs.Entropy.Moments.SmallCells
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! # Matching weakly convergent measures on small cells, P2:L5424. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace SigmaModel.EntropyMoments

/-- The integrals of a nonnegative bounded continuous test converge in ENNReal. -/
theorem tendsto_lintegral_of_weak {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (h : Tendsto μ atTop (𝓝 ν)) (f : BoundedContinuousFunction X ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    Tendsto (fun j => ∫⁻ x, ENNReal.ofReal (f x) ∂(μ j).toMeasure) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂ν.toMeasure)) := by
  have he (ρ : ProbabilityMeasure X) : (∫⁻ x, ENNReal.ofReal (f x) ∂ρ.toMeasure) =
      ENNReal.ofReal (∫ x, f x ∂ρ.toMeasure) :=
    (ofReal_integral_eq_lintegral_ofReal (f.integrable (μ := ρ.toMeasure))
      (Eventually.of_forall hf)).symm
  simp_rw [he]
  exact ENNReal.tendsto_ofReal
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).continuousAt.tendsto.comp
      h)

/-- Matching on finitely many small cells leaves arbitrarily little residual mass
when both sequences converge weakly to a common probability measure. -/
theorem weak_matching {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X]
    {μ ν : ℕ → ProbabilityMeasure X} {ξ : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 ξ)) (hν : Tendsto ν atTop (𝓝 ξ))
    {r : ℝ} (hr : 0 < r) {η : ℝ≥0∞} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∃ (π : Measure (X × X)) (μr νr : Measure X),
      Bg.IsCoupling (μ j).toMeasure (ν j).toMeasure π ∧
      μr ≤ (μ j).toMeasure ∧ νr ≤ (ν j).toMeasure ∧
      μr univ ≤ η ∧ νr univ ≤ η ∧
      ∀ (D : ℝ≥0∞) (cost : X × X → ℝ≥0∞) (G H : X → ℝ≥0∞),
        Measurable G → Measurable H →
        (∀ x y, dist x y ≤ 2 * r → cost (x, y) ≤ D) →
        (∀ x y, cost (x, y) ≤ G x + H y) →
        ∫⁻ z, cost z ∂π ≤ D + ∫⁻ x, G x ∂μr + ∫⁻ x, H x ∂νr := by
  classical
  obtain ⟨η', hη'₀, hη'⟩ := exists_between hη
  obtain ⟨K, hK, hKmass⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := ξ.toMeasure)) η' hη'₀
  have hmassK := hKmass ξ.toMeasure (mem_singleton _)
  obtain ⟨ι, _, w, hw, hsum, hsumK, hdiam⟩ := small_cells hK hr
  let ρ (i : ι) (x : X) := ENNReal.ofReal (w i x)
  have hρ (i : ι) : Measurable (ρ i) := (w i).continuous.measurable.ennreal_ofReal
  have hs (x : X) : ∑' i, ρ i x ≤ 1 := by
    rw [tsum_fintype]
    change ∑ i, ENNReal.ofReal (w i x) ≤ 1
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i x), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hsum x)
  let M (j : ℕ) := ∑ i, min (∫⁻ x, ρ i x ∂(μ j).toMeasure)
    (∫⁻ x, ρ i x ∂(ν j).toMeasure)
  let L := ∑ i, ∫⁻ x, ρ i x ∂ξ.toMeasure
  have hML : Tendsto M atTop (𝓝 L) := by
    apply tendsto_finsetSum
    intro i _
    simpa only [min_self] using
      (tendsto_lintegral_of_weak hμ (w i) (hw i)).min
        (tendsto_lintegral_of_weak hν (w i) (hw i))
  have hL : ξ.toMeasure K ≤ L := by
    change ξ.toMeasure K ≤ ∑ i, ∫⁻ x, ρ i x ∂ξ.toMeasure
    rw [← lintegral_finsetSum _ (fun i _ => hρ i)]
    rw [← lintegral_indicator_one hK.isClosed.measurableSet]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      change 1 ≤ ∑ i, ENNReal.ofReal (w i x)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i x), hsumK x hx,
        ENNReal.ofReal_one]
    · rw [indicator_of_notMem hx]
      exact bot_le
  have hresL : 1 - L ≤ η' := by
    calc
      _ ≤ 1 - ξ.toMeasure K := tsub_le_tsub_left hL _
      _ = ξ.toMeasure Kᶜ := by
        rw [measure_compl hK.isClosed.measurableSet (measure_ne_top _ _), measure_univ]
      _ ≤ η' := hmassK
  have hres : Tendsto (fun j => 1 - M j) atTop (𝓝 (1 - L)) :=
    (ENNReal.tendsto_sub (Or.inl ENNReal.one_ne_top)).comp
      (tendsto_const_nhds.prodMk_nhds hML)
  filter_upwards [hres.eventually_lt tendsto_const_nhds (hresL.trans_lt hη')] with j hj
  obtain ⟨π, μr, νr, hπ, hμr, hνr, hμmass, hνmass, hcost⟩ :=
    exists_matching_coupling (μ j).toMeasure (ν j).toMeasure ρ ρ hρ hρ hs hs
  rw [tsum_fintype] at hμmass hνmass
  refine ⟨π, μr, νr, hπ, hμr, hνr, hμmass.le.trans hj.le, hνmass.le.trans hj.le, ?_⟩
  intro D cost G H hG hH hD hGH
  refine hcost D cost G H hG hH (fun i x y hx hy => hD x y (hdiam i x y ?_ ?_)) hGH
  · intro h
    exact hx (by simp [ρ, h])
  · intro h
    exact hy (by simp [ρ, h])

end SigmaModel.EntropyMoments
