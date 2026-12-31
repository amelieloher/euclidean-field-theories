module

public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariation
public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariationComplete
public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariationReal
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! TV estimates for the passage to the plane in L7307. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel.CountSidesLimit

/-- Summing comparable-side comparisons by doubling. The majorant pays for the
first step and the remaining tail at twice the side. -/
theorem doubling_tv_bound {X : Type*} [MeasurableSpace X] (μ : ℕ → Measure X)
    (P : ℕ → Prop) (hP : ∀ {R U}, R ≤ U → P R → P U)
    (hpos : ∀ R, P R → 0 < R) (e F : ℕ → ℝ≥0∞)
    (hstep : ∀ R U, P R → R ≤ U → U ≤ 2 * R → Bg.tv (μ R) (μ U) ≤ e R)
    (hsum : ∀ R, P R → e R + F (2 * R) ≤ F R) :
    ∀ R U, P R → R ≤ U → Bg.tv (μ R) (μ U) ≤ F R := by
  have H (k : ℕ) : ∀ R U, U - R = k → P R → R ≤ U →
      Bg.tv (μ R) (μ U) ≤ F R := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro R U hk hR hRU
      by_cases h : U ≤ 2 * R
      · exact (hstep R U hR hRU h).trans ((le_self_add).trans (hsum R hR))
      · have hp := hpos R hR
        have ht : R ≤ 2 * R := by omega
        have hu : 2 * R ≤ U := by omega
        have hi := ih (U - 2 * R) (by omega) (2 * R) U rfl (hP ht hR) hu
        exact (Bg.TotalVariation.triangle _ (μ (2 * R)) _).trans
          ((add_le_add (hstep R (2 * R) hR ht le_rfl) hi).trans (hsum R hR))
  exact fun R U hR hRU => H (U - R) R U rfl hR hRU

private theorem tv_cauchy_of_tail {X : Type*} [MeasurableSpace X]
    (μ : ℕ → ProbabilityMeasure X) (P : ℕ → Prop) (hP : ∀ᶠ R in atTop, P R)
    (F : ℕ → ℝ≥0∞) (hF : Tendsto F atTop (𝓝 0))
    (htail : ∀ R U, P R → R ≤ U → Bg.tv (μ R : Measure X) (μ U) ≤ F R)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ N, ∀ i j, N ≤ i → N ≤ j → Bg.tv (μ i : Measure X) (μ j) ≤ ε := by
  have hsmall : ∀ᶠ R in atTop, F R < ε := hF.eventually (eventually_lt_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hP.and hsmall)
  refine ⟨N, fun i j hi hj => ?_⟩
  rcases le_total i j with hij | hij
  · exact (htail i j (hN i hi).1 hij).trans (hN i hi).2.le
  · rw [Bg.TotalVariation.symm]
    exact (htail j i (hN j hj).1 hij).trans (hN j hj).2.le

private theorem tendsto_tv_of_eventual {X : Type*} [MeasurableSpace X]
    (μ : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure X)
    (hν : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ i, N ≤ i → Bg.tv (μ i : Measure X) ν ≤ ε) :
    Tendsto (fun R => Bg.tv (μ R : Measure X) ν) atTop (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun a ha => (not_lt_zero ha).elim, fun b hb => ?_⟩
  obtain ⟨ε, hε, hεb⟩ := exists_between hb
  obtain ⟨N, hN⟩ := hν ε hε
  exact eventually_atTop.mpr ⟨N, fun i hi => (hN i hi).trans_lt hεb⟩

private theorem tv_bound_of_limit {X : Type*} [MeasurableSpace X]
    (μ : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure X)
    (hν : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ i, N ≤ i → Bg.tv (μ i : Measure X) ν ≤ ε)
    (R : ℕ) (b : ℝ≥0∞)
    (htail : ∀ U, R ≤ U → Bg.tv (μ R : Measure X) (μ U) ≤ b) :
    Bg.tv (μ R : Measure X) ν ≤ b := by
  refine ENNReal.le_of_forall_pos_le_add (a := Bg.tv (μ R : Measure X) ν) (b := b) ?_
  intro ε hε _
  have he : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) := ENNReal.coe_pos.mpr hε
  obtain ⟨N, hN⟩ := hν ε he
  have hu := htail (max R N) (le_max_left R N)
  have hv := hN (max R N) (le_max_right R N)
  exact (Bg.TotalVariation.triangle (μ R : Measure X) (μ (max R N)) ν).trans
    (add_le_add hu hv)

/-- A vanishing uniform tail bound yields a TV limit with the same bound at every
index where the tail estimate holds. -/
theorem tv_limit_of_tail {X : Type*} [MeasurableSpace X]
    (μ : ℕ → ProbabilityMeasure X) (P : ℕ → Prop) (hP : ∀ᶠ R in atTop, P R)
    (F : ℕ → ℝ≥0∞) (hF : Tendsto F atTop (𝓝 0))
    (htail : ∀ R U, P R → R ≤ U → Bg.tv (μ R : Measure X) (μ U) ≤ F R) :
    ∃ ν : ProbabilityMeasure X, Tendsto (fun R => Bg.tv (μ R : Measure X) ν) atTop (𝓝 0) ∧
      ∀ R, P R → Bg.tv (μ R : Measure X) ν ≤ F R := by
  have hc : ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ N, ∀ i j, N ≤ i → N ≤ j → Bg.tv (μ i : Measure X) (μ j) ≤ ε :=
    tv_cauchy_of_tail μ P hP F hF htail
  have hcomplete : ∃ ν : ProbabilityMeasure X, ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ N, ∀ i, N ≤ i → Bg.tv (μ i : Measure X) ν ≤ ε :=
    Bg.TotalVariationComplete.proof X μ hc
  obtain ⟨ν, hν⟩ := hcomplete
  exact ⟨ν, tendsto_tv_of_eventual μ ν hν,
    fun R hR => tv_bound_of_limit μ ν hν R (F R) (fun U hRU => htail R U hR hRU)⟩

/-- Total variation convergence of probability laws implies weak convergence. -/
theorem tv_tendsto_weak {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] {ι : Type*} {l : Filter ι}
    {μ : ι → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (h : Tendsto (fun i => Bg.tv (μ i : Measure X) ν) l (𝓝 0)) :
    Tendsto μ l (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (2 * (‖f‖ + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [h.eventually (eventually_lt_nhds
    (ENNReal.ofReal_pos.mpr hδ))] with i hi
  have hh := (Bg.TotalVariationReal.proof X (μ i) ν δ hδ.le).2 hi.le
    ℝ f (‖f‖) f.continuous.stronglyMeasurable (fun x => f.norm_coe_le_norm x)
  rw [dist_eq_norm]
  refine hh.trans_lt ?_
  have hd : 2 * (‖f‖ + 1) * δ = ε := by
    dsimp [δ]
    field_simp
  linarith

end SigmaModel.CountSidesLimit
