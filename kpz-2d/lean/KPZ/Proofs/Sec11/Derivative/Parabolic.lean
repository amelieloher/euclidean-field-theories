module

import KPZ.Proofs.Sec11.LimitHeights.Spatial
import KPZ.Proofs.Sec11.LimitMaximum.Anchor
public import KPZ.Proofs.Sec11.Derivative.PrelimitRate
public import KPZ.Statements.Sec10.Boxes
public import KPZ.Statements.Sec10.Stationary
import KPZ.Proofs.Sec11.Derivative.ExtraHeat
import KPZ.Proofs.Sec11.Derivative.HeightReadout
import KPZ.Proofs.Sec11.Derivative.ConvolutionBound
import KPZ.Proofs.Sec11.Derivative.HeightBounds
import KPZ.Proofs.Sec11.Derivative.Box
import KPZ.Proofs.Sec11.Derivative.Scales
import KPZ.Proofs.Sec11.Derivative.StationaryStart
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Sanity
import Mathlib.Analysis.Real.Pi.Bounds
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! # The parabolic envelope of the two removed integrals -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.DerivativeProof

private theorem linear_parabolic (D : ℝ) {τ : ℝ} (hτ : 0 < τ) (x y : Plane) :
    D * ‖x‖ - ‖y - x‖ ^ 2 / (2 * τ) ≤
      2 * τ * D ^ 2 + ‖y‖ ^ 2 / (2 * τ) - ‖x‖ ^ 2 / (8 * τ) := by
  have hn : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by
    simpa only [sub_sub_cancel, add_comm ‖y‖] using norm_sub_le y (y - x)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hsq : ‖x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖y - x‖ ^ 2 := by
    nlinarith only [hs, sq_nonneg (‖y‖ - ‖y - x‖)]
  have he : ‖x‖ ^ 2 / (4 * τ) ≤ ‖y‖ ^ 2 / (2 * τ) + ‖y - x‖ ^ 2 / (2 * τ) := by
    field_simp [hτ.ne'] at *
    nlinarith only [hsq]
  have hl : D * ‖x‖ ≤ 2 * τ * D ^ 2 + ‖x‖ ^ 2 / (8 * τ) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < 8 * τ by positivity)
    rw [add_mul, div_mul_cancel₀ _ (by positivity)]
    nlinarith only [sq_nonneg (‖x‖ - 4 * τ * D)]
  have hh : ‖x‖ ^ 2 / (4 * τ) = 2 * (‖x‖ ^ 2 / (8 * τ)) := by
    field_simp
    ring
  rw [hh] at he
  linarith only [he, hl]

/-- A real random variable that converges in law has tight absolute values. -/
public theorem eventually_scalar_bound
    {Ω' : Type} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
    {Ω : ℕ → Type} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {X : ∀ i, Ω i → ℝ} {Y : Ω' → ℝ}
    (hX : TendstoInDistribution X atTop Y μ P) {p : ℝ≥0∞} (hp : 0 < p) :
    ∃ B > (0 : ℝ), ∀ᶠ n in atTop, μ n {ω | B < |X n ω|} < p := by
  let U (i : ℕ) := {x : ℝ | (i : ℝ) ≤ |x|}
  have hU (i : ℕ) : IsClosed (U i) := isClosed_le continuous_const continuous_abs
  have ha : Antitone U := by
    intro i j hij x hx
    exact (Nat.cast_le.mpr hij).trans (show (j : ℝ) ≤ |x| from hx)
  have he : ⋂ i, U i = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    obtain ⟨i, hi⟩ := exists_nat_gt |x|
    exact hi.not_ge (mem_iInter.mp hx i)
  have ht := tendsto_measure_iInter_atTop (μ := P.map Y)
    (fun i => (hU i).nullMeasurableSet) ha ⟨0, measure_ne_top _ _⟩
  rw [he, measure_empty] at ht
  obtain ⟨i, hi, hpos⟩ := ((ht.eventually_lt_const hp).and
    (eventually_gt_atTop (0 : ℕ))).exists
  refine ⟨i, by exact_mod_cast hpos, ?_⟩
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hX.tendsto (hU i)
  filter_upwards [eventually_lt_of_limsup_lt (hlim.trans_lt hi)] with n hn
  change (μ n).map (X n) (U i) < p at hn
  rw [Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable n) (hU i).measurableSet] at hn
  exact (measure_mono fun _ hx => (show (i : ℝ) < |X n _| from hx).le).trans_lt hn

/-- On events with arbitrarily small exceptional probability, the centered
one-unit and two-unit starting profiles times the shifted free kernel have
a common parabolic upper envelope after division by the full mass. -/
public theorem eventually_normalized_parabolic {η : Mollifier} {Cw : ℝ} (hCw : 1 ≤ Cw)
    (hbox : PeriodicBoxBounds.Stmt) (hheight : StationaryHeightBounds.Stmt)
    {δ c G : ℝ} (hG : HasUniformGrowthBounds η Cw δ c G)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Landscape × LimitHeight} {S : ℕ → StationaryScale η Cw}
    (hS : StrongLimitAlong P Z S) (d : DerivativeDisk) {p : ℝ≥0∞} (hp : 0 < p) :
    ∃ V > 0, ∀ᶠ n in atTop,
      (S n).P {ω | ¬ ∀ (j : ℝ), (j = 1 ∨ j = 2) → ∀ x : Plane,
        let a := (S n).T * d.times.1.1
        let b := (S n).T * d.times.1.2
        let R := (S n).radius η
        let A := (S n).size η (S n).T
        let H := center (S n).side ((S n).H a ω)
        let B := smoothedHeight 1 ((S n).H b ω) (R • d.endpoint) -
          cellMean (S n).side ((S n).H a ω)
        smoothedHeight j H (R • x) +
          freeHeight η (S n).d (S n).v (S n).ξ (a + 1) (b + 1) (R • x) (R • d.endpoint) ω -
            B ≤ A * (V - ‖x‖ ^ 2 / (8 * (d.times.1.2 - d.times.1.1)))} < p := by
  let τ := d.times.1.2 - d.times.1.1
  have hτ : 0 < τ := sub_pos.mpr d.times.2
  let a (n : ℕ) := (S n).T * d.times.1.1
  let b (n : ℕ) := (S n).T * d.times.1.2
  let Y (n : ℕ) (ω : (S n).Ω) :=
    (S n).heightSlice d.times.1.2 ω d.endpoint - (S n).heightSlice d.times.1.1 ω 0
  let F (z : (Fin 0 → KernelSlice) × (Fin 2 → Height)) := z.2 1 d.endpoint - z.2 0 0
  have hF : Continuous F := by unfold F; fun_prop
  have hY := (hS.2.2 0 2 Fin.elim0 ![d.times.1.1, d.times.1.2]).continuous_comp hF
  have hY' : TendstoInDistribution Y atTop _ (fun n => (S n).P) P := hY
  let e := min (p / 4) 1
  have he : 0 < e := lt_min (ENNReal.div_pos hp.ne' (by norm_num)) zero_lt_one
  have h₃e : e + e + e < p := by
    by_cases hpt : p = ⊤
    · simp [e, hpt, ENNReal.add_lt_top]
    · have hq : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpt
      have hh : p / 4 + p / 4 + p / 4 < p := by
        rw [← ENNReal.ofReal_toReal hpt, ← ENNReal.ofReal_ofNat (n := 4),
          ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by linarith, hq⟩
      exact (add_le_add (add_le_add (min_le_left _ _) (min_le_left _ _)) (min_le_left _ _)).trans_lt hh
  have het : e ≠ ⊤ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  have he₁ : 0 < e.toReal := ENNReal.toReal_pos he.ne' het
  obtain ⟨D, hD, hD'⟩ := eventually_rescaled_box hCw hbox hG hS.1 hτ
    (fun n => a n + 1) he₁
  obtain ⟨L, hL, hL'⟩ := eventually_rescaled_height hCw hheight hG hS.1 a he₁
  obtain ⟨Q, hQ, hQ'⟩ := eventually_scalar_bound hY' he
  let V := L + Real.log 2 + L ^ 2 + Q + D * (1 + ‖d.endpoint‖) +
    2 * τ * (L + D) ^ 2 + ‖d.endpoint‖ ^ 2 / (2 * τ)
  have hV : 0 < V := by
    dsimp [V]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  refine ⟨V, hV, ?_⟩
  filter_upwards [hD', hL', hQ', hS.1.1.eventually_ge_atTop (1 : ℝ),
    (time_mul_tendsto hS.1 hτ).eventually_ge_atTop (2 : ℝ)] with n hnd hnl hnq hT htime
  let S₀ := S n
  let T := S₀.T
  let A := S₀.size η T
  let R := S₀.radius η
  let y := d.endpoint
  let γ := velocity η S₀.d S₀.v S₀.Pp S₀.ξp
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hA₁ : 1 ≤ A := one_le_twoEndedGrowthSize η S₀.v S₀.Pp S₀.d S₀.ξp T
  have hA : 0 < A := zero_lt_one.trans_le hA₁
  have hR : 0 < R := Real.sqrt_pos.mpr (mul_pos hT₀ hA)
  have hRT : R ^ 2 = T * A := Real.sq_sqrt (mul_nonneg hT₀.le hA.le)
  let E₁ := {ω : S₀.Ω | ¬ ∀ x y' : Plane,
    |twoEndedHeight η S₀.d S₀.v S₀.ξ (a n + 1) (a n + 1 + T * τ)
      (R • x) (R • y') ω - γ * (T * τ)| ≤ D * A * (1 + ‖x‖ + ‖y'‖)}
  let E₂ := {ω : S₀.Ω | ¬ ∀ x : Plane,
    |smoothedHeight 1 (center S₀.side (S₀.H (a n) ω)) (R • x) -
      smoothedHeight 1 (center S₀.side (S₀.H (a n) ω)) 0| ≤ L * A * (1 + ‖x‖)}
  let E₃ := {ω : S₀.Ω | Q < |Y n ω|}
  have hm₁ : S₀.P E₁ < e := by
    rw [ENNReal.ofReal_toReal het] at hnd
    exact hnd
  have hm₂ : S₀.P E₂ < e := by
    rw [ENNReal.ofReal_toReal het] at hnl
    exact hnl
  have hm₃ : S₀.P E₃ < e := hnq
  have hmeasure : S₀.P ((E₁ ∪ E₂) ∪ E₃) < p :=
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)).trans_lt
      ((add_le_add (add_le_add hm₁.le hm₂.le) hm₃.le).trans_lt h₃e)
  refine (measure_mono_ae (t := (E₁ ∪ E₂) ∪ E₃) ?_).trans_lt hmeasure
  filter_upwards [LimitHeights.periodic_ae S₀ (a n), centered_start_support S₀ (a n),
    KPZ.stationaryScale_heightSlice_apply_ae S₀ d.times.1.1,
    KPZ.stationaryScale_heightSlice_apply_ae S₀ d.times.1.2]
    with ω hper hcper hs ht hf
  by_contra hb
  have hn₁ : ∀ x y' : Plane,
      |twoEndedHeight η S₀.d S₀.v S₀.ξ (a n + 1) (a n + 1 + T * τ)
        (R • x) (R • y') ω - γ * (T * τ)| ≤ D * A * (1 + ‖x‖ + ‖y'‖) :=
    not_not.mp fun h => hb (Or.inl (Or.inl h))
  let H := center S₀.side (S₀.H (a n) ω)
  let B₀ := smoothedHeight 1 H 0
  let B := smoothedHeight 1 (S₀.H (b n) ω) (R • y) - cellMean S₀.side (S₀.H (a n) ω)
  have hn₂ : ∀ x : Plane, |smoothedHeight 1 H (R • x) - B₀| ≤ L * A * (1 + ‖x‖) :=
    not_not.mp fun h => hb (Or.inl (Or.inr h))
  have hn₃ : |Y n ω| ≤ Q := le_of_not_gt (fun h => hb (Or.inr h))
  have hl : 0 < S₀.side := (by norm_num : (0 : ℝ≥0∞) < 8).trans_le S₀.side_ge
  have hB : B - B₀ = γ * (T * τ) + A * Y n ω := by
    change _ = _ + A * (S₀.heightSlice d.times.1.2 ω y - S₀.heightSlice d.times.1.1 ω 0)
    rw [hs, ht, show R • (0 : Plane) = 0 by simp]
    dsimp only [B₀, H]
    rw [smoothedHeight_center hl S₀.side_lt hper _ one_pos]
    dsimp only [B, B₀, H, a, b, S₀, T, A, γ, τ, R]
    field_simp [show ((S n).size η (S n).T) ≠ 0 from hA.ne']
    ring
  have hF (x : Plane) :
      freeHeight η S₀.d S₀.v S₀.ξ (a n + 1) (a n + 1 + T * τ) (R • x) (R • y) ω =
        twoEndedHeight η S₀.d S₀.v S₀.ξ (a n + 1) (a n + 1 + T * τ) (R • x) (R • y) ω -
          A * (‖y - x‖ ^ 2 / (2 * τ)) - Real.log (2 * Real.pi * (T * τ)) :=
    prelimit_free_parabolic (η := η) S₀.toKernelScale hτ hT₀ (a n + 1) x y ω
  have hlog : 0 ≤ Real.log (2 * Real.pi * (T * τ)) := Real.log_nonneg (by
    have := Real.pi_gt_three
    nlinarith only [this, htime, mul_nonneg (show 0 ≤ Real.pi - 3 by linarith)
      (show 0 ≤ T * τ - 2 by linarith)])
  let slope := L * A / R
  have hslope : 0 ≤ slope := by dsimp [slope]; positivity
  have hslope' : slope ^ 2 ≤ A * L ^ 2 := by
    dsimp [slope]
    rw [div_pow, hRT, div_le_iff₀ (mul_pos hT₀ hA)]
    have hh := mul_le_mul_of_nonneg_right hT (show 0 ≤ (L * A) ^ 2 by positivity)
    linarith only [hh]
  have hlin (z : Plane) : smoothedHeight 1 H z ≤ B₀ + L * A + slope * ‖z‖ := by
    have hx := (le_abs_self _).trans (hn₂ (R⁻¹ • z))
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)] at hx
    dsimp [slope]
    rw [div_eq_mul_inv]
    rw [mul_add, mul_one] at hx
    ring_nf at hx ⊢
    linarith only [hx]
  obtain ⟨U, hU⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl S₀.side_lt (h := H) hcper.1
  have hjbound (j : ℝ) (hj : j = 1 ∨ j = 2) (x : Plane) :
      smoothedHeight j H (R • x) - B₀ ≤ A * (L * (1 + ‖x‖) + Real.log 2 + L ^ 2) := by
    rcases hj with rfl | rfl
    · have hx := (le_abs_self _).trans (hn₂ x)
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      nlinarith only [hx, mul_nonneg hA.le this, mul_nonneg hA.le (sq_nonneg L)]
    · have hh := smoothedHeight_two_upper (fun z => (le_abs_self _).trans (hU z)) hslope hlin (R • x)
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, Real.exp_le_exp,
        norm_smul, Real.norm_of_nonneg hR.le] at hh
      have hm : slope * (R * ‖x‖) = L * A * ‖x‖ := by dsimp [slope]; field_simp
      rw [hm, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hh
      have hl' := mul_le_mul_of_nonneg_right hA₁ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      ring_nf at hh hl' ⊢
      linarith only [hh, hslope', hl']
  apply hf
  intro j hj x
  change smoothedHeight j H (R • x) +
    freeHeight η S₀.d S₀.v S₀.ξ (a n + 1) (b n + 1) (R • x) (R • y) ω - B ≤
      A * (V - ‖x‖ ^ 2 / (8 * τ))
  rw [show b n + 1 = a n + 1 + T * τ by dsimp [a, b, T, S₀, τ]; ring, hF x]
  have hd := (le_abs_self _).trans (hn₁ x y)
  have hYq := (neg_le_abs _).trans hn₃
  have hqA := mul_le_mul_of_nonneg_left hYq hA.le
  have hpA := mul_le_mul_of_nonneg_left (linear_parabolic (L + D) hτ x y) hA.le
  have hjA := hjbound j hj x
  change _ ≤ A * (L + Real.log 2 + L ^ 2 + Q + D * (1 + ‖y‖) +
    2 * τ * (L + D) ^ 2 + ‖y‖ ^ 2 / (2 * τ) - ‖x‖ ^ 2 / (8 * τ))
  ring_nf at hd hB hqA hpA hjA hlog ⊢
  linarith only [hd, hB, hlog, hqA, hpA, hjA]

end KPZ.DerivativeProof
