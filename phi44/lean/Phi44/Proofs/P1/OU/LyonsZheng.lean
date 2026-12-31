module

public import Phi44.Defs.P1b.Dynamics
public import Phi44.Proofs.P1.OU.NoiseIncrement
public import Phi44.Proofs.P1.OU.GaussianFourth
import Phi44.Proofs.P1.OU.RiemannSum
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# The Lyons–Zheng bound for the Langevin dynamics

Theorem D, Step 1 (paper line 4946): for a reversible solution of (e.langevin) and a finitely supported
weight `a`, the increment `∑ₓ aₓ (φ(t,x) − φ(s,x))` is half the difference of the noise increment
`N` of the forward equation and the noise increment `N̂` of the time-reversed path. By reversibility
`N̂` has the law of `N`, which is Gaussian, so the fourth moment of the increment is at most
`ouGauss4 · (2 (t−s) ∑ aₓ²)²`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Phi44.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m g : ℝ} {μ : Measure Field}
  {ξ : (ℝ × Site → ℝ) → Ω → ℝ} {φ : ℝ → Ω → Field}

/-- `∑ₓ aₓ ψ(x)` -/
private def ouPair (F : Finset Site) (a : Site → ℝ) (ψ : Field) : ℝ := ∑ x ∈ F, a x * ψ x

/-- `∑ₓ aₓ (Δψ − mψ − gψ³)(x)` -/
private def ouDrift (m g : ℝ) (F : Finset Site) (a : Site → ℝ) (ψ : Field) : ℝ :=
  ∑ x ∈ F, a x * langevinDrift m g ψ x

omit [MeasurableSpace Ω] in
private theorem ou_continuousOn_langevinDrift (m g : ℝ) (x : Site) {ω : Ω}
    (hc : ∀ y : Site, ContinuousOn (fun r => φ r ω y) (Ici 0)) :
    ContinuousOn (fun r => langevinDrift m g (φ r ω) x) (Ici 0) := by
  unfold langevinDrift latticeLaplacian
  refine ContinuousOn.sub (ContinuousOn.sub ?_ (ContinuousOn.mul continuousOn_const (hc x))) ?_
  · exact continuousOn_finsetSum _ fun k _ =>
      ((((hc _).add (hc _)).sub (continuousOn_const.mul (hc x))))
  · exact ContinuousOn.mul continuousOn_const ((hc x).pow 3)

omit [MeasurableSpace Ω] in
private theorem ou_continuousOn_drift (m g : ℝ) (F : Finset Site) (a : Site → ℝ) {ω : Ω}
    (hc : ∀ y : Site, ContinuousOn (fun r => φ r ω y) (Ici 0)) :
    ContinuousOn (fun r => ouDrift m g F a (φ r ω)) (Ici 0) :=
  continuousOn_finsetSum _ fun x _ =>
    ContinuousOn.mul continuousOn_const (ou_continuousOn_langevinDrift m g x hc)

/-- The forward equation tested against `a`: `Δφ − ∫ drift = N` almost surely. -/
private theorem ou_forward (hφ : IsLangevinSolution m g μ ξ φ P) (F : Finset Site) (a : Site → ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∀ᵐ ω ∂P, ContinuousOn (fun r => ouDrift m g F a (φ r ω)) (Ici 0) ∧
      ouPair F a (φ t ω) - ouPair F a (φ s ω) - ∫ r in s..t, ouDrift m g F a (φ r ω) =
        Real.sqrt 2 * ∑ x ∈ F, a x * (ξ (timeSiteIndicator t x) ω - ξ (timeSiteIndicator s x) ω) := by
  have ht0 : 0 ≤ t := hs.trans hst
  filter_upwards [hφ.continuous, ae_all_iff.2 fun x => hφ.integral_eq t ht0 x,
    ae_all_iff.2 fun x => hφ.integral_eq s hs x] with ω hc h1 h2
  refine ⟨ou_continuousOn_drift m g F a hc, ?_⟩
  have hint : ∀ x : Site, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      IntervalIntegrable (fun r => langevinDrift m g (φ r ω) x) volume u v := fun x u v hu hv =>
    ((ou_continuousOn_langevinDrift m g x hc).mono (by
      intro r hr
      exact le_trans (le_min hu hv) hr.1)).intervalIntegrable
  have hx : ∀ x : Site, φ t ω x - φ s ω x = (∫ r in s..t, langevinDrift m g (φ r ω) x) +
      Real.sqrt 2 * (ξ (timeSiteIndicator t x) ω - ξ (timeSiteIndicator s x) ω) := by
    intro x
    rw [h1 x, h2 x, ← intervalIntegral.integral_interval_sub_left (hint x 0 t le_rfl ht0)
      (hint x 0 s le_rfl hs)]
    ring
  unfold ouPair ouDrift
  rw [intervalIntegral.integral_finsetSum fun x _ => (hint x s t hs ht0).const_mul (a x)]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have := hx x
  linear_combination a x * this

/-- The Riemann-sum functional: `y 0` is the field at time `t`, `y 1` the field at time `s`, `y (i+2)` the
field at time `s + i h`. -/
private def ouRS (m g : ℝ) (F : Finset Site) (a : Site → ℝ) (n : ℕ) (h : ℝ)
    (y : Fin (n + 1 + 2) → Field) : ℝ :=
  ouPair F a (y 0) - ouPair F a (y 1) - h * ∑ i : Fin (n + 1), ouDrift m g F a (y i.succ.succ)

private theorem measurable_ouRS (m g : ℝ) (F : Finset Site) (a : Site → ℝ) (n : ℕ) (h : ℝ) :
    Measurable (ouRS m g F a n h) := by
  unfold ouRS ouPair ouDrift langevinDrift latticeLaplacian
  fun_prop

/-- The grid of times `t, s, s + 0h, …, s + nh`. -/
private def ouGrid (s t h : ℝ) (n : ℕ) : Fin (n + 1 + 2) → ℝ :=
  Fin.cons t (Fin.cons s (fun i : Fin (n + 1) => s + i * h))

private theorem ouGrid_mem {s t : ℝ} (hst : s ≤ t) (n : ℕ) (j : Fin (n + 1 + 2)) :
    ouGrid s t ((t - s) / ((n : ℝ) + 1)) n j ∈ Icc s t := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun i => ?_) j) j
  · simp [ouGrid, hst]
  · simp [ouGrid, hst]
  · simp only [ouGrid, Fin.cons_succ]
    have hi : ((i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    have h0 : 0 ≤ (t - s) / ((n : ℝ) + 1) := div_nonneg (by linarith) hpos.le
    refine ⟨by nlinarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ i)], ?_⟩
    have : ((i : ℕ) : ℝ) * ((t - s) / ((n : ℝ) + 1)) ≤ (n : ℝ) * ((t - s) / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right hi h0
    have h2 : (n : ℝ) * ((t - s) / ((n : ℝ) + 1)) ≤ t - s := by
      rw [← mul_div_assoc, div_le_iff₀ hpos]; nlinarith
    linarith

/-- The reversed noise increment has the law of the forward one (Lyons–Zheng, paper line 4946). -/
private theorem ou_reversal_law [IsProbabilityMeasure P] (hφ : IsLangevinSolution m g μ ξ φ P)
    (hrev : IsReversibleProcess φ P) (F : Finset Site) (a : Site → ℝ) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) :
    P.map (fun ω => ouPair F a (φ t ω) - ouPair F a (φ s ω) - ∫ r in s..t, ouDrift m g F a (φ r ω)) =
    P.map (fun ω => ouPair F a (φ s ω) - ouPair F a (φ t ω) - ∫ r in s..t, ouDrift m g F a (φ r ω)) := by
  set T : ℝ := s + t with hT
  set h : ℕ → ℝ := fun n => (t - s) / ((n : ℝ) + 1) with hh
  have hmφ := hrev.1
  have hgm := ouGrid_mem hst
  have hTm : ∀ n j, T - ouGrid s t (h n) n j ∈ Icc s t := fun n j => by
    have := hgm n j
    exact ⟨by simp only [hT]; linarith [this.2], by simp only [hT]; linarith [this.1]⟩
  let Y : ∀ n, Ω → (Fin (n + 1 + 2) → Field) := fun n ω j => φ (ouGrid s t (h n) n j) ω
  let Y' : ∀ n, Ω → (Fin (n + 1 + 2) → Field) := fun n ω j => φ (T - ouGrid s t (h n) n j) ω
  have hYm : ∀ n, AEMeasurable (Y n) P := fun n =>
    aemeasurable_pi_iff.2 fun j => hmφ _ (hs.trans (hgm n j).1)
  have hY'm : ∀ n, AEMeasurable (Y' n) P := fun n =>
    aemeasurable_pi_iff.2 fun j => hmφ _ (hs.trans (hTm n j).1)
  have hlawY : ∀ n, P.map (Y' n) = P.map (Y n) := fun n =>
    (hrev.2 T (by simp only [hT]; linarith) (n + 1 + 2) (ouGrid s t (h n) n) fun j =>
      ⟨hs.trans (hgm n j).1, by simp only [hT]; linarith [(hgm n j).2]⟩)
  let RS : ∀ n, Ω → ℝ := fun n ω => ouRS m g F a n (h n) (Y n ω)
  let RS' : ∀ n, Ω → ℝ := fun n ω => ouRS m g F a n (h n) (Y' n ω)
  have hlawRS : ∀ n, P.map (RS' n) = P.map (RS n) := fun n => by
    have e1 := AEMeasurable.map_map_of_aemeasurable (measurable_ouRS m g F a n (h n)).aemeasurable (hYm n)
    have e2 := AEMeasurable.map_map_of_aemeasurable (measurable_ouRS m g F a n (h n)).aemeasurable (hY'm n)
    have : P.map (RS n) = (P.map (Y n)).map (ouRS m g F a n (h n)) := e1.symm
    rw [this, ← hlawY n]
    exact e2.symm
  have hRS : ∀ n ω, RS n ω = ouPair F a (φ t ω) - ouPair F a (φ s ω) -
      h n * ∑ i ∈ Finset.range (n + 1), ouDrift m g F a (φ (s + i * h n) ω) := by
    intro n ω
    simp only [RS, Y, ouRS, ouGrid, Fin.cons_zero, Fin.cons_succ, Fin.cons_one]
    rw [Fin.sum_univ_eq_sum_range (fun i => ouDrift m g F a (φ (s + i * h n) ω)) (n + 1)]
  have hRS' : ∀ n ω, RS' n ω = ouPair F a (φ s ω) - ouPair F a (φ t ω) -
      h n * ∑ i ∈ Finset.range (n + 1), ouDrift m g F a (φ (T - (s + i * h n)) ω) := by
    intro n ω
    simp only [RS', Y', ouRS, ouGrid, Fin.cons_zero, Fin.cons_succ, Fin.cons_one]
    rw [Fin.sum_univ_eq_sum_range (fun i => ouDrift m g F a (φ (T - (s + i * h n)) ω)) (n + 1)]
    simp only [hT, add_sub_cancel_right, add_sub_cancel_left]
  have hTt : T - t = s := by simp only [hT]; ring
  have hTs : T - s = t := by simp only [hT]; ring
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun n => RS n ω) atTop
      (𝓝 (ouPair F a (φ t ω) - ouPair F a (φ s ω) - ∫ r in s..t, ouDrift m g F a (φ r ω))) ∧
      Tendsto (fun n => RS' n ω) atTop
      (𝓝 (ouPair F a (φ s ω) - ouPair F a (φ t ω) - ∫ r in s..t, ouDrift m g F a (φ r ω))) := by
    filter_upwards [hφ.continuous] with ω hc
    have hA := ou_continuousOn_drift m g F a hc
    have hf : ContinuousOn (fun r => ouDrift m g F a (φ r ω)) (Icc s t) :=
      hA.mono fun r hr => (show (0 : ℝ) ≤ r from hs.trans hr.1)
    have hf' : ContinuousOn (fun r => ouDrift m g F a (φ (T - r) ω)) (Icc s t) :=
      hA.comp (continuousOn_const.sub continuousOn_id) fun r hr => by
        have : T - r ∈ Icc s t := ⟨by simp only [hT]; linarith [hr.2], by simp only [hT]; linarith [hr.1]⟩
        exact (show (0 : ℝ) ≤ T - r from hs.trans this.1)
    have h1 := ou_tendsto_riemann_sum hst hf
    have h2 := ou_tendsto_riemann_sum hst hf'
    rw [intervalIntegral.integral_comp_sub_left (fun r => ouDrift m g F a (φ r ω)) T, hTt, hTs] at h2
    exact ⟨((tendsto_const_nhds.sub h1).congr fun n => (hRS n ω).symm),
      ((tendsto_const_nhds.sub h2).congr fun n => (hRS' n ω).symm)⟩
  have hRSm : ∀ n, AEMeasurable (RS n) P := fun n =>
    (measurable_ouRS m g F a n (h n)).comp_aemeasurable (hYm n)
  have hRS'm : ∀ n, AEMeasurable (RS' n) P := fun n =>
    (measurable_ouRS m g F a n (h n)).comp_aemeasurable (hY'm n)
  have hNm := aemeasurable_of_tendsto_metrizable_ae atTop hRSm (hconv.mono fun ω hω => hω.1)
  have hN'm := aemeasurable_of_tendsto_metrizable_ae atTop hRS'm (hconv.mono fun ω hω => hω.2)
  have d1 := tendstoInDistribution_of_ae_tendsto (l := atTop) hRSm hNm (hconv.mono fun ω hω => hω.1)
  have d2 := tendstoInDistribution_of_ae_tendsto (l := atTop) hRS'm hN'm (hconv.mono fun ω hω => hω.2)
  have d2' : Tendsto (β := ProbabilityMeasure ℝ) (fun n => (⟨P.map (RS n), inferInstance⟩ : ProbabilityMeasure ℝ)) atTop
      (𝓝 (⟨P.map _, inferInstance⟩ : ProbabilityMeasure ℝ)) := d2.tendsto.congr fun n => Subtype.ext (hlawRS n)
  have d1' : Tendsto (β := ProbabilityMeasure ℝ) (fun n =>
      (⟨P.map (RS n), inferInstance⟩ : ProbabilityMeasure ℝ)) atTop
      (𝓝 (⟨P.map _, inferInstance⟩ : ProbabilityMeasure ℝ)) := d1.tendsto
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique d1' d2')

private theorem ou_enorm_pow_four_le (u w : ℝ) :
    2 * ‖(u - w) / 2‖ₑ ^ 4 ≤ ‖u‖ₑ ^ 4 + ‖w‖ₑ ^ 4 := by
  have h : ∀ z : ℝ, ‖z‖ₑ ^ 4 = ENNReal.ofReal (z ^ 4) := fun z => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs]
    exact congrArg ENNReal.ofReal (Even.pow_abs (by decide) z)
  rw [h, h, h, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [this, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [sq_nonneg (u - w), sq_nonneg (u + w), sq_nonneg (u ^ 2 - w ^ 2), sq_nonneg (u ^ 2 + w ^ 2),
    sq_nonneg (u * w)]

/-- **Lyons–Zheng bound** (Theorem D, Step 1, paper line 4946): for a reversible solution of
(e.langevin) and a finitely supported weight `a`, the fourth moment of `∑ₓ aₓ (φ(t,x) − φ(s,x))`
is at most `ouGauss4 · (2 (t−s) ∑ₓ aₓ²)²`. -/
public theorem ou_langevin_increment_fourth [IsProbabilityMeasure P]
    (hφ : IsLangevinSolution m g μ ξ φ P) (hrev : IsReversibleProcess φ P) (F : Finset Site)
    (a : Site → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫⁻ ω, ‖∑ x ∈ F, a x * (φ t ω x - φ s ω x)‖ₑ ^ 4 ∂P ≤
      ouGauss4 * (ENNReal.ofReal (2 * ((t - s) * ∑ x ∈ F, a x ^ 2))) ^ 2 := by
  obtain ⟨V, hV, hlaw⟩ := ou_noise_increment_law hφ.noise F a hs hst
  have ht0 : 0 ≤ t := hs.trans hst
  set D : Ω → ℝ := fun ω => ∫ r in s..t, ouDrift m g F a (φ r ω) with hD
  set Δ : Ω → ℝ := fun ω => ouPair F a (φ t ω) - ouPair F a (φ s ω) with hΔ
  have hfwd := ou_forward hφ F a hs hst
  have hmpair : ∀ u : ℝ, 0 ≤ u → AEMeasurable (fun ω => ouPair F a (φ u ω)) P := fun u hu => by
    have : Measurable (ouPair F a) := by unfold ouPair; fun_prop
    exact this.comp_aemeasurable (hrev.1 u hu)
  have hΔm : AEMeasurable Δ P := (hmpair t ht0).sub (hmpair s hs)
  have hNae : (fun ω => Δ ω - D ω) =ᵐ[P] fun ω => Real.sqrt 2 * ∑ x ∈ F, a x *
      (ξ (timeSiteIndicator t x) ω - ξ (timeSiteIndicator s x) ω) := hfwd.mono fun ω h => h.2
  have hNm : AEMeasurable (fun ω => Δ ω - D ω) P := hlaw.aemeasurable.congr hNae.symm
  have hN'm : AEMeasurable (fun ω => ouPair F a (φ s ω) - ouPair F a (φ t ω) - D ω) P := by
    have : (fun ω => ouPair F a (φ s ω) - ouPair F a (φ t ω) - D ω) =
        fun ω => (Δ ω - D ω) - 2 * Δ ω := by funext ω; simp only [hΔ]; ring
    rw [this]
    exact hNm.sub (hΔm.const_mul 2)
  have hlawN : P.map (fun ω => Δ ω - D ω) = gaussianReal 0 V := by
    rw [← hlaw.map_eq]; exact Measure.map_congr hNae
  have hlawN' : P.map (fun ω => ouPair F a (φ s ω) - ouPair F a (φ t ω) - D ω) = gaussianReal 0 V := by
    rw [← hlawN]; exact (ou_reversal_law hφ hrev F a hs hst).symm
  have hmom : ∀ (N : Ω → ℝ), AEMeasurable N P → P.map N = gaussianReal 0 V →
      ∫⁻ ω, ‖N ω‖ₑ ^ 4 ∂P = ouGauss4 * (ENNReal.ofReal (2 * ((t - s) * ∑ x ∈ F, a x ^ 2))) ^ 2 := by
    intro N hN hl
    have := lintegral_map' (f := fun x : ℝ => ‖x‖ₑ ^ 4) (by fun_prop) hN (μ := P)
    rw [hl, lintegral_enorm_pow_four_gaussianReal] at this
    rw [← this, ← hV, ENNReal.ofReal_coe_nnreal]
  have h1 := hmom _ hNm hlawN
  have h2 := hmom _ hN'm hlawN'
  have hpt : ∀ ω, 2 * ‖∑ x ∈ F, a x * (φ t ω x - φ s ω x)‖ₑ ^ 4 ≤
      ‖Δ ω - D ω‖ₑ ^ 4 + ‖ouPair F a (φ s ω) - ouPair F a (φ t ω) - D ω‖ₑ ^ 4 := by
    intro ω
    have e : ∑ x ∈ F, a x * (φ t ω x - φ s ω x) =
        ((Δ ω - D ω) - (ouPair F a (φ s ω) - ouPair F a (φ t ω) - D ω)) / 2 := by
      simp only [hΔ, ouPair, mul_sub, Finset.sum_sub_distrib]; ring
    rw [e]
    exact ou_enorm_pow_four_le _ _
  have hfm : AEMeasurable (fun ω => ‖∑ x ∈ F, a x * (φ t ω x - φ s ω x)‖ₑ ^ 4) P := by
    refine (hΔm.enorm.pow_const 4).congr (Eventually.of_forall fun ω => ?_)
    simp only [hΔ, ouPair, mul_sub, Finset.sum_sub_distrib]
  have : 2 * ∫⁻ ω, ‖∑ x ∈ F, a x * (φ t ω x - φ s ω x)‖ₑ ^ 4 ∂P ≤
      2 * (ouGauss4 * (ENNReal.ofReal (2 * ((t - s) * ∑ x ∈ F, a x ^ 2))) ^ 2) := by
    calc 2 * ∫⁻ ω, ‖∑ x ∈ F, a x * (φ t ω x - φ s ω x)‖ₑ ^ 4 ∂P
        = ∫⁻ ω, 2 * ‖∑ x ∈ F, a x * (φ t ω x - φ s ω x)‖ₑ ^ 4 ∂P :=
          (lintegral_const_mul'' 2 hfm).symm
      _ ≤ ∫⁻ ω, (‖Δ ω - D ω‖ₑ ^ 4 + ‖ouPair F a (φ s ω) - ouPair F a (φ t ω) - D ω‖ₑ ^ 4) ∂P :=
          lintegral_mono hpt
      _ = _ := by
          rw [lintegral_add_left' (hNm.enorm.pow_const 4), h1, h2]; ring
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 this

end Phi44.Proofs
