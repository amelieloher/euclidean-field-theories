module

public import KPZ.Proofs.Sec09a.ForecastTwo.Exterior
import KPZ.Proofs.Sec09a.ForecastTwo.Bounds
import KPZ.Proofs.Sec09a.ForecastTwo.Regions
import KPZ.Proofs.Sec09a.Box.Slabs
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Sec09a.SampledInterval.Height
import KPZ.Proofs.Common.GaussianKernels

/-!
# The two attachments in the forecast predictor

The exterior choice is made before either attachment is revealed. The
cost of the two attachment free values is controlled by the forecast mesh,
and Chebyshev gives the failures in Step 2 of the proof of Lemma 9.11.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

/-- A free height at a countably selected endpoint pair has a measurable
version in any σ-field containing the selection and the active slab. -/
public theorem forecastTwo_selected_free_version {Ω J : Type} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) {η : Mollifier} {d v a b : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hab : a + 2 ≤ b) {m : MeasurableSpace Ω}
    (hm : noiseSigma ξ (timeSlab (a + 1) (b - 1)) ≤ m)
    {j : Ω → J} (hj : Measurable[m] j) (x y : J → Plane) :
    ∃ Z : Ω → ℝ, Measurable[m] Z ∧
      (fun ω => freeHeight η d v ξ a b (x (j ω)) (y (j ω)) ω) =ᵐ[P] Z := by
  let : MeasurableSpace Ω := mΩ
  choose f hf he using fun l => Box.exists_version (η := η) (d := d) (v := v)
    hd hv hξ hab (x l) (y l)
  let F (p : J × Ω) := f p.1 p.2 + Real.log (heatKernel (b - a) (y p.1 - x p.1))
  have hF : Measurable[(inferInstance : MeasurableSpace J).prod m] F := by
    let : MeasurableSpace Ω := m
    apply measurable_from_prod_countable_right
    intro l
    change Measurable (fun ω => f l ω + Real.log (heatKernel (b - a) (y l - x l)))
    exact ((hf l).mono hm le_rfl).add_const _
  refine ⟨fun ω => F (j ω, ω), hF.comp (hj.prodMk (show Measurable[m, m] (id : Ω → Ω) from @measurable_id Ω m)), ?_⟩
  filter_upwards [ae_all_iff.mpr he] with ω hw
  change _ + _ = f (j ω) ω + _
  exact congrArg (fun z : ℝ => z + Real.log (heatKernel (b - a) (y (j ω) - x (j ω)))) (hw (j ω))

private theorem free_cost {s r h D : ℝ} (hs : 0 < s) (hslog : Real.log (2 * Real.pi * s) ≤ h)
    (hsq : r ^ 2 ≤ s * h) {z : Plane} (hz : ‖z‖ ≤ D * r) :
    -(1 + D ^ 2) * h ≤ Real.log (heatKernel s z) := by
  have H := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [mul_pow] at H
  have H' : ‖z‖ ^ 2 ≤ D ^ 2 * (s * h) :=
    H.trans (mul_le_mul_of_nonneg_left hsq (sq_nonneg _))
  have hcost : ‖z‖ ^ 2 / (2 * s) ≤ D ^ 2 * h := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * s)).2
    have hh : 0 ≤ s * h := (sq_nonneg r).trans hsq
    nlinarith only [H', mul_nonneg (sq_nonneg D) hh]
  rw [KPZ.log_heatKernel hs]
  linarith only [hslog, hcost]

/-- At the two chosen attachments the free heights both exceed their
lower predictor thresholds, outside a set of probability at most `2/u²`. -/
public theorem forecastTwo_attach_prediction
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {η : Mollifier} {d v k s r h D u : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hs : 2 ≤ s) (hr : 0 ≤ r) (hD : 1 ≤ D) (hh : 0 < h) (hu : 0 < u)
    (hsize : hatGrowthSize η d v P ξ s ≤ h)
    (hlog : Real.log (2 * Real.pi * s) ≤ h) (hmesh : r ^ 2 ≤ s * h)
    {j : Ω → (Fin 2 → ℤ) × ℕ} (hj : Measurable[forecastTwo_exteriorSigma ξ k (k + 3 * s)] j)
    (c : (Fin 2 → ℤ) → Plane) (pts : (Fin 2 → ℤ) × ℕ → Plane × Plane)
    (hpts : ∀ l, (pts l).1 ∈ closedSquare (c l.1) r ∧ (pts l).2 ∈ Metric.closedBall (c l.1) (D * r)) :
    let A (ω : Ω) := freeHeight η d v ξ k (k + s) (pts (j ω)).1 (c (j ω).1) ω
    let B (ω : Ω) := freeHeight η d v ξ (k + 2 * s) (k + 3 * s) (c (j ω).1) (pts (j ω)).2 ω
    let low := velocity η d v P ξ * s - (2 + u + D ^ 2) * h
    P.real {ω | A ω < low ∨ B ω < low} ≤ 2 / u ^ 2 := by
  intro A B low
  let H := forecastTwo_exteriorSigma ξ k (k + 3 * s)
  let : MeasurableSpace Ω := mΩ
  have hH : H ≤ mΩ :=
    Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise
  have hbox (a b : ℝ) (ha : k ≤ a) (hb : b ≤ k + 3 * s) (hab : a + 2 ≤ b) (hlen : b - a = s)
      (x y : (Fin 2 → ℤ) × ℕ → Plane) :
      P {ω | twoEndedHeight η d v ξ a b (x (j ω)) (y (j ω)) ω <
        velocity η d v P ξ * s - (1 + u) * h} ≤ ENNReal.ofReal (1 / u ^ 2) := by
    have hdis : (Ioo k (k + 3 * s) ×ˢ (univ : Set Plane))ᶜ ∩
        timeSlab (a + 1) (b - 1) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro p ⟨hp, hp'⟩
      exact hp ⟨⟨by linarith [hp'.1.1], by linarith [hp'.1.2]⟩, mem_univ _⟩
    have hind : @Indep Ω H (noiseSigma ξ (timeSlab (a + 1) (b - 1))) mΩ P :=
      forecastTwo_indep_regions hξ.toIsWhiteNoise (by rw [hdis]; exact measure_empty)
    have H' := forecastTwo_attachment_tail hξ (η := η) hd hv hab hh
      (hlen.symm ▸ hsize) hu hH hind hj x y
    rwa [hlen] at H'
  have ha := hbox k (k + s) le_rfl (by linarith) (by linarith)
    (by ring) (fun l => (pts l).1) (fun l => c l.1)
  have hb := hbox (k + 2 * s) (k + 3 * s) (by linarith) le_rfl (by linarith)
    (by ring) (fun l => c l.1) (fun l => (pts l).2)
  have ha' : P {ω | A ω < low} ≤ ENNReal.ofReal (1 / u ^ 2) := by
    refine (measure_mono ?_).trans ha
    intro ω hw
    have hdist := forecastTwo_dist_le_side hr (hpts (j ω)).1
    rw [dist_eq_norm, ← norm_sub_rev] at hdist
    have hc := free_cost (show 0 < s by linarith) hlog hmesh
      (hdist.trans (le_mul_of_one_le_left hr hD))
    have hlen : k + s - k = s := by ring
    change freeHeight η d v ξ k (k + s) (pts (j ω)).1 (c (j ω).1) ω < low at hw
    rw [freeHeight, hlen] at hw
    change _ < _
    dsimp only [low] at hw
    linarith only [hw, hc]
  have hb' : P {ω | B ω < low} ≤ ENNReal.ofReal (1 / u ^ 2) := by
    refine (measure_mono ?_).trans hb
    intro ω hw
    have hdist := Metric.mem_closedBall.mp (hpts (j ω)).2
    rw [dist_eq_norm] at hdist
    have hc := free_cost (show 0 < s by linarith) hlog hmesh hdist
    have hlen : k + 3 * s - (k + 2 * s) = s := by ring
    change freeHeight η d v ξ (k + 2 * s) (k + 3 * s) (c (j ω).1) (pts (j ω)).2 ω < low at hw
    rw [freeHeight, hlen] at hw
    change _ < _
    dsimp only [low] at hw
    linarith only [hw, hc]
  have H' := (measure_union_le (μ := P) {ω | A ω < low} {ω | B ω < low}).trans (add_le_add ha' hb')
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at H'
  have H'' := ENNReal.toReal_mono ENNReal.ofReal_ne_top H'
  rw [ENNReal.toReal_ofReal (by positivity)] at H''
  exact H''.trans_eq (by ring)

end KPZ
