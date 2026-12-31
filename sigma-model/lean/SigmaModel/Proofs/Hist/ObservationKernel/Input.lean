module

public import SigmaModel.Proofs.Hist.ObservationKernel.Tools
public import SigmaModel.Statements.Compact.Tests
public import SigmaModel.Proofs.Compact.Truncation.NoiseLaw
public import SigmaModel.Proofs.Compact.Truncation.Smoothness
public import SigmaModel.Proofs.Compact.Laws.WeightSupport
public import SigmaModel.Proofs.Compact.FactorGuards.MeasurableExtension
public import SigmaModel.Proofs.Compact.Minimum.Chart

/-!
# The incoming law of an observation step (P2:L1809–1815, L1866–1878)

For `HistoryObservationKernel`: the noise normalization does not depend on the fine spins, so
the fine marginals of the joint area densities are the compact and the omitted laws.  The
incoming energy is smooth on the fine chart since the step energy is.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistoryObservationKernel

open CompactLaws FactorGuards

variable {n : ℕ} {g : Grid}

/-- The incoming energy is smooth on the fine chart: at the aligned observation the step
energy is the incoming energy plus the chord penalty (P2:L1878). -/
theorem smooth_incoming (hn : 3 ≤ n) (hfine : 3 ≤ g.fine) (φ : ℝ → ℝ) (t : Tests) (ht : t.Valid)
    (d : StepData g.X g.Y g.Y g.TestLabel n) (U : Config g.X n → ℝ)
    (hchart : d.chart = {r | r.1 ∈ chart t.τ})
    (henergy : ∀ r ∈ d.chart, d.energy r = g.Aincoming φ t U r)
    (hsm : SmoothOn d.energy d.chart)
    (hmean : ∀ q : Config g.X n, q ∈ chart t.τ → ∀ Y, 1 / 2 < ‖g.mean φ q Y‖) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension U) (ambientChart (chart t.τ)) := by
  classical
  let L : (g.X → Amb n) → (g.X ⊕ g.Y → Amb n) := fun v =>
    Sum.elim v fun Y => hat (∑ x, g.Q φ Y x • hat (v x))
  have hmean' (v : g.X → Amb n) (hv : v ∈ ambientChart (chart t.τ)) (Y : g.Y) :
      (∑ x, g.Q φ Y x • hat (v x)) ≠ 0 := by
    obtain ⟨h0, hc⟩ := hv
    have h : 1 / 2 < ‖∑ x, g.Q φ Y x • hat (v x)‖ := hmean _ hc Y
    intro hz
    rw [hz, norm_zero] at h
    norm_num at h
  have hL : ContDiffOn ℝ (↑(⊤ : ℕ∞)) L (ambientChart (chart t.τ)) := by
    refine contDiffOn_pi.mpr fun z => ?_
    cases z with
    | inl x => exact (contDiff_apply ℝ (Amb n) x).contDiffOn
    | inr Y =>
      intro v hv
      have hs : ContDiffAt ℝ (↑(⊤ : ℕ∞))
          (fun w : g.X → Amb n => ∑ x, g.Q φ Y x • hat (w x)) v := by
        refine ContDiffAt.sum fun x _ => ContDiffAt.const_smul _ ?_
        exact ContDiffAt.comp (g := hat) (f := fun w : g.X → Amb n => w x) v
          (CompactMinimumTools.hat_contDiffAt (hv.1 x)) (contDiff_apply ℝ (Amb n) x).contDiffAt
      exact ((CompactMinimumTools.hat_contDiffAt (hmean' v hv Y)).comp v hs).contDiffWithinAt
  have hne (v : g.X → Amb n) (hv : v ∈ ambientChart (chart t.τ)) : ∀ z, L v z ≠ 0 := by
    intro z
    cases z with
    | inl x => exact hv.1 x
    | inr Y =>
      intro hz
      have h := CompactMinimumTools.hat_norm (hmean' v hv Y)
      change hat (∑ x, g.Q φ Y x • hat (v x)) = 0 at hz
      rw [hz, norm_zero] at h
      exact zero_ne_one h
  have hmaps : Set.MapsTo L (ambientChart (chart t.τ))
      (ambientChart (splitState ⁻¹' d.chart)) := by
    intro v hv
    refine ⟨hne v hv, ?_⟩
    rw [Set.mem_preimage, hchart]
    exact hv.2
  have hV := ((CompactTestSmoothness.proof t ht).2 g.fine n hfine hn).1
  have hF := (hsm.comp hL hmaps).sub (hV.mono
    (show ambientChart (chart t.τ) ⊆ ambientChart (Set.univ : Set (Config g.X n)) from
      fun v hv => ⟨hv.1, trivial⟩))
  refine hF.congr fun v hv => ?_
  let q : Config g.X n := fun x => unitSpin (v x) (hv.1 x)
  let W : Config g.Y n := fun Y => unitSpin (L v (.inr Y)) (hne v hv (.inr Y))
  have hsplit : splitState (fun z => unitSpin (L v z) (hne v hv z)) = (q, W) := rfl
  have hq : q ∈ chart t.τ := hv.2
  have hchord (Y : g.Y) : g.noiseChord φ q W Y = 0 := by
    have h : (W Y : Amb n) = hat (g.mean φ q Y) :=
      show hat (hat (∑ x, g.Q φ Y x • hat (v x))) = hat (∑ x, g.Q φ Y x • hat (v x)) by
        have h1 := CompactMinimumTools.hat_norm (hmean' v hv Y)
        conv_lhs => rw [hat, h1, inv_one, one_smul]
    rw [Grid.noiseChord, h, sub_self, norm_zero]
  have hW : g.Wzero φ q W = 0 := by
    simp [Grid.Wzero, hchord]
  have hN : g.Nzero φ t q W = 0 := by
    have hh : 0 < t.h := ht.1
    have hδ : 0 < t.δ := ht.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h0 : t.B (t.h * t.δ) 0 = 0 :=
      penalty_zero t (mul_pos hh hδ) (by have := (mul_pos hh hδ).le; simpa using this)
    simp [Grid.Nzero, hchord, h0]
  simp only [Function.comp_apply]
  rw [CompactMinimumTools.normalizedExtension_apply U v hv.1,
    CompactMinimumTools.normalizedExtension_apply _ (L v) (hne v hv),
    CompactMinimumTools.normalizedExtension_apply _ v hv.1, Function.comp_apply, hsplit,
    henergy (q, W) (by rw [hchart]; exact hq), Grid.Aincoming]
  change U q = U q + t.V q + g.Wzero φ q W + g.Nzero φ t q W - t.V q
  rw [hW, hN]
  ring

/-- The fine density of the input with the cutoffs at `D` replaced by their complements. -/
@[expose] noncomputable def fineOmit (t : Tests) (b : ℝ) (U : Config g.X n → ℝ)
    (D : Finset g.X) (q : Config g.X n) : ℝ := by
  classical
  exact if q ∈ chart t.τ then
    Real.exp (-b * (U q + t.V q)) *
      ∏ x, if x ∈ D then (if t.χ q x < 1 then 1 else 0) else t.χ q x
  else 0

theorem fineOmit_nonneg (t : Tests) (b : ℝ) (U : Config g.X n → ℝ) (D : Finset g.X)
    (q : Config g.X n) : 0 ≤ fineOmit t b U D q := by
  unfold fineOmit
  split_ifs
  · refine mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun x _ => ?_)
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact (t.cut.bounds _).1
  · exact le_rfl

theorem measurable_fineOmit (t : Tests) (b : ℝ) (U : Config g.X n → ℝ)
    (hU : ContinuousOn U (chart t.τ)) (D : Finset g.X) : Measurable (fineOmit t b U D) := by
  classical
  have hc : MeasurableSet (chart t.τ : Set (Config g.X n)) := (isOpen_chart t.τ).measurableSet
  have he : ContinuousOn (fun q => Real.exp (-b * (U q + t.V q))) (chart t.τ) :=
    (continuousOn_const.mul (hU.add (continuous_V t).continuousOn)).rexp
  have hf (x : g.X) : Measurable (fun q : Config g.X n =>
      if x ∈ D then (if t.χ q x < 1 then (1 : ℝ) else 0) else t.χ q x) := by
    split_ifs
    · exact Measurable.ite (measurableSet_lt (continuous_χ t x).measurable measurable_const)
        measurable_const measurable_const
    · exact (continuous_χ t x).measurable
  have h := (measurable_indicator_of_continuousOn hc he).mul
    (Finset.measurable_prod Finset.univ fun x _ => hf x)
  convert h using 1
  funext q
  by_cases hq : q ∈ chart t.τ <;> simp [fineOmit, hq]

section Input

variable (d : StepData g.X g.Y g.Y g.TestLabel n) (φ : ℝ → ℝ) (t : Tests)
  (U : Config g.X n → ℝ)
  (hchart : d.chart = {r | r.1 ∈ chart t.τ})
  (henergy : ∀ r ∈ d.chart, d.energy r = g.Aincoming φ t U r)
  (hcutx : ∀ x, ∀ r ∈ d.chart, d.cutoff (Sum.inl x) r = t.χ r.1 x)
  (hcuty : ∀ y, ∀ r ∈ d.chart, d.cutoff (Sum.inr y) r =
    t.noiseCut.f (g.noiseChord φ r.1 r.2 y))

include hchart henergy in
/-- The energy factor splits into the fine and the noise parts. -/
private theorem exp_energy (r : State g.X g.Y n) (hr : r.1 ∈ chart t.τ) :
    Real.exp (-d.b * d.energy r) = Real.exp (-d.b * (U r.1 + t.V r.1)) *
      Real.exp (-d.b * (g.Wzero φ r.1 r.2 + g.Nzero φ t r.1 r.2)) := by
  rw [henergy r (by rw [hchart]; exact hr), Grid.Aincoming, ← Real.exp_add]
  congr 1
  ring

include hchart henergy hcutx hcuty in
theorem inWeight_eq (r : State g.X g.Y n) :
    d.inWeight r = compactWeight t d.b U r.1 * g.noiseWeight φ t d.b r.1 r.2 := by
  classical
  have hmem : r ∈ d.chart ↔ r.1 ∈ chart t.τ := by rw [hchart]; rfl
  unfold StepData.inWeight compactWeight
  by_cases hr : r.1 ∈ chart t.τ
  · rw [ite_eq_left (hmem.mpr hr), ite_eq_left hr, Fintype.prod_sum_type,
      Finset.prod_congr rfl fun x _ => hcutx x r (hmem.mpr hr),
      Finset.prod_congr rfl fun y _ => hcuty y r (hmem.mpr hr),
      exp_energy d φ t U hchart henergy r hr, Grid.noiseWeight]
    ring
  · rw [ite_eq_right (mt hmem.mp hr), ite_eq_right hr, zero_mul]

include hchart henergy hcutx hcuty in
private theorem omit_eq (D : Finset g.X) (r : State g.X g.Y n) [Decidable (r ∈ d.chart)] :
    (if r ∈ d.chart then Real.exp (-d.b * d.energy r) *
        (∏ x : g.X, if x ∈ D then (if d.cutoff (Sum.inl x) r < 1 then 1 else 0)
          else d.cutoff (Sum.inl x) r) *
        (∏ y : g.Y, d.cutoff (Sum.inr y) r) else 0) =
      fineOmit t d.b U D r.1 * g.noiseWeight φ t d.b r.1 r.2 := by
  classical
  have hmem : r ∈ d.chart ↔ r.1 ∈ chart t.τ := by rw [hchart]; rfl
  unfold fineOmit
  by_cases hr : r.1 ∈ chart t.τ
  · rw [ite_eq_left (hmem.mpr hr), ite_eq_left hr,
      Finset.prod_congr (g := fun x => if x ∈ D then (if t.χ r.1 x < 1 then (1 : ℝ) else 0)
        else t.χ r.1 x) rfl fun x _ => by rw [hcutx x r (hmem.mpr hr)],
      Finset.prod_congr rfl fun y _ => hcuty y r (hmem.mpr hr),
      exp_energy d φ t U hchart henergy r hr, Grid.noiseWeight]
    ring
  · rw [ite_eq_right (mt hmem.mp hr), ite_eq_right hr, zero_mul]

variable (c : ℝ)
  (hnoise : ∀ q ∈ chart t.τ, Integrable (g.noiseWeight φ t d.b q) (productUnif g.Y n) ∧
    ∫ V, g.noiseWeight φ t d.b q V ∂productUnif g.Y n = c)
  (hn : 0 < n)

private theorem noiseWeight_nonneg (q : Config g.X n) (V : Config g.Y n) :
    0 ≤ g.noiseWeight φ t d.b q V :=
  mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => (t.noiseCut.bounds _).1)

include hnoise hn in
/-- The fine marginal of a product with the noise weight. -/
private theorem marginal (h : Config g.X n → ℝ) (hh : Measurable h) (hh0 : ∀ q, 0 ≤ h q)
    (hsupp : ∀ q, h q ≠ 0 → q ∈ chart t.τ) :
    (d.area.withDensity fun r =>
        ENNReal.ofReal (h r.1 * g.noiseWeight φ t d.b r.1 r.2)).map Prod.fst =
      (productUnif g.X n).withDensity fun q => ENNReal.ofReal (h q * c) := by
  have := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (productUnif g.X n) := by unfold productUnif; infer_instance
  have : IsProbabilityMeasure (productUnif g.Y n) := by unfold productUnif; infer_instance
  exact map_fst_withDensity_mul hh (measurable_noiseWeight g φ t d.b) hh0
    (noiseWeight_nonneg d φ t) fun q hq => hnoise q (hsupp q hq)

variable (hmeas : Measurable (compactWeight (n := n) t d.b U))
  (hint : Integrable (compactWeight (n := n) t d.b U) (productUnif g.X n))
  (hZ : 0 < compactZ t d.b U) (hc : 0 < c)
  (hin : Integrable d.inWeight d.area)

include hchart henergy hcutx hcuty hnoise hin hn in
/-- The incoming normalizer is the compact one times the noise normalizer. -/
theorem integral_inWeight : ∫ r, d.inWeight r ∂d.area = compactZ t d.b U * c := by
  have := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (productUnif g.X n) := by unfold productUnif; infer_instance
  have : IsProbabilityMeasure (productUnif g.Y n) := by unfold productUnif; infer_instance
  rw [StepData.area, integral_prod _ (show Integrable d.inWeight
    ((productUnif g.X n).prod (productUnif g.Y n)) from hin), compactZ, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [inWeight_eq d φ t U hchart henergy hcutx hcuty]
  rw [integral_const_mul]
  by_cases hq : q ∈ chart t.τ
  · rw [(hnoise q hq).2]
  · rw [show compactWeight t d.b U q = 0 by rw [compactWeight, ite_eq_right hq], zero_mul,
      zero_mul]

include hchart henergy hcutx hcuty hnoise hin hn hmeas hint hZ hc in
/-- The input is a probability and its fine marginal is the compact law (P2:L1809). -/
theorem input_facts : IsProbabilityMeasure d.input ∧
    d.input.map Prod.fst = compactLaw t d.b U := by
  classical
  have hN := integral_inWeight d φ t U hchart henergy hcutx hcuty c hnoise hn hin
  have hNpos : 0 < ∫ r, d.inWeight r ∂d.area := by rw [hN]; exact mul_pos hZ hc
  have h0 (r : State g.X g.Y n) : 0 ≤ d.inWeight r := by
    rw [inWeight_eq d φ t U hchart henergy hcutx hcuty]
    refine mul_nonneg ?_ (noiseWeight_nonneg d φ t _ _)
    unfold compactWeight
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun x _ => (t.cut.bounds _).1)
    · exact le_rfl
  have h0' (q : Config g.X n) : 0 ≤ compactWeight t d.b U q := by
    unfold compactWeight
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun x _ => (t.cut.bounds _).1)
    · exact le_rfl
  have he : d.input = d.area.withDensity fun r => ENNReal.ofReal
      ((compactWeight t d.b U r.1 / ∫ r, d.inWeight r ∂d.area) *
        g.noiseWeight φ t d.b r.1 r.2) := by
    have hm : (d.area.withDensity fun r => ENNReal.ofReal (d.inWeight r)) Set.univ =
        ENNReal.ofReal (∫ r, d.inWeight r ∂d.area) := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hin (Filter.Eventually.of_forall h0)]
    rw [StepData.input, normalize, hm,
      ← withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hNpos).ne')]
    congr 1
    funext r
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_inv_of_pos hNpos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le),
      inWeight_eq d φ t U hchart henergy hcutx hcuty]
    congr 1
    ring
  have hmap : d.input.map Prod.fst = compactLaw t d.b U := by
    rw [he, marginal d φ t c hnoise hn
      (fun q => compactWeight t d.b U q / ∫ r, d.inWeight r ∂d.area)
      (hmeas.div_const _) (fun q => div_nonneg (h0' q) hNpos.le) (fun q hq => by
        by_contra hh
        exact hq (by rw [compactWeight, ite_eq_right hh, zero_div])), compactLaw]
    congr 1
    funext q
    rw [hN]
    congr 1
    field_simp
  refine ⟨⟨?_⟩, hmap⟩
  have h := congrArg (fun μ : Measure (Config g.X n) => μ Set.univ) hmap
  simp only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h
  rw [h, compactLaw, compactZ]
  exact (probability_withDensity_integral hint (Filter.Eventually.of_forall h0') hZ).measure_univ

include hchart henergy hcutx hcuty hnoise hin hn hZ hc in
/-- The omitted inputs on the enlarged domain are the omitted laws (P2:L1874). -/
theorem omitted_input (hU : ContinuousOn U (chart t.τ)) (D : Finset g.X) :
    d.omittedInputOn {q | Ecut t.rate q < 8 * t.T} D = omittedLaw t d.b U D := by
  classical
  have hN := integral_inWeight d φ t U hchart henergy hcutx hcuty c hnoise hn hin
  have hNpos : 0 < ∫ r, d.inWeight r ∂d.area := by rw [hN]; exact mul_pos hZ hc
  have he : d.omittedInput D = (productUnif g.X n).withDensity fun q =>
      ENNReal.ofReal (fineOmit t d.b U D q / (∫ r, d.inWeight r ∂d.area) * c) := by
    rw [← marginal d φ t c hnoise hn
      (fun q => fineOmit t d.b U D q / ∫ r, d.inWeight r ∂d.area)
      ((measurable_fineOmit t d.b U hU D).div_const _)
      (fun q => div_nonneg (fineOmit_nonneg t d.b U D q) hNpos.le) (fun q hq => by
        by_contra hh
        exact hq (by rw [fineOmit, ite_eq_right hh, zero_div]))]
    unfold StepData.omittedInput
    congr 2
    funext r
    congr 1
    have h := omit_eq d φ t U hchart henergy hcutx hcuty D r
    split_ifs at h ⊢ with hr
    all_goals rw [div_mul_eq_mul_div, ← h]
    rw [zero_div]
  have hs : MeasurableSet {q : Config g.X n | Ecut t.rate q < 8 * t.T} :=
    (isOpen_ecut_lt _ _).measurableSet
  rw [StepData.omittedInputOn, he, restrict_withDensity hs, ← withDensity_indicator hs,
    omittedLaw]
  congr 1
  funext q
  have hval : fineOmit t d.b U D q / (∫ r, d.inWeight r ∂d.area) * c =
      fineOmit t d.b U D q / compactZ t d.b U := by
    rw [hN]
    field_simp
  by_cases hq : Ecut t.rate q < 8 * t.T
  · rw [Set.indicator_of_mem (show q ∈ {q | Ecut t.rate q < 8 * t.T} from hq), hval]
    congr 2
    unfold fineOmit omittedWeight
    by_cases hqc : q ∈ chart t.τ
    · rw [ite_eq_left hqc, ite_eq_left ⟨hqc, hq⟩]
    · rw [ite_eq_right hqc, ite_eq_right (mt And.left hqc)]
  · rw [Set.indicator_of_notMem (show q ∉ {q | Ecut t.rate q < 8 * t.T} from hq),
      show omittedWeight t d.b U D q = 0 by rw [omittedWeight, ite_eq_right (mt And.right hq)],
      zero_div, ENNReal.ofReal_zero]

end Input

end SigmaModel.HistoryObservationKernel
