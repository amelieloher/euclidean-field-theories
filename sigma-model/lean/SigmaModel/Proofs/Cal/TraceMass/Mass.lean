module

public import SigmaModel.Proofs.Hist.PrefixEndpoints.Transfer
public import SigmaModel.Proofs.Hist.PrefixPaths.PathArea

/-!
# `CalTraceMass`: the mass of the supported data of one request, P2:L4626–4631

The composition of the t selected moves lowers the energy by `c₀ t`, so the input density is at
most `exp (-b c₀ t)` times the omitted density at the image. The inverse Jacobians cost `C ^ t`.
The exponent is `t`, not `t - 1` as in `HistoryPrefixEndpoints`, since only the image of the
whole composition is used.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.HistoryPrefixEndpoints
open scoped ENNReal

namespace SigmaModel.CalTraceMass

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {t : ℕ} {C c₀ cPath : ℝ} {P : ℕ}

omit [DecidableEq Y] in
/-- The input density is paid for by the omitted density at the end of the selected word. -/
private theorem density_le (hr : RuleProperties d C P c₀ cPath) (q : Request (J := J) t)
    {p : State X Y n × Marks d q} (hp : p ∈ good d q) :
    d.inWeight p.1 / (∫ r, d.inWeight r ∂d.area) ≤
      Real.exp (-(d.b * c₀ * t)) *
        omittedDensity d (omissions d q t p) (state q t p) := by
  classical
  have hZ := hr.normalizer.2
  have hc : p.1 ∈ d.chart := by
    have h := hp.1
    unfold StepData.inWeight at h
    split_ifs at h with hc
    · exact hc
    · exact absurd h (lt_irrefl _)
  have hck : state q t p ∈ d.chart :=
    hr.domains.2.2.2.2.1 (state_running hr q hp t le_rfl)
  obtain ⟨hE, hN⟩ := state_descent hr q hp t le_rfl
  have hb : 0 ≤ d.b := zero_le_one.trans hr.positive.2.1
  have hexp : Real.exp (-d.b * d.energy p.1) ≤
      Real.exp (-(d.b * c₀ * t)) * Real.exp (-d.b * d.energy (state q t p)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h2 := mul_le_mul_of_nonneg_left (show d.energy (state q t p) +
      (t : ℝ) * c₀ ≤ d.energy p.1 by linarith) hb
    nlinarith
  have h01 : ∀ z r, 0 ≤ d.cutoff z r ∧ d.cutoff z r ≤ 1 := fun z r => (hr.cutoff z).2.2 r
  have hfine : ∏ x : X, d.cutoff (Sum.inl x) p.1 ≤
      ∏ x : X, if x ∈ omissions d q t p then
        (if d.cutoff (Sum.inl x) (state q t p) < 1 then (1 : ℝ) else 0)
        else d.cutoff (Sum.inl x) (state q t p) := by
    refine Finset.prod_le_prod₀ (fun x _ => (h01 _ _).1) fun x _ => ?_
    split_ifs with hD h1
    · exact (h01 _ _).2
    · unfold omissions at hD
      exact absurd (Finset.mem_filter.mp hD).2 h1
    · by_cases hx : x ∈ affected d q
      · have : ¬ d.cutoff (Sum.inl x) (state q t p) < 1 := by
          intro h
          apply hD
          unfold omissions
          exact Finset.mem_filter.mpr ⟨hx, h⟩
        exact (h01 _ _).2.trans (not_lt.mp this)
      · rw [state_cutoff hr q p t hx]
  have hnoise : ∏ y : Y, d.cutoff (Sum.inr y) p.1 ≤
      ∏ y : Y, d.cutoff (Sum.inr y) (state q t p) :=
    Finset.prod_le_prod₀ (fun y _ => (h01 _ _).1) fun y _ => hN y
  have hw : d.inWeight p.1 = Real.exp (-d.b * d.energy p.1) *
      (∏ x : X, d.cutoff (Sum.inl x) p.1) * ∏ y : Y, d.cutoff (Sum.inr y) p.1 := by
    unfold StepData.inWeight
    rw [ite_eq_left hc, Fintype.prod_sum_type, mul_assoc]
  unfold omittedDensity
  rw [ite_eq_left hck, hw, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hZ.le
  simp only [← mul_assoc]
  have hf0 : 0 ≤ ∏ x : X, d.cutoff (Sum.inl x) p.1 :=
    Finset.prod_nonneg fun x _ => (h01 _ _).1
  refine mul_le_mul (mul_le_mul hexp hfine hf0 (by positivity)) hnoise
    (Finset.prod_nonneg fun y _ => (h01 _ _).1) (mul_nonneg (by positivity) ?_)
  exact hf0.trans hfine

omit [DecidableEq X] [DecidableEq Y] in
/-- The input measure has the normalized input weight as its density. -/
private theorem input_apply (hr : RuleProperties d C P c₀ cPath)
    {S : Set (State X Y n)} (hS : MeasurableSet S) :
    d.input S = ∫⁻ r in S, ENNReal.ofReal
      (d.inWeight r / (∫ r, d.inWeight r ∂d.area)) ∂d.area := by
  have hZ := hr.normalizer.2
  have h0 : ∀ r, 0 ≤ d.inWeight r := by
    intro r
    unfold StepData.inWeight
    split_ifs
    · exact mul_nonneg (Real.exp_nonneg _)
        (Finset.prod_nonneg fun z _ => ((hr.cutoff z).2.2 r).1)
    · exact le_rfl
  have htot : (d.area.withDensity fun r => ENNReal.ofReal (d.inWeight r)) Set.univ =
      ENNReal.ofReal (∫ r, d.inWeight r ∂d.area) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hr.normalizer.1 (Filter.Eventually.of_forall h0)]
  have hm : Measurable fun r => ENNReal.ofReal (d.inWeight r) :=
    ENNReal.measurable_ofReal.comp (measurable_inWeight hr)
  unfold StepData.input SigmaModel.normalize
  rw [Measure.smul_apply, smul_eq_mul, htot, withDensity_apply _ hS,
    ← lintegral_const_mul _ hm]
  refine lintegral_congr fun r => ?_
  rw [ENNReal.ofReal_div_of_pos hZ, div_eq_mul_inv, mul_comm]

omit [DecidableEq Y] in
/-- The supported data of a request whose omitted cutoffs at the end are `D`. -/
theorem data_le [NeZero n] (hr : RuleProperties d C P c₀ cPath) (q : Request (J := J) t)
    (U : Set (Config X n)) (hU : MeasurableSet U) (hrun : Prod.fst '' d.running ⊆ U)
    (D : Finset X) (W : Set (State X Y n × Marks d q)) (hW : MeasurableSet W)
    (hWg : ∀ p ∈ W, p ∈ good d q ∧ omissions d q t p = D) :
    (d.input.prod (markLaw d q)) W ≤
      ENNReal.ofReal (Real.exp (-(d.b * c₀ * t)) * C ^ t) *
        d.omittedInputOn U D Set.univ := by
  classical
  have := isProbability_markLaw hr q
  rw [Measure.prod_apply_symm hW]
  let dens : State X Y n → ℝ≥0∞ := fun r => ENNReal.ofReal (omittedDensity d D r)
  have hdens : Measurable dens := by
    refine ENNReal.measurable_ofReal.comp ?_
    unfold omittedDensity
    refine Measurable.ite hr.domains.1.measurableSet ?_ measurable_const
    refine (((Real.measurable_exp.comp (hr.energy.1.const_mul _)).mul
      (Finset.measurable_prod _ fun x _ => ?_)).mul
      (Finset.measurable_prod _ fun y _ => (hr.cutoff _).1)).div_const _
    by_cases hx : x ∈ D
    · simp only [ite_eq_left hx]
      exact Measurable.ite (measurableSet_lt (hr.cutoff _).1 measurable_const)
        measurable_const measurable_const
    · simp only [ite_eq_right hx]
      exact (hr.cutoff _).1
  let B : Set (State X Y n) := Prod.fst ⁻¹' U
  have hB : MeasurableSet B := measurable_fst hU
  have hout : d.omittedInputOn U D Set.univ = ∫⁻ r in B, dens r ∂d.area := by
    unfold StepData.omittedInputOn
    rw [Measure.restrict_apply_univ, omittedInput_eq,
      Measure.map_apply measurable_fst hU, withDensity_apply _ hB]
  let e := Real.exp (-(d.b * c₀ * t))
  have hfix : ∀ μ : Marks d q, d.input ((fun r => (r, μ)) ⁻¹' W) ≤
      ENNReal.ofReal (e * C ^ t) * d.omittedInputOn U D Set.univ := by
    intro μ
    set S := (fun r : State X Y n => (r, μ)) ⁻¹' W with hSdef
    have hSm : MeasurableSet S := measurable_prodMk_right hW
    let l := (word q μ).take t
    have hl : l.length = t := by
      simp only [l, word, List.length_take, List.length_ofFn, min_self]
    have hTm := HistoryPrefixPaths.runState_measurable hr l
    have hT := HistoryPrefixPaths.map_runState_le hr l
    have hF : Measurable (B.indicator dens) := hdens.indicator hB
    rw [input_apply hr hSm, hout]
    have h1 : ∫⁻ r in S, ENNReal.ofReal
          (d.inWeight r / (∫ r, d.inWeight r ∂d.area)) ∂d.area ≤
        ∫⁻ r, ENNReal.ofReal e * B.indicator dens (runState r l) ∂d.area := by
      rw [← lintegral_indicator hSm]
      refine lintegral_mono fun r => ?_
      by_cases hr' : r ∈ S
      · rw [Set.indicator_of_mem hr']
        obtain ⟨hg, ho⟩ := hWg _ (show (r, μ) ∈ W from hr')
        have hrB : runState r l ∈ B := hrun ⟨_, state_running hr q hg t le_rfl, rfl⟩
        rw [Set.indicator_of_mem hrB, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := density_le hr q hg
        rwa [ho] at this
      · rw [Set.indicator_of_notMem hr']
        exact zero_le
    refine h1.trans ?_
    have hFT : Measurable fun r => B.indicator dens (runState r l) := hF.comp hTm
    rw [lintegral_const_mul (ENNReal.ofReal e) hFT,
      ← lintegral_map hF hTm, ENNReal.ofReal_mul (Real.exp_nonneg _), mul_assoc]
    refine mul_le_mul_right ?_ _
    refine (lintegral_mono' hT le_rfl).trans_eq ?_
    rw [lintegral_smul_measure, hl, lintegral_indicator hB, smul_eq_mul]
  refine (lintegral_mono hfix).trans_eq ?_
  rw [lintegral_const, measure_univ (μ := markLaw d q), mul_one]

end SigmaModel.CalTraceMass
