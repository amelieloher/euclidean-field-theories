module

public import SigmaModel.Statements.Compact.Laws
public import SigmaModel.Proofs.Compact.Truncation.CutoffSupport
public import SigmaModel.Proofs.Compact.Laws.WeightSupport
public import SigmaModel.Proofs.Compact.Laws.Density
public import SigmaModel.Proofs.Reflection.Neighbour.Local

/-! # CompactLawGuards (P2:L926–931, L1874)
The support has a closed margin inside the chart. Positivity follows from
the weight at a constant configuration. Omitted laws use the original partition integral. -/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.CompactLaws
open scoped ENNReal

namespace SigmaModel

private theorem compact_nonneg {R n : ℕ} [NeZero R] (d : Tests) (b : ℝ)
    (U : Config (Site R R) n → ℝ) (q : Config (Site R R) n) :
    0 ≤ compactWeight d b U q := by
  unfold compactWeight
  split_ifs
  · exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun x _ => (d.cut.bounds _).1)
  · rfl

private theorem compact_nonzero {R n : ℕ} [NeZero R] {d : Tests} {b : ℝ}
    {U : Config (Site R R) n → ℝ} (hn : 3 ≤ n) (hR : 3 ≤ R) (hd : d.Valid)
    {q : Config (Site R R) n}
    (htr : ∀ x, 0 ≤ weightedEnergy d.rate q x - d.Ezero q x ∧
      weightedEnergy d.rate q x - d.Ezero q x < d.T / 100)
    (hq : compactWeight d b U q ≠ 0) : q ∈ chart d.τ ∧ Ecut d.rate q < 3 * d.T := by
  unfold compactWeight at hq
  split_ifs at hq with hc
  · refine ⟨hc, (CompactCutoffSupport.proof d hd n R hn hR q htr).1 ?_⟩
    exact fun hz => hq (by rw [hz, mul_zero])
  · exact (hq rfl).elim

private theorem omitted_nonneg_le {R n : ℕ} [NeZero R] (d : Tests) (b : ℝ)
    (U : Config (Site R R) n → ℝ) (D : Finset (Site R R)) (q : Config (Site R R) n) :
    0 ≤ omittedWeight d b U D q ∧
      omittedWeight d b U D q ≤ Real.exp (-b * (U q + d.V q)) := by
  classical
  unfold omittedWeight
  split_ifs with h
  · refine ⟨mul_nonneg (Real.exp_pos _).le ?_, ?_⟩
    · exact Finset.prod_nonneg fun x _ => by
        split_ifs
        · norm_num
        · norm_num
        · exact (d.cut.bounds _).1
    · apply mul_le_of_le_one_right (Real.exp_pos _).le
      apply Finset.prod_le_one₀
      · intro x _
        split_ifs
        · norm_num
        · norm_num
        · exact (d.cut.bounds _).1
      · intro x _
        split_ifs
        · norm_num
        · norm_num
        · exact (d.cut.bounds _).2
  · exact ⟨le_rfl, (Real.exp_pos _).le⟩

private theorem measurable_omitted {R n : ℕ} [NeZero R] (d : Tests) (b : ℝ)
    (U : Config (Site R R) n → ℝ) (hU : ContinuousOn U (chart d.τ))
    (D : Finset (Site R R)) : Measurable (omittedWeight d b U D) := by
  classical
  let S : Set (Config (Site R R) n) := chart d.τ ∩ {q | Ecut d.rate q < 8 * d.T}
  have hS : MeasurableSet S :=
    (isOpen_chart d.τ).measurableSet.inter (isOpen_ecut_lt _ _).measurableSet
  have he : ContinuousOn (fun q => Real.exp (-b * (U q + d.V q))) S :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul ((hU.mono Set.inter_subset_left).add
        (continuous_V d).continuousOn))
  have hm : Measurable (fun q => if q ∈ S then Real.exp (-b * (U q + d.V q)) else 0) :=
    he.measurable_piecewise continuousOn_const hS
  have hf (x : Site R R) :
      Measurable (fun q : Config (Site R R) n =>
        if x ∈ D then (if d.χ q x < 1 then (1 : ℝ) else 0) else d.χ q x) := by
    split_ifs with hx
    · exact Measurable.ite (measurableSet_lt (continuous_χ d x).measurable measurable_const)
        measurable_const measurable_const
    · exact (continuous_χ d x).measurable
  have hprod := hm.mul (Finset.measurable_prod Finset.univ fun x _ => hf x)
  convert hprod using 1
  funext q
  unfold omittedWeight
  change (if q ∈ S then _ else _) = _
  by_cases hq : q ∈ S <;> simp [Pi.mul_apply, hq]

theorem CompactLawGuards.proof : CompactLawGuards.Stmt := by
  classical
  intro n R hn hR _ d hd hsmall htr b U _ hU
  have hτ : 0 < d.τ := hd.2.2.2.2.1
  have hT : 0 < d.T := hd.2.2.2.2.2.2.2.1
  let := isProbabilityMeasure_sphUnif (n := n) (by omega)
  let := ReflectionNeighbour.sphUnif_openPos (n := n) (by omega)
  let μ := productUnif (Site R R) n
  have : IsProbabilityMeasure μ := by unfold μ productUnif; infer_instance
  have : μ.IsOpenPosMeasure := Measure.pi.isOpenPosMeasure _
  let K : Set (Config (Site R R) n) := {q | ∀ x, weightedEnergy d.rate q x ≤ 8 * d.T}
  have hK : IsClosed K := by
    rw [show K = ⋂ x : Site R R, {q | weightedEnergy d.rate q x ≤ 8 * d.T} by
      ext q; simp [K]]
    exact isClosed_iInter fun x => isClosed_le (continuous_weightedEnergy d.rate x)
      continuous_const
  have hsub : K ⊆ chart d.τ := by
    intro q hq e
    have : Nonempty (Site R R) := ⟨0⟩
    have hc : Ecut d.rate q ≤ 8 * d.T := ciSup_le hq
    by_contra! he
    have hpow := Real.rpow_le_rpow hτ.le he (by norm_num [p] : 0 ≤ p)
    linarith [chord_rpow_le_ecut d.rate q e]
  have hKmem (q : Config (Site R R) n) (hq : Ecut d.rate q < 8 * d.T) : q ∈ K :=
    fun x => ((ecut_lt_iff d.rate _ q).mp hq x).le
  have hsupport (q : Config (Site R R) n) (hq : compactWeight d b U q ≠ 0) :
      q ∈ chart d.τ ∧ Ecut d.rate q < 3 * d.T :=
    compact_nonzero hn hR hd (htr q) hq
  have hb : ContinuousOn (fun q => Real.exp (-b * (U q + d.V q))) (chart d.τ) :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (hU.add (continuous_V d).continuousOn))
  have hcw : ContinuousOn (compactWeight d b U) (chart d.τ) := by
    apply (hb.mul (continuous_finsetProd Finset.univ
      fun x _ => continuous_χ d x).continuousOn).congr
    intro q hq
    simp only [compactWeight, ite_eq_left hq, Pi.mul_apply]
  have hcont : Continuous (compactWeight d b U) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    by_cases hq : q ∈ K
    · exact hcw.continuousAt ((isOpen_chart d.τ).mem_nhds (hsub hq))
    · apply continuousAt_const (y := (0 : ℝ)) |>.congr_of_eventuallyEq
      filter_upwards [hK.isOpen_compl.mem_nhds hq] with v hv
      by_contra hne
      exact hv (hKmem v (lt_trans (hsupport v hne).2 (by linarith)))
  have hi : Integrable (compactWeight d b U) μ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZ : 0 < compactZ d b U := by
    obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphUnif n)
    let q : Config (Site R R) n := fun _ => s
    have hc : q ∈ chart d.τ := fun e => by simpa [chord, q] using hτ
    have hχ (x : Site R R) : d.χ q x = 1 := by
      have hz : d.Ezero q x = 0 := by
        unfold Tests.Ezero
        apply Finset.sum_eq_zero
        intro e _
        split_ifs <;> simp [chord, q, Real.zero_rpow (by norm_num [p] : p ≠ 0)]
      rw [Tests.χ, hz, zero_div, d.cut.one 0 (by norm_num)]
    have hq : compactWeight d b U q ≠ 0 := by
      simp only [compactWeight, ite_eq_left hc, hχ, Finset.prod_const_one, mul_one]
      exact (Real.exp_pos _).ne'
    exact integral_pos_of_integrable_nonneg_nonzero hcont hi (compact_nonneg d b U) hq
  refine ⟨hcont.measurable, hi, hZ, probability_withDensity_integral hi
    (Filter.Eventually.of_forall (compact_nonneg d b U)) hZ, ?_, ?_, ?_⟩
  · unfold compactLaw
    rw [ae_withDensity_iff ((hcont.measurable.div_const _).ennreal_ofReal)]
    exact Filter.Eventually.of_forall fun q hq => hsupport q (by
      intro hz
      exact hq (by rw [hz, zero_div, ENNReal.ofReal_zero]))
  · have he : omittedWeight d b U ∅ = compactWeight d b U := by
      funext q
      by_cases hc : q ∈ chart d.τ
      · by_cases he : Ecut d.rate q < 8 * d.T
        · simp [omittedWeight, compactWeight, hc, he]
        · have hz : compactWeight d b U q = 0 := by
            by_contra hh
            exact he ((hsupport q hh).2.trans (by linarith))
          simp [omittedWeight, hc, he, hz]
      · simp [omittedWeight, compactWeight, hc]
    simp [omittedLaw, compactLaw, he]
  · intro D
    have hm := measurable_omitted d b U hU D
    have henv := (hb.mono hsub).integrableOn_compact (μ := μ) hK.isCompact
    have henv' := henv.integrable_indicator hK.measurableSet
    have hio : Integrable (omittedWeight d b U D) μ := by
      apply henv'.mono' hm.aestronglyMeasurable
      filter_upwards [] with q
      rw [Real.norm_eq_abs, abs_of_nonneg (omitted_nonneg_le d b U D q).1]
      by_cases hq : q ∈ K
      · rw [Set.indicator_of_mem hq]
        exact (omitted_nonneg_le d b U D q).2
      · rw [Set.indicator_of_notMem hq]
        unfold omittedWeight
        split_ifs with h
        · exact (hq (hKmem q h.2)).elim
        · rfl
    exact ⟨hm, hio, finite_withDensity_of_integrable (hio.div_const _)
      (Filter.Eventually.of_forall fun q =>
        div_nonneg (omitted_nonneg_le d b U D q).1 hZ.le)⟩

end SigmaModel
