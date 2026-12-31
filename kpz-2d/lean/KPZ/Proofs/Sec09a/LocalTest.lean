module

public import KPZ.Statements.Sec09a.Signal
public import KPZ.Statements.Sec08.Association
public import KPZ.Statements.Sec08.Removal
public import KPZ.Statements.Sec08.Moments
import KPZ.Proofs.Sec09a.LocalTest.LogList
import KPZ.Proofs.Sec09a.LocalTest.LogRatio
import KPZ.Proofs.Sec09a.LocalTest.LogCorrection
import KPZ.Proofs.Sec09a.LocalTest.ListMoments
import KPZ.Proofs.Sec09a.LocalTest.RandomList
import KPZ.Proofs.Sec09a.LocalTest.TestFamily
import KPZ.Proofs.Sec09a.LocalTest.CovarianceStability
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Mass

/-!
# Lemma 9.10, a local test

The middle-half removal,
matching covariance, local variance estimate and logarithmic covariance transfer
are combined with the event comparison and the optimization over the correction
parameter.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

open LocalTest

private theorem active_measurable_bounded {I : Set ℝ} (hI : IsActiveSet I) :
    MeasurableSet I ∧ Bornology.IsBounded I := by
  obtain ⟨J, hJ, rfl⟩ := hI
  exact ⟨MeasurableSet.sUnion J.finite_toSet.countable (fun K hK => (hJ K hK).1.measurableSet),
    (Bornology.isBounded_sUnion J.finite_toSet).2 (fun K hK => (hJ K hK).2)⟩

private theorem window_period {Cw d v : ℝ} {l : ℝ≥0∞}
    (hw : TwoSidedWindow Cw d v) (hl : 8 ≤ l) : ENNReal.ofReal d ≤ l := calc
  _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hw.d_le_one
  _ ≤ l := by simpa only [ENNReal.ofReal_one] using (le_trans (by norm_num : (1 : ℝ≥0∞) ≤ 8) hl)

private theorem local_matchEvent_eq {Ω : Type} (K : Ω → Finset TestIndex) (t : ℝ) :
    matchEvent K t =
      {p : Ω × Path | ∃ i ∈ K p.1,
        ‖(4 : ℝ)⁻¹ • ((3 : ℝ) • p.2 (t + 1 / 4) + p.2 (t + 3 / 4)) - latticePoint i.1‖ ≤ 1 ∧
        ‖(2 : ℝ) • (p.2 (t + 3 / 4) - p.2 (t + 1 / 4)) - latticePoint i.2‖ ≤ 1} := by
  ext p
  simp only [matchEvent, matchingEnds, matchEnds, cutEnds, mem_ofPred_eq, mem_iUnion, exists_prop]

/-- Lemma 9.10. The test family is fixed before the product and the random list. -/
public theorem localTest_of (h1 : Association.partCond.Stmt) (h2 : Removal.partRatio.Stmt)
    (h3 : Removal.partEvents.Stmt) (h4 : Moments.partSemigroup.Stmt) : LocalTest.Stmt := by
  intro η Cw hCw
  obtain ⟨κ₀, hκ₀, _, hmatch⟩ := matching_clipped_covariance h4 η Cw hCw
  obtain ⟨R, hR, hremove⟩ := removalData h2 η Cw hCw
  obtain ⟨E, hE, hcompare⟩ := match_probability_comparison h3 η Cw hCw
  let B := 2 * κ₀⁻¹ ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨V, hV, htests⟩ := exists_testFamily B hB
  let C := max B V
  let a := κ₀ / 2
  let c := (a / E) ^ 2 / (4 * (B * R))
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨C, c, hB.trans_le (le_max_left _ _), hc, ?_⟩
  intro l hl Ω mΩ P _ ξ hξ d v hw t
  have hdl := window_period hw hl
  have hl₀ := (ENNReal.ofReal_pos.2 hw.d_pos).trans_le hdl
  obtain ⟨f, hf, hfB, hfe, hvar⟩ := htests hξ η hw.d_pos hw.d_le_one hw.v_pos.le hdl t
  refine ⟨f, hf, fun i ω => ⟨(hfB i ω).1, (hfB i ω).2.trans (le_max_left _ _)⟩, ?_⟩
  intro I s b ν hν hI hsb hact hends hind hMass hlogM
  let _ : IsMarkovKernel ν := hν
  let N := noiseSigma ξ (timeSlab (t + 1 / 4) (t + 3 / 4))
  let : MeasurableSpace Ω := mΩ
  let H := endpointSigma ν ⊔ noiseSigma ξ (timeSlab (t + 1 / 4) (t + 3 / 4))ᶜ
  let : MeasurableSpace Ω := mΩ
  have hN : N ≤ mΩ := Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise
  have hH : H ≤ mΩ := sup_le ν.measurable.comap_le (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise)
  let H₀ : {m : MeasurableSpace Ω // m ≤ mΩ} := ⟨H, hH⟩
  obtain ⟨hIm, hIb⟩ := active_measurable_bounded hI
  have hst : s ≤ t := (hends (left_mem_Icc.2 (by linarith))).1
  have htb : t + 1 ≤ b := (hends (right_mem_Icc.2 (by linarith))).2
  have hJ : Icc (t + 1 / 4) (t + 3 / 4) ⊆ I := (Icc_subset_Icc (by linarith) (by linarith)).trans hact
  obtain ⟨hInd, hRet, ⟨M₀, hM₀, hM₀eq⟩, hMoment⟩ :=
    hremove l hl Ω P ξ hξ d v hw t I s b ν hν hI hsb hends hind hMass
  let J := I \ Icc (t + 1 / 4) (t + 3 / 4)
  let M := mass η d v ξ I s b ν
  let M' := mass η d v ξ J s b ν
  let Z (ω : Ω) := M ω / M' ω
  have hM : ∀ᵐ ω ∂P, M ω ≠ 0 ∧ M ω ≠ ⊤ := hMass.mono fun _ h => ⟨h.1.ne', h.2.ne⟩
  have hZpos := ratio_pos_finite hM hRet
  have hmassM : Measurable M := by
    change Measurable (mass η d v ξ I s b ν)
    rw [mass_eq_pathMass]
    exact Foundations.Measurability.measurable_pathMass η hw.d_pos hw.v_pos.le hl₀
      hξ.measurable_uncurry hIm s b ν measurable_one
  have hmassN : AEMeasurable M' P := (hM₀.mono hH le_rfl).aemeasurable.congr hM₀eq.symm
  have hZm : AEMeasurable Z P := hmassM.aemeasurable.div hmassN
  obtain ⟨hZ₂, hZbound⟩ := ratio_second_moment hZm hR.le hMoment
  have hlogZ := logRatio_memLp hZm hZpos (hMoment.trans_lt ENNReal.ofReal_lt_top)
  have hlogN := retainedLog_memLp hM hRet hlogM hlogZ
  obtain ⟨κ, hκ, hκmix, L, hL, hLlaw, hLκ⟩ := retained_pair_kernel hξ η hw.d_pos hw.v_pos.le
    hdl hIm t (by linarith) (by linarith) hJ ν hRet
  let _ : IsMarkovKernel κ := hκ
  let _ : IsMarkovKernel L := hL
  have hκZ : Z =ᵐ[P] bridgeShare (ξ := ξ) η d v t κ := hκmix
  have hfMono (i : TestIndex) := clippedTest_condMono (H := H₀) hξ η hw.d_pos hw.v_pos.le
    hdl t (latticePoint i.1) (latticePoint i.2) hInd (hfe i)
  have hfixed (i : TestIndex) (y : Plane × Plane) (hy : y ∈ matchEnds i) :
      a ≤ (∫ ω, f i ω * (middleBridgeMass η d v ξ t y.1 y.2 ω).toReal ∂P) - ∫ ω, f i ω ∂P :=
    (hmatch hξ hw hl hdl t y.1 y.2 (latticePoint i.1) (latticePoint i.2) (f i) (hfe i) hy.1 hy.2).2
  intro n₁ n₂ K hK h₁ h₂ hsep
  let good (T : Finset TestIndex) : Prop :=
    (T.image Prod.fst).card ≤ n₁ ∧ (T.image Prod.snd).card ≤ n₂ ∧
      ∀ i ∈ T, ∀ j ∈ T, i.1 ≠ j.1 → 1 ≤ torusNorm l (latticePoint i.1 - latticePoint j.1)
  have hemp : good ∅ := by simp [good]
  obtain ⟨T, hKT, hT, hgood⟩ := randomList_version hK good hemp fun ω => ⟨h₁ ω, h₂ ω, hsep ω⟩
  let g (i : TestIndex) (ω : Ω) := f i ω - (∫ ω', f i ω' ∂P)
  let X (ω : Ω) := ∑ i ∈ K ω, g i ω
  let X' (ω : Ω) := ∑ i ∈ T ω, g i ω
  have hgm (i : TestIndex) : Measurable[N] (g i) := (hf i).sub_const _
  have hfI (i : TestIndex) : Integrable (f i) P :=
    integrable_of_mem_Icc ((hf i).mono hN le_rfl).aestronglyMeasurable (hfB i)
  have hgzero (i : TestIndex) : (∫ ω, g i ω ∂P) = 0 := by
    have hgEq : g i = fun ω => f i ω - (∫ ω', f i ω' ∂P) := rfl
    rw [hgEq, integral_sub (hfI i) (integrable_const _), integral_const,
      Measure.real, measure_univ, ENNReal.toReal_one, one_smul, sub_self]
  obtain ⟨_, hXb, hXI, hXI₂, hcent, hvar'⟩ := list_condMoments hH hN hInd T hT
    (fun ω => testIndex_card (hgood ω).1 (hgood ω).2.1) g hgm hB.le
    (fun i ω => centered_test_bound ((hf i).mono hN le_rfl).aestronglyMeasurable (hfB i) ω)
    hgzero (fun ω => hvar (T ω) n₁ n₂ (hgood ω).1 (hgood ω).2.1 (hgood ω).2.2)
  have hXX : X =ᵐ[P] X' := hKT.mono fun ω hω => by
    change (∑ i ∈ K ω, g i ω) = ∑ i ∈ T ω, g i ω
    rw [hω]
  have hXX₂ := hXX.fun_comp (fun z : ℝ => z ^ 2)
  have hcentX : condExp H P X =ᵐ[P] 0 := (condExp_congr_ae hXX).trans hcent
  have hXXlog (k : Ω → ℝ) : (fun ω => X ω * k ω) =ᵐ[P] fun ω => X' ω * k ω :=
    hXX.mono fun ω hω => congrArg (· * k ω) hω
  have hXB : ∀ᵐ ω ∂P, ‖X' ω‖ ≤ (↑(n₁ * n₂) : ℝ) * B :=
    Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hXb ω
  have hXL : Integrable (fun ω => X' ω * Real.log (Z ω).toReal) P :=
    (hlogZ.integrable (by norm_num)).bdd_mul hXI.aestronglyMeasurable hXB
  have hXM : Integrable (fun ω => X' ω * Real.log (M ω).toReal) P :=
    (hlogM.integrable (by norm_num)).bdd_mul hXI.aestronglyMeasurable hXB
  have hvarX : condExp H P (fun ω => X ω ^ 2) ≤ᵐ[P] (fun _ => C * n₁ * (n₂ : ℝ) ^ 2) := by
    filter_upwards [condExp_congr_ae (m := H) hXX₂, hvar'] with ω he hv
    exact he.le.trans (hv.trans (by
      gcongr
      exact le_max_right _ _))
  refine ⟨hXI.congr hXX.symm, hXI₂.congr hXX₂.symm,
    hXM.congr (hXXlog (fun ω => Real.log (M ω).toReal)).symm, hcentX, hvarX, ?_⟩
  have hlogEq := log_ratio_pairing hH hM hRet hM₀ hM₀eq hXI hXB hcent
    (hlogZ.integrable (by norm_num)) (hlogN.integrable (by norm_num))
  have hEq : (∫ ω, X ω * Real.log (M ω).toReal ∂P) =
      ∫ ω, X' ω * Real.log (Z ω).toReal ∂P :=
    (integral_congr_ae (hXXlog (fun ω => Real.log (M ω).toReal))).trans hlogEq
  have hA := measurableSet_matchEvent hT t
  have hAA := matchEvent_ae hKT t (bridgeKernel s b ∘ₖ ν)
  have hRetEvent : sampledLaw η d v P ξ J s b ν (matchEvent T t) =
      ∫⁻ ω, κ ω (matchingEnds (T ω)) ∂P :=
    (congrArg (fun μ : Measure (Ω × Path) => μ (matchEvent T t)) hLlaw).trans
      (retained_match_probability hH κ L t hLκ T hT)
  have hRetFin : sampledLaw η d v P ξ J s b ν (matchEvent T t) < ⊤ := by
    rw [hLlaw]
    exact measure_lt_top _ _
  have hp := hcompare hξ hw.toWindow hl hdl t I s b ν hsb hst htb hIm hIb hind hM hRet
    (matchEvent K t) (matchEvent T t) hA hAA hRetFin
  let p := (sampledLaw η d v P ξ I s b ν).real (matchEvent K t)
  let w (ω : Ω) := κ ω (matchingEnds (T ω))
  have hwm : Measurable w := (measurable_matchWeight κ T hT).mono hH le_rfl
  have hwf (ω : Ω) : w ω < ⊤ := measure_lt_top (κ ω) _
  have hRetMean : (sampledLaw η d v P ξ J s b ν).real (matchEvent T t) =
      ∫ ω, (κ ω).real (matchingEnds (T ω)) ∂P := by
    change (sampledLaw η d v P ξ J s b ν (matchEvent T t)).toReal = ∫ ω, (w ω).toReal ∂P
    rw [hRetEvent]
    exact (integral_toReal hwm.aemeasurable (Eventually.of_forall hwf)).symm
  rw [hRetMean] at hp
  have hc' : c * p ^ 4 ≤ ∫ ω, X' ω * Real.log (Z ω).toReal ∂P := by
    apply quartic_bound (div_pos ha hE) (mul_pos hB hR)
    intro Q hQ
    have hlogLower := logList_lower (H := H₀) h1 hξ κ η hw.d_pos hw.v_pos.le hdl t hInd
      f hf hfMono hB.le hfB ha.le hfixed hκZ hZpos hZ₂
      (hlogZ.integrable (by norm_num)) T hT (X := X') (fun _ => rfl) hXL hQ
    have hwle : p ^ 2 / E ≤ ∫ ω, (κ ω).real (matchingEnds (T ω)) ∂P :=
      (div_le_iff₀ hE).2 (by simpa only [mul_comm] using hp)
    have hmain := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hwle ha.le) hQ.le
    have herr := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hZbound hB.le) (sq_nonneg Q)
    calc
      _ = a * (p ^ 2 / E) / Q - B * R / Q ^ 2 := by ring
      _ ≤ _ := (sub_le_sub hmain herr).trans hlogLower
  rw [← local_matchEvent_eq K t, hEq]
  exact hc'

end KPZ
