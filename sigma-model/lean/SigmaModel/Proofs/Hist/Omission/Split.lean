module

public import SigmaModel.Statements.Hist.Omissions
public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Proofs.Hist.Omission.Measurable

/-!
# The omitted law: empty omission, forced indices and reserved factors (P2:L1883–1914)

Used by `HistorySiteOmission` and `HistoryFinalOmission`. The statements `HistoryForcedLast`
and `HistoryJointLaw` enter as hypotheses.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistorySiteOmission

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P : ℕ}

omit [DecidableEq X] [DecidableEq Y] in
private theorem measurable_fine (hd : RuleProperties d C P c₀ cPath) :
    Measurable fun z : State X Y n × d.Collection => (Hist.Collection.undo z.2 z.1).1 :=
  measurable_fst.comp (measurable_collection_undo hd.normalized)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem omittedJoint_empty_univ : d.omittedJoint ∅ Set.univ = d.jointLaw := by
  classical
  unfold StepData.omittedJoint StepData.jointLaw
  refine congrArg _ (funext fun z => congrArg _ ?_)
  by_cases h : z.1 ∈ d.output
  · have h' : z.1 ∈ d.output ∩ Set.univ := ⟨h, trivial⟩
    rw [ite_eq_left h', ite_eq_left h, Finset.sdiff_empty]
  · have h' : z.1 ∉ d.output ∩ Set.univ := fun x => h x.1
    rw [ite_eq_right h', ite_eq_right h]

/-- With nothing omitted the law is the law of the run, and its fine marginal is the input
marginal (P2:L1910–1914). -/
theorem empty_omission (hJoint : HistoryJointLaw.Stmt) (hn : 3 ≤ n) (hC : 1 ≤ C)
    (hc₀ : 0 < c₀) (hcPath : 0 < cPath) (hR : 3 ≤ R)
    (hd : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P) :
    d.omittedJoint ∅ Set.univ = (d.runLaw ∅).map (fun z => z.2.finish z.1) ∧
      d.restoredFine (d.omittedJoint ∅ Set.univ) = d.input.map Prod.fst := by
  obtain ⟨h1, -, h3, -⟩ := hJoint n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d hd hs
  refine ⟨by rw [omittedJoint_empty_univ, h1], ?_⟩
  unfold StepData.restoredFine
  rw [omittedJoint_empty_univ, ← h3,
    Measure.map_map measurable_fst (measurable_collection_undo hd.normalized)]
  rfl

/-- One forced attempt index for every omitted label (P2:L1910–1914). -/
theorem forced_bounds (hForced : HistoryForcedLast.Stmt) (hn : 3 ≤ n) (hC : 1 ≤ C)
    (hc₀ : 0 < c₀) (hcPath : 0 < cPath) (hR : 3 ≤ R)
    (hd : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P) {K : ℕ}
    (hK : ∀ j, 1 + C * ∑ k ∈ neighbours d.rules j, ((d.rules k).moving.card : ℝ) ≤ K)
    (L : Finset J) {E : Set (State X Y n)} (hE : MeasurableSet E) :
    (∀ G : State X Y n × d.Collection → ℝ≥0∞, Measurable G →
      (∫⁻ z, G z ∂d.omittedJoint L E) ≤
        (K : ℝ≥0∞) ^ L.card * ⨆ F : Finset (J × ℕ), ∫⁻ z, G (z.2.finish z.1) ∂d.runLaw F) ∧
      d.restoredFine (d.omittedJoint L E) ≤ (K : ℝ≥0∞) ^ L.card • d.input.map Prod.fst := by
  obtain ⟨hsum, hF⟩ :=
    hForced n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d hd hs K hK L E hE
  have hcard : ((Finset.univ : Finset (L → Fin K)).card : ℝ≥0∞) = (K : ℝ≥0∞) ^ L.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow]
  constructor
  · intro G hG
    rw [hsum, lintegral_sum_measure, tsum_fintype, ← hcard, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun a _ => ?_
    have hfin : Measurable fun z : State X Y n × d.Word => z.2.finish z.1 :=
      measurable_finish hd.normalized
    exact (lintegral_mono' (hF _).1 le_rfl).trans ((lintegral_map hG hfin).le.trans
      (le_iSup (fun F => ∫⁻ z, G (z.2.finish z.1) ∂d.runLaw F) (forcedIndices a)))
  · unfold StepData.restoredFine
    rw [hsum, Measure.map_sum (measurable_fine hd).aemeasurable]
    refine Measure.le_iff.mpr fun A hA => ?_
    rw [Measure.sum_apply _ hA, tsum_fintype, Measure.smul_apply, smul_eq_mul, ← hcard,
      ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun a _ => (hF (forcedIndices a)).2 A

omit [DecidableEq X] [DecidableEq Y] in
/-- The reserved pass factors are taken out of the density (P2:L1904–1909). -/
theorem omittedJoint_le_reserved (hd : RuleProperties d C P c₀ cPath) {L B : Finset J}
    (hLB : Disjoint L B) {E : Set (State X Y n)} {δ : ℝ}
    (hB : ∀ r ∈ E ∩ d.output, (∏ j ∈ B, (d.rules j).pass r) ≤ δ) :
    d.omittedJoint L E ≤ ENNReal.ofReal δ • d.omittedJoint (L ∪ B) E := by
  classical
  unfold StepData.omittedJoint
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_mono (Filter.Eventually.of_forall fun z => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs with hz
  swap
  · simp
  have hpass : ∀ j, 0 ≤ (d.rules j).pass z.1 := fun j =>
    ((hd.normalized j).2.2.2.2.2.2.2.1 z.1).1
  have hw : 0 ≤ d.weight ∅ z.1 z.2 := by
    unfold StepData.weight
    split_ifs with ha
    · refine mul_nonneg (Real.exp_pos _).le (List.prod_nonneg fun x hx => ?_)
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      exact (ha.2.2 g hg).2.le
    · exact le_rfl
  have hBz := hB z.1 ⟨hz.2, hz.1⟩
  have hδ : 0 ≤ δ := (Finset.prod_nonneg fun j _ => hpass j).trans hBz
  have hsplit : (∏ j ∈ Finset.univ \ L, (d.rules j).pass z.1) =
      (∏ j ∈ Finset.univ \ (L ∪ B), (d.rules j).pass z.1) *
        ∏ j ∈ B, (d.rules j).pass z.1 := by
    have hsub : B ⊆ Finset.univ \ L := fun j hj => Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, Finset.disjoint_right.mp hLB hj⟩
    rw [← Finset.prod_sdiff hsub, sdiff_sdiff_left]
    rfl
  rw [← ENNReal.ofReal_mul hδ]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hsplit, mul_div_assoc', mul_comm δ]
  refine div_le_div_of_nonneg_right ?_ hd.normalizer.2.le
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left hBz (mul_nonneg (mul_nonneg (Real.exp_pos _).le hw)
    (Finset.prod_nonneg fun j _ => hpass j))

omit [DecidableEq X] [DecidableEq Y] in
/-- A bound by a multiple passes to integrals and to the fine marginal. -/
theorem bounds_of_le_smul (hd : RuleProperties d C P c₀ cPath)
    {ν ν' : Measure (State X Y n × d.Collection)} {a k : ℝ≥0∞} (h : ν ≤ a • ν')
    {G : State X Y n × d.Collection → ℝ≥0∞} {S : ℝ≥0∞} {μ : Measure (Config X n)} :
    ((∫⁻ z, G z ∂ν') ≤ k * S → (∫⁻ z, G z ∂ν) ≤ a * k * S) ∧
      (d.restoredFine ν' ≤ k • μ → d.restoredFine ν ≤ (a * k) • μ) := by
  constructor
  · intro h'
    calc (∫⁻ z, G z ∂ν) ≤ ∫⁻ z, G z ∂(a • ν') := lintegral_mono' h le_rfl
      _ = a * ∫⁻ z, G z ∂ν' := by rw [lintegral_smul_measure, smul_eq_mul]
      _ ≤ a * (k * S) := mul_le_mul_right h' a
      _ = a * k * S := (mul_assoc _ _ _).symm
  · intro h'
    unfold StepData.restoredFine at h' ⊢
    refine (Measure.map_mono h (measurable_fine hd)).trans ?_
    rw [Measure.map_smul a (measurable_fine hd).aemeasurable, mul_smul]
    refine Measure.le_iff.mpr fun A _ => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_right (h' A) a

end SigmaModel.HistorySiteOmission
