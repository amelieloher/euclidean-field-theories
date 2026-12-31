module

public import SigmaModel.Defs.Grad.Cost
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.InverseExists.Closed.HistoryInverseExists
public import SigmaModel.Proofs.Hist.InverseEnergy.Proof
public import SigmaModel.Proofs.Hist.InverseEnergy.Interaction
public import SigmaModel.Proofs.Hist.InverseEnergy.Measure
public import SigmaModel.Proofs.Hist.InverseSupport.Main
public import SigmaModel.Proofs.Hist.Omission.Measurable
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# History facts for `GradProjectionVariance` (t.grad.project, P2:L3592–3602)

For one step: the history law as a kernel, the removal form as an integral of a measurable
function of the endpoint and the collection, its bounds over a compact set of endpoints, and
the variance inequality of `l.hist.inverse` for the history average.
-/

public section

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Grad SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.GradProjectionVariance

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (h : StepData X Y (Site R R) J n)

/-- The weights of the removal forms of `historyRemoval`. -/
def removalWeight (u₀ : ℝ) (o : Option (Site R R)) : h.Word → ℝ :=
  o.elim (fun _ => 1) (fun x => spatialWeight h x u₀)

/-- The integrand of the removal form, on endpoints with their collections. -/
def removalTerm (u₀ : ℝ) (o : Option (Site R R)) (f : Config X n → ℂ)
    (z : State X Y n × h.Collection) : ℝ :=
  ∑ j, Sum.elim (fun _ => 0) (removalWeight h u₀ o) (z.2 j) *
    ‖f (Collection.undo z.2 z.1).1 - f (Collection.undo (Collection.erase z.2 j) z.1).1‖ ^ 2

theorem historyRemoval_eq (u₀ : ℝ) (o : Option (Site R R)) (f : Config X n → ℂ)
    (r : State X Y n) :
    historyRemoval h u₀ o f r = ∫ γ, removalTerm h u₀ o f (r, γ) ∂h.π ∅ r := by
  have hw : historyRemoval h u₀ o f r =
      h.form ∅ r (removalWeight h u₀ o) (historyTest h f r) := by
    cases o <;> rfl
  rw [hw]
  unfold StepData.form removalTerm
  refine integral_congr_ae (.of_forall fun γ => ?_)
  change (∑ j ∈ members γ, _) = ∑ j, _
  unfold members
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rcases hj : γ j with a | g
  · simp
  · simp [historyTest]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem removalWeight_bounds {u₀ : ℝ} (hu₀ : 0 ≤ u₀) (o : Option (Site R R))
    (s : Unit ⊕ h.Word) :
    0 ≤ Sum.elim (fun _ => (0 : ℝ)) (removalWeight h u₀ o) s ∧
      Sum.elim (fun _ => (0 : ℝ)) (removalWeight h u₀ o) s ≤ 1 := by
  rcases s with a | g
  · simp
  cases o with
  | none => simp [removalWeight]
  | some x =>
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu₀) (Nat.cast_nonneg _)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem removalTerm_nonneg {u₀ : ℝ} (hu₀ : 0 ≤ u₀) (o : Option (Site R R))
    (f : Config X n → ℂ) (z : State X Y n × h.Collection) : 0 ≤ removalTerm h u₀ o f z :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (removalWeight_bounds h hu₀ o _).1 (sq_nonneg _)

theorem historyRemoval_nonneg {u₀ : ℝ} (hu₀ : 0 ≤ u₀) (o : Option (Site R R))
    (f : Config X n → ℂ) (r : State X Y n) : 0 ≤ historyRemoval h u₀ o f r := by
  rw [historyRemoval_eq]
  exact integral_nonneg fun γ => removalTerm_nonneg h hu₀ o f _

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_removalTerm (hnorm : ∀ j, (h.rules j).Normalized) {f : Config X n → ℂ}
    (hf : Measurable f) (u₀ : ℝ) (o : Option (Site R R)) :
    Measurable (removalTerm h u₀ o f) := by
  have hT : Measurable (Sum.elim (fun _ : Unit => (0 : ℝ)) (removalWeight h u₀ o)) := by
    refine measurable_const.sumElim ?_
    cases o with
    | none => exact measurable_const
    | some x => exact (HistoryInverseEnergy.bounded_spatialWeight (d := h) x u₀).measurable
  have hF : Measurable fun z : State X Y n × h.Collection => f (Collection.undo z.2 z.1).1 :=
    hf.comp (HistorySiteOmission.measurable_collection_undo hnorm).fst
  unfold removalTerm
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  refine (hT.comp ((measurable_pi_apply j).comp measurable_snd)).mul ?_
  exact ((hF.sub (hF.comp (measurable_fst.prodMk
    ((HistoryInverseEnergy.measurable_erase (d := h) j).comp measurable_snd)))).norm).pow_const 2

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The removal term is bounded where the test is bounded at the reconstructed fields. -/
theorem removalTerm_le {u₀ : ℝ} (hu₀ : 0 ≤ u₀) (o : Option (Site R R)) {f : Config X n → ℂ}
    {z : State X Y n × h.Collection} {M : ℝ}
    (hM : ‖f (Collection.undo z.2 z.1).1‖ ≤ M)
    (hMe : ∀ j, ‖f (Collection.undo (Collection.erase z.2 j) z.1).1‖ ≤ M) :
    removalTerm h u₀ o f z ≤ ∑ _j : J, (M + M) ^ 2 := by
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : ‖f (Collection.undo z.2 z.1).1 -
      f (Collection.undo (Collection.erase z.2 j) z.1).1‖ ≤ M + M :=
    (norm_sub_le _ _).trans (add_le_add hM (hMe j))
  exact (mul_le_mul (removalWeight_bounds h hu₀ o _).2
    (pow_le_pow_left₀ (norm_nonneg _) h1 2) (sq_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Over a compact set of endpoints the test and its site derivatives are bounded at all
fields reconstructed by active collections and their deletions (P2:L1847–1857). -/
theorem exists_bounds {C c₀ cPath : ℝ} {P : ℕ} (hp : RuleProperties h C P c₀ cPath)
    (hs : RuleSmooth h C P) {f : Config X n → ℂ}
    (hf : ContinuousOn f (Prod.fst '' h.chart))
    (hD : ∀ x, ContinuousOn (fun q => complexSiteSq f q x) (Prod.fst '' h.chart))
    {K : Set (State X Y n)} (hK : IsCompact K) (hKc : K ⊆ h.chart) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ K, ∀ γ : h.Collection, h.active ∅ r γ →
      ‖f (Collection.undo γ r).1‖ ≤ M ∧
      (∀ j, ‖f (Collection.undo (Collection.erase γ j) r).1‖ ≤ M) ∧
      ∀ x, complexSiteSq f (Collection.undo γ r).1 x ≤ M := by
  obtain ⟨K', hK', hK'c, hpre⟩ := HistoryInverseSupport.compact_preimages hp hs K hK hKc
  have hcont : ContinuousOn (fun r : State X Y n =>
      (‖f r.1‖, fun x => complexSiteSq f r.1 x)) K' := by
    have hm : Set.MapsTo Prod.fst K' (Prod.fst '' h.chart) :=
      fun r hr => Set.mem_image_of_mem _ (hK'c hr)
    refine (hf.norm.comp continuous_fst.continuousOn hm).prodMk ?_
    exact continuousOn_pi.mpr fun x => (hD x).comp continuous_fst.continuousOn hm
  obtain ⟨M, hM⟩ := hK'.exists_bound_of_continuousOn hcont
  have hmem (r : State X Y n) (hr : r ∈ K) (γ : h.Collection) (hγ : h.active ∅ r γ) :
      ‖f (Collection.undo γ r).1‖ ≤ max M 0 ∧
      ∀ x, complexSiteSq f (Collection.undo γ r).1 x ≤ max M 0 := by
    have hin : Collection.undo γ r ∈ K' :=
      hpre r hr γ hγ.2.1 fun g hg => subset_closure (hγ.2.2 g hg).2
    have h1 := (hM _ hin).trans (le_max_left M 0)
    rw [Prod.norm_def, max_le_iff, norm_norm] at h1
    exact ⟨h1.1, fun x => (le_abs_self _).trans
      ((norm_le_pi_norm (fun x => complexSiteSq f (Collection.undo γ r).1 x) x).trans h1.2)⟩
  refine ⟨max M 0, le_max_right _ _, fun r hr γ hγ => ?_⟩
  exact ⟨(hmem r hr γ hγ).1, fun j => (hmem r hr _ (HistoryInverseExists.active_erase hγ j)).1,
    (hmem r hr γ hγ).2⟩

/-- The history law is a measurable function of the endpoint. -/
theorem exists_lawKernel (hn : 3 ≤ n) (hR : 3 ≤ R) {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties h C P c₀ cPath) (hs : RuleSmooth h C P) :
    ∃ κ : Kernel (State X Y n) h.Collection, IsSFiniteKernel κ ∧ ∀ r, κ r = h.π ∅ r := by
  obtain ⟨hfin, -, hw, -⟩ := HistoryNormalisation.proof n hn C P c₀ cPath hp.positive.1
    hp.positive.2.2.1 hp.positive.2.2.2 R hR X Y J h hp hs ∅ MeasurableSet.empty
  have hZ : Measurable (fun r => (h.weights ∅).Z r) :=
    (hw.stronglyMeasurable.integral_prod_right' (ν := (h.weights ∅).reference)).measurable
  have hd : Measurable (Function.uncurry fun (r : State X Y n) (γ : h.Collection) =>
      ENNReal.ofReal (h.weight ∅ r γ / (h.weights ∅).Z r)) :=
    (hw.div (hZ.comp measurable_fst)).ennreal_ofReal
  refine ⟨(Kernel.const _ (h.weights ∅).reference).withDensity
    (fun r γ => ENNReal.ofReal (h.weight ∅ r γ / (h.weights ∅).Z r)),
    Kernel.IsSFiniteKernel.withDensity _ fun _ _ => ENNReal.ofReal_ne_top, fun r => ?_⟩
  rw [Kernel.withDensity_apply _ hd]
  rfl

theorem law_facts (hn : 3 ≤ n) (hR : 3 ≤ R) {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties h C P c₀ cPath) (hs : RuleSmooth h C P) {r : State X Y n}
    (hr : r ∈ h.chart) :
    IsProbabilityMeasure (h.π ∅ r) ∧ ∀ᵐ γ ∂h.π ∅ r, h.active ∅ r γ := by
  obtain ⟨-, -, -, -, -, hint⟩ := HistoryNormalisation.proof n hn C P c₀ cPath hp.positive.1
    hp.positive.2.2.1 hp.positive.2.2.2 R hR X Y J h hp hs ∅ MeasurableSet.empty
  exact ⟨(hint r hr).2.2.1, (hint r hr).2.2.2⟩

/-- Activity of a collection is a measurable condition. -/
theorem measurableSet_active (hn : 3 ≤ n) (hR : 3 ≤ R) {C c₀ cPath : ℝ} {P : ℕ}
    (hp : RuleProperties h C P c₀ cPath) (hs : RuleSmooth h C P) :
    MeasurableSet {z : State X Y n × h.Collection | h.active ∅ z.1 z.2} := by
  obtain ⟨-, -, hw, -⟩ := HistoryNormalisation.proof n hn C P c₀ cPath hp.positive.1
    hp.positive.2.2.1 hp.positive.2.2.2 R hR X Y J h hp hs ∅ MeasurableSet.empty
  have he : {z : State X Y n × h.Collection | h.active ∅ z.1 z.2} =
      {z | 0 < Function.uncurry (h.weights ∅).weight z} := by
    ext z
    change h.active ∅ z.1 z.2 ↔ 0 < h.weight ∅ z.1 z.2
    unfold StepData.weight
    split_ifs with ha
    · refine iff_of_true ha (mul_pos (Real.exp_pos _) (List.prod_pos fun a ha' => ?_))
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha'
      exact (ha.2.2 g hg).2
    · exact iff_of_false ha (lt_irrefl _)
  rw [he]
  exact measurableSet_lt measurable_const hw

/-- The variance of the history average is at most twice the unit removal form
(`l.hist.inverse`, P2:L2104–2108 and L3601). -/
theorem history_variance (n : ℕ) (hn : 3 ≤ n) (C α c₀ cPath : ℝ) (P sStar : ℕ)
    (hC : 1 ≤ C) (hα : 0 < α) (hc₀ : 0 < c₀) (hcP : 0 < cPath) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ h : StepData X Y (Site R R) J n, b₀ ≤ h.b →
      RuleProperties h C P c₀ cPath → RuleSmooth h C P → Hist.Incoming h C P α sStar →
    ∀ f : Config X n → ℂ, Measurable f → ContinuousOn f (Prod.fst '' h.chart) →
      (∀ x, ContinuousOn (fun q => complexSiteSq f q x) (Prod.fst '' h.chart)) →
    ∀ r ∈ h.chart, ∀ u₀ : ℝ,
      ∫ γ, ‖historyTest h f r γ - historyMean h f r‖ ^ 2 ∂h.π ∅ r ≤
        2 * historyRemoval h u₀ none f r := by
  obtain ⟨b₁, hb₁, hex⟩ := HistoryInverseExists.proof n hn α hα C P c₀ cPath sStar hC hc₀ hcP
  obtain ⟨b₂, -, hen⟩ := HistoryInverseEnergy.proof n hn α hα C P c₀ cPath sStar hC hc₀ hcP
  refine ⟨max b₁ b₂, hb₁.trans (le_max_left _ _), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ h hb hp hs hin f hfm hf hD r hr u₀
  obtain ⟨M, -, hM⟩ := exists_bounds h hp hs hf hD (isCompact_singleton (x := r))
    (Set.singleton_subset_iff.mpr hr)
  obtain ⟨-, hact⟩ := law_facts h hn hR hp hs hr
  set T := historyTest h f r with hT
  have hTm : Measurable T := hfm.comp ((HistorySiteOmission.measurable_collection_undo
    hp.normalized).comp measurable_prodMk_left).fst
  classical
  set F : h.Collection → ℂ := fun γ => if ‖T γ‖ ≤ M then T γ else 0 with hF
  have hFm : Measurable F :=
    Measurable.ite (measurableSet_le hTm.norm measurable_const) hTm measurable_const
  have hFb : boundedTest F := by
    refine ⟨max M 0, le_max_right _ _, fun γ => ?_⟩
    simp only [hF]
    split_ifs with h
    · exact h.trans (le_max_left _ _)
    · simp
  obtain ⟨G, hG, -⟩ := (hex R hR X Y J h ((le_max_left _ _).trans hb) hp hs hin ∅
    MeasurableSet.empty).1 r hr F hFm hFb
  have hvar := (hen R hR X Y J h ((le_max_right _ _).trans hb) hp hs hin ∅
    MeasurableSet.empty r hr F G hFm hFb hG).2
  have hFT (γ : h.Collection) (hγ : h.active ∅ r γ) :
      F γ = T γ ∧ ∀ j, F (Collection.erase γ j) = T (Collection.erase γ j) :=
    ⟨ite_eq_left (hM r rfl γ hγ).1, fun j => ite_eq_left ((hM r rfl γ hγ).2.1 j)⟩
  have hae : F =ᵐ[h.π ∅ r] T := hact.mono fun γ hγ => (hFT γ hγ).1
  have hmean : (∫ γ, F γ ∂h.π ∅ r) = historyMean h f r := integral_congr_ae hae
  have hform : h.form ∅ r (fun _ => 1) F = historyRemoval h u₀ none f r := by
    change _ = h.form ∅ r (fun _ => 1) T
    unfold StepData.form
    refine integral_congr_ae (hact.mono fun γ hγ => Finset.sum_congr rfl fun j _ => ?_)
    rw [(hFT γ hγ).1, (hFT γ hγ).2 j]
  rw [hmean, hform] at hvar
  refine le_of_eq_of_le (integral_congr_ae (hae.mono fun γ hγ => ?_)) hvar
  dsimp only
  rw [hγ]

end

end SigmaModel.GradProjectionVariance

end
