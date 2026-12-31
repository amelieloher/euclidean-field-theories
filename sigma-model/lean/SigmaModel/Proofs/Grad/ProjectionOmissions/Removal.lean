module

public import SigmaModel.Statements.Grad.Assembly
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.InverseSupport.Main
public import SigmaModel.Proofs.Hist.JetInsertion.Measurable
public import SigmaModel.Proofs.Hist.Balance.Insertion

/-!
# The spatial removal form of a history test (P2:L3507–3513)

The removal form is measurable in the endpoint, and on the output domain it is bounded at fixed
volume: there every restored input lies in the input support.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.Grad
open scoped ENNReal

namespace SigmaModel.GradProjectionOmissions

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (h : StepData X Y (Site R R) J n)

/-- The integrand of the removal form, as a sum over all labels. -/
private noncomputable def removalTerm (u₀ : ℝ) (x : Site R R) (f : Config X n → ℂ)
    (z : State X Y n × h.Collection) : ℝ :=
  ∑ j : J, Sum.elim (fun _ => (0 : ℝ)) (spatialWeight h x u₀) (z.2 j) *
    ‖f (Collection.undo z.2 z.1).1 - f (Collection.undo (Collection.erase z.2 j) z.1).1‖ ^ 2

private theorem historyRemoval_eq (u₀ : ℝ) (x : Site R R) (f : Config X n → ℂ)
    (r : State X Y n) :
    historyRemoval h u₀ (some x) f r = ∫ γ, removalTerm h u₀ x f (r, γ) ∂h.π ∅ r := by
  unfold historyRemoval StepData.form
  refine integral_congr_ae (Filter.Eventually.of_forall fun γ => ?_)
  refine Eq.trans ?_ (Finset.sum_subset (Finset.subset_univ (members γ)) fun j _ hj => ?_)
  · refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [historyTest]
    cases γ j with
    | inl u => simp
    | inr g => rfl
  · have : ¬ (γ j).isRight := fun hr => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
    cases hγ : γ j with
    | inl u => simp [hγ]
    | inr g => simp [hγ] at this

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem slotWeight_mem {u₀ : ℝ} (hu₀ : 0 ≤ u₀) (x : Site R R) (s : Unit ⊕ h.Word) :
    0 ≤ Sum.elim (fun _ => (0 : ℝ)) (spatialWeight h x u₀) s ∧
      Sum.elim (fun _ => (0 : ℝ)) (spatialWeight h x u₀) s ≤ 1 := by
  cases s with
  | inl u => exact ⟨le_rfl, zero_le_one⟩
  | inr g =>
      exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu₀) (Nat.cast_nonneg _))⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem measurable_slotWeight (u₀ : ℝ) (x : Site R R) :
    Measurable (Sum.elim (fun _ : Unit => (0 : ℝ)) (spatialWeight h x u₀)) := by
  refine Measurable.sumElim measurable_const fun T _ => ?_
  exact HistoryJetInsertion.measurableSet_word_shape (d := h) fun s =>
    Real.exp (-u₀ * (s.1.biUnion fun j => (h.rules j).patch).sup (siteDist x)) ∈ T

variable {h} {C c₀ cPath : ℝ} {P : ℕ}

private theorem measurable_removalTerm (hp : RuleProperties h C P c₀ cPath) (u₀ : ℝ)
    (x : Site R R) {f : Config X n → ℂ} (hf : Measurable f) :
    Measurable (removalTerm h u₀ x f) := by
  have hu := HistoryJetInsertion.measurable_collection_undo hp
  refine Finset.measurable_sum _ fun j _ => Measurable.mul ?_ ?_
  · exact (measurable_slotWeight h u₀ x).comp ((measurable_pi_apply j).comp measurable_snd)
  · have h1 : Measurable fun z : State X Y n × h.Collection =>
        f (Collection.undo z.2 z.1).1 := hf.comp (measurable_fst.comp hu)
    have h2 : Measurable fun z : State X Y n × h.Collection =>
        f (Collection.undo (Collection.erase z.2 j) z.1).1 :=
      hf.comp (measurable_fst.comp (hu.comp (measurable_fst.prodMk
        ((HistBalance.measurable_erase (d := h) j).comp measurable_snd))))
    exact (h1.sub h2).norm.pow_const 2

variable (hn : 3 ≤ n) (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcPath : 0 < cPath) (hR : 3 ≤ R)
  (hp : RuleProperties h C P c₀ cPath) (hs : RuleSmooth h C P)

include hn hC hc₀ hcPath hR hp hs

/-- The removal form is measurable in the endpoint. -/
theorem measurable_historyRemoval (u₀ : ℝ) (x : Site R R) {f : Config X n → ℂ}
    (hf : Measurable f) : Measurable (historyRemoval h u₀ (some x) f) := by
  obtain ⟨hfin, -, hw, -⟩ := HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcPath R hR
    X Y J h hp hs ∅ MeasurableSet.empty
  have := hfin
  have hZ : Measurable (h.weights ∅).Z := hw.stronglyMeasurable.integral_prod_right'.measurable
  have hdens : Measurable fun z : State X Y n × h.Collection =>
      ENNReal.ofReal ((h.weights ∅).weight z.1 z.2 / (h.weights ∅).Z z.1) :=
    (hw.div (hZ.comp measurable_fst)).ennreal_ofReal
  have he : historyRemoval h u₀ (some x) f = fun r => ∫ γ,
      (ENNReal.ofReal ((h.weights ∅).weight r γ / (h.weights ∅).Z r)).toReal *
        removalTerm h u₀ x f (r, γ) ∂(h.weights ∅).reference := by
    funext r
    rw [historyRemoval_eq]
    exact integral_withDensity_eq_integral_toReal_smul
      (hdens.comp measurable_prodMk_left) (Filter.Eventually.of_forall fun _ =>
        ENNReal.ofReal_lt_top) _
  rw [he]
  exact ((hdens.ennreal_toReal.mul
    (measurable_removalTerm hp u₀ x hf)).stronglyMeasurable.integral_prod_right').measurable

/-- On the output domain the removal form is bounded at fixed volume. -/
theorem exists_historyRemoval_le {u₀ : ℝ} (hu₀ : 0 ≤ u₀) (x : Site R R)
    {f : Config X n → ℂ} (hf : ContinuousOn f (Prod.fst '' h.chart)) :
    ∃ K : ℝ, ∀ r ∈ h.output, historyRemoval h u₀ (some x) f r ≤ K := by
  have hcompact : IsCompact (Prod.fst '' h.inputSupport) :=
    (show IsClosed h.inputSupport from isClosed_closure).isCompact.image continuous_fst
  have hsub : Prod.fst '' h.inputSupport ⊆ Prod.fst '' h.chart :=
    Set.image_mono (hp.domains.2.2.2.1.trans hp.domains.2.2.2.2.1)
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn (hf.mono hsub)
  refine ⟨∑ _j : J, (2 * M) ^ 2, fun r hr => ?_⟩
  have hrc : r ∈ h.chart := hp.domains.2.2.2.2.2 hr
  obtain ⟨-, -, -, -, -, hat⟩ := HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcPath R hR
    X Y J h hp hs ∅ MeasurableSet.empty
  obtain ⟨-, -, hprob, hact⟩ := hat r hrc
  have := hprob
  have hbound : ∀ γ : h.Collection, h.active ∅ r γ →
      ‖f (Collection.undo γ r).1‖ ≤ M := fun γ hγ =>
    hM _ ⟨_, HistoryInverseSupport.undo_mem_inputSupport hp hs r hr γ hγ, rfl⟩
  have herase : ∀ (γ : h.Collection) (j : J), h.active ∅ r γ →
      h.active ∅ r (Collection.erase γ j) := by
    intro γ j ⟨h1, h2, h3⟩
    have hslot : ∀ k g, Collection.erase γ j k = Sum.inr g → k ≠ j ∧ γ k = Sum.inr g := by
      intro k g hk
      rcases eq_or_ne k j with rfl | hkj
      · simp [Collection.erase] at hk
      · rw [Collection.erase, Function.update_of_ne hkj] at hk
        exact ⟨hkj, hk⟩
    refine ⟨h1, ⟨fun k g hk => h2.1 k g (hslot k g hk).2, fun k l g g' hkl hk hl =>
      h2.2 k l g g' hkl (hslot k g hk).2 (hslot l g' hl).2⟩, fun g hg => h3 g ?_⟩
    obtain ⟨k, hk⟩ := HistoryJetInsertion.mem_memberList.mp hg
    exact HistoryJetInsertion.mem_memberList.mpr ⟨k, (hslot k g hk).2⟩
  rw [historyRemoval_eq]
  refine (integral_mono_of_nonneg (g := fun _ => ∑ _j : J, (2 * M) ^ 2)
    (Filter.Eventually.of_forall fun γ => ?_) (integrable_const _) ?_).trans_eq ?_
  · exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (slotWeight_mem h hu₀ x _).1 (sq_nonneg _)
  · refine hact.mono fun γ hγ => Finset.sum_le_sum fun j _ => ?_
    refine (mul_le_of_le_one_left (sq_nonneg _) (slotWeight_mem h hu₀ x _).2).trans
      (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    exact (norm_sub_le _ _).trans
      (by linarith [hbound γ hγ, hbound _ (herase γ j hγ)])
  · rw [integral_const, probReal_univ, one_smul]

end SigmaModel.GradProjectionOmissions
