module

public import SigmaModel.Statements.Hist.Rates
public import SigmaModel.Proofs.Hist.Balance.Collections
public import Mathlib.MeasureTheory.Integral.Marginal

/-!
# `HistoryInsertionBalance` (u.hist.balance, P2:L2054–2058)

Palm balance of the law of collections. The product reference is split at the slot
of the distinguished history; the insertion identity of the weight does the rest.
-/

public section

-- One variable block serves the whole file; several lemmas do not use every instance.
set_option linter.unusedSectionVars false

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistBalance

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}

theorem regular_of_rules {C c₀ cPath : ℝ} {P : ℕ} (hP : RuleProperties d C P c₀ cPath)
    (hS : RuleSmooth d C P) : Regular d :=
  ⟨hP.normalized, hS.jacMeasurable, fun z => (hP.cutoff z).1, hP.energy.1⟩

theorem isFiniteMeasure_historyReference (hd : Regular d) :
    IsFiniteMeasure (historyReference (rules := d.rules) (budget := d.budget) d.cap) := by
  have hmark : ∀ (s : Shape J d.budget) i,
      IsFiniteMeasure (markReference (rules := d.rules) s i) := by
    intro s i
    have := (hd.normalized (s.2.2 i).1).1
    unfold markReference
    split_ifs <;> infer_instance
  have hprio : IsFiniteMeasure priorityReference := by
    unfold priorityReference
    infer_instance
  have : IsFiniteMeasure (wordReference (rules := d.rules) (budget := d.budget)) := by
    unfold wordReference
    rw [Measure.sum_fintype]
    infer_instance
  unfold historyReference
  infer_instance

/-- The histories that occupy the slot `j`. -/
private theorem measurableSet_leastFail (j : J) :
    MeasurableSet {g : d.Word | LeastFail j g} :=
  measurableSet_shape d fun s => j ∈ s.failures ∧ ∀ k ∈ s.failures, j ≤ k

private theorem ae_isHistory :
    ∀ᵐ g ∂historyReference (rules := d.rules) (budget := d.budget) d.cap,
      g.IsHistory d.cap :=
  ae_restrict_mem (measurableSet_isHistory (d := d) d.cap)

/-- Every history has exactly one least failing label. -/
private theorem lintegral_history (f : d.Word → ℝ≥0∞) :
    ∫⁻ g, f g ∂historyReference (rules := d.rules) (budget := d.budget) d.cap =
      ∑ j : J, ∫⁻ g in {g | LeastFail j g}, f g
        ∂historyReference (rules := d.rules) (budget := d.budget) d.cap := by
  have hdis : Pairwise (Function.onFun Disjoint fun j : J => {g : d.Word | LeastFail j g}) := by
    intro j k hjk
    exact Set.disjoint_left.2 fun g hj hk =>
      hjk (le_antisymm (hj.2 k hk.1) (hk.2 j hj.1))
  have hcover : ∀ᵐ g ∂historyReference (rules := d.rules) (budget := d.budget) d.cap,
      g ∈ ⋃ j : J, {g : d.Word | LeastFail j g} :=
    ae_isHistory.mono fun g hg => Set.mem_iUnion.2 (exists_leastFail hg)
  conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hcover]
  rw [lintegral_iUnion measurableSet_leastFail hdis, tsum_fintype]

/-- The value of a test on the collection without slot `j` and the history in it. -/
@[expose] def slotEval {M : Type*} [Zero M] (f : d.Collection × d.Word → M) (j : J)
    (γ : d.Collection) : M :=
  Sum.elim (fun _ => 0) (fun g => f (Collection.erase γ j, g)) (γ j)

theorem measurable_erase (j : J) :
    Measurable fun γ : d.Collection => Collection.erase γ j := by
  have := (measurable_update' (a := j)).comp
    ((measurable_id (α := d.Collection)).prodMk
      (measurable_const (a := (Sum.inl () : Unit ⊕ d.Word))))
  exact this

theorem measurable_slotEval {M : Type*} [Zero M] [MeasurableSpace M]
    {f : d.Collection × d.Word → M} (hf : Measurable f) (j : J) :
    Measurable (slotEval f j) := by
  have h : Measurable fun p : (Unit ⊕ d.Word) × d.Collection =>
      Sum.elim (fun _ => (0 : M)) (fun g => f (Collection.erase p.2 j, g)) p.1 := by
    refine measurable_sum_prod measurable_const ?_
    have hm : Measurable fun p : d.Word × d.Collection => (Collection.erase p.2 j, p.1) :=
      ((measurable_erase j).comp measurable_snd).prodMk measurable_fst
    have := hf.comp hm
    exact this
  have hm : Measurable fun γ : d.Collection => (γ j, γ) :=
    (measurable_pi_apply j).prodMk measurable_id
  have := h.comp hm
  exact this

theorem weight_ne_zero_active {E : Set d.Word} {r : State X Y n} {γ : d.Collection}
    (h : d.weight E r γ ≠ 0) : d.active E r γ := by
  classical
  by_contra hn
  exact h (ite_eq_right hn)

theorem Z_nonneg (E : Set d.Word) (r : State X Y n) : 0 ≤ d.Z E r :=
  integral_nonneg fun γ => weight_nonneg E r γ

theorem pi_eq (E : Set d.Word) (r : State X Y n) :
    d.π E r = (collectionReference d.cap).withDensity
      fun γ => ENNReal.ofReal (d.weight E r γ / d.Z E r) := rfl

/-- Palm balance for nonnegative measurable tests. -/
theorem lintegral_balance (hd : Regular d) {E : Set d.Word} (hE : MeasurableSet E)
    (r : State X Y n) {F : d.Collection × d.Word → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ γ, ∑ j : J, slotEval F j γ ∂d.π E r =
      ∫⁻ γ, ∫⁻ g, ENNReal.ofReal (d.rate E r γ g) * F (γ, g)
        ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ∂d.π E r := by
  have := isFiniteMeasure_historyReference hd
  set H := historyReference (rules := d.rules) (budget := d.budget) d.cap with hH
  set ν : J → Measure (Unit ⊕ d.Word) := fun j =>
    Measure.dirac (Sum.inl ()) + (H.restrict {g | LeastFail j g}).map Sum.inr with hν
  set ρ : d.Collection → ℝ≥0∞ := fun γ => ENNReal.ofReal (d.weight E r γ / d.Z E r) with hρ
  have hρm : Measurable ρ := ((measurable_weight hd hE r).div_const _).ennreal_ofReal
  have hπ : ∀ G : d.Collection → ℝ≥0∞, Measurable G →
      ∫⁻ γ, G γ ∂d.π E r = ∫⁻ γ, ρ γ * G γ ∂Measure.pi ν := by
    intro G hG
    rw [pi_eq, lintegral_withDensity_eq_lintegral_mul _ hρm hG]
    change ∫⁻ γ in {γ | Collection.Valid d.cap γ}, ρ γ * G γ ∂Measure.pi ν = _
    refine setLIntegral_eq_of_support_subset fun γ hγ => ?_
    have hw : d.weight E r γ ≠ 0 := by
      intro h0
      apply hγ
      simp [hρ, h0]
    exact (weight_ne_zero_active hw).2.1
  have hint : ∀ j : J, Measurable fun p : d.Collection × d.Word =>
      ENNReal.ofReal (d.rate E r p.1 p.2) * F p :=
    fun _ => (measurable_rate hd hE r).ennreal_ofReal.mul hF
  set Q : J → d.Collection → ℝ≥0∞ := fun j γ =>
    ∫⁻ g in {g | LeastFail j g}, ENNReal.ofReal (d.rate E r γ g) * F (γ, g) ∂H with hQ
  have hQm : ∀ j, Measurable (Q j) := fun j => (hint j).lintegral_prod_right'
  have hR : (fun γ => ∫⁻ g, ENNReal.ofReal (d.rate E r γ g) * F (γ, g) ∂H) =
      fun γ => ∑ j, Q j γ := funext fun γ => lintegral_history _
  rw [hR, hπ _ (Finset.measurable_sum _ fun j _ => measurable_slotEval hF j),
    hπ _ (Finset.measurable_sum _ fun j _ => hQm j)]
  simp only [Finset.mul_sum]
  have hL : ∀ j, Measurable fun γ => ρ γ * slotEval F j γ :=
    fun j => hρm.mul (measurable_slotEval hF j)
  have hRm : ∀ j, Measurable fun γ => ρ γ * Q j γ := fun j => hρm.mul (hQm j)
  rw [lintegral_finsetSum _ fun j _ => hL j, lintegral_finsetSum _ fun j _ => hRm j]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine lintegral_eq_of_lmarginal_eq {j} (hL j) (hRm j) ?_
  rw [lmarginal_singleton, lmarginal_singleton]
  funext γ
  have hup : Measurable fun x : Unit ⊕ d.Word => Function.update γ j x :=
    measurable_update γ
  have hsplit : ∀ G : d.Collection → ℝ≥0∞, Measurable G →
      ∫⁻ x, G (Function.update γ j x) ∂ν j = G (Function.update γ j (Sum.inl ())) +
        ∫⁻ g in {g | LeastFail j g}, G (Function.update γ j (Sum.inr g)) ∂H := by
    intro G hG
    have hc : Measurable fun x : Unit ⊕ d.Word => G (Function.update γ j x) := hG.comp hup
    simp only [hν]
    rw [lintegral_add_measure, lintegral_dirac' _ hc, lintegral_map hc measurable_inr]
  rw [hsplit _ (hL j), hsplit _ (hRm j)]
  set γ₀ := Function.update γ j (Sum.inl ()) with hγ₀
  have hempty : γ₀ j = Sum.inl () := Function.update_self ..
  have hfull : ∀ g : d.Word,
      Function.update γ j (Sum.inr g) = Function.update γ₀ j (Sum.inr g) :=
    fun g => (Function.update_idem ..).symm
  have hzero : slotEval F j γ₀ = 0 := by
    unfold slotEval
    rw [hempty]
    rfl
  have hterm : ∀ g : d.Word,
      slotEval F j (Function.update γ j (Sum.inr g)) = F (γ₀, g) := by
    intro g
    have he : Collection.erase (Function.update γ j (Sum.inr g)) j = γ₀ :=
      Function.update_idem ..
    unfold slotEval
    rw [he, Function.update_self]
    rfl
  have hblocked : ∀ h : d.Word, Q j (Function.update γ j (Sum.inr h)) = 0 := by
    intro h
    refine lintegral_eq_zero_of_ae_eq_zero
      ((ae_restrict_mem (measurableSet_leastFail j)).mono fun g hg => ?_)
    have hn : d.rate E r (Function.update γ j (Sum.inr h)) g = 0 := by
      by_contra ha
      have := slot_empty_of_rate_ne_zero hg ha
      rw [Function.update_self] at this
      exact nomatch this
    simp [hn]
  simp only [hzero, mul_zero, zero_add, hterm, hblocked, lintegral_zero, add_zero]
  have hsec : Measurable fun g : d.Word => ENNReal.ofReal (d.rate E r γ₀ g) * F (γ₀, g) :=
    (hint j).comp measurable_prodMk_left
  rw [hQ]
  simp only
  rw [← lintegral_const_mul _ hsec]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae ae_isHistory,
    ae_restrict_mem (measurableSet_leastFail j)] with g hg hj
  have hw : ρ (Function.update γ j (Sum.inr g)) =
      ρ γ₀ * ENNReal.ofReal (d.rate E r γ₀ g) := by
    simp only [hρ]
    rw [hfull, weight_insert hempty hg hj, mul_div_right_comm,
      ENNReal.ofReal_mul (div_nonneg (weight_nonneg E r γ₀) (Z_nonneg E r))]
  rw [hw, mul_assoc]

end SigmaModel.HistBalance

namespace SigmaModel

open SigmaModel.HistBalance

theorem HistoryInsertionBalance.proof : HistoryInsertionBalance.Stmt := by
  intro n _ C P c₀ cPath _ _ _ R _ _ X Y J _ _ _ _ _ _ d hP hS E hE r _ F hF
  refine Eq.trans (lintegral_congr fun γ => Finset.sum_congr rfl fun j _ => ?_)
    (lintegral_balance (regular_of_rules hP hS) hE r hF)
  unfold slotEval
  cases γ j <;> rfl

end SigmaModel
