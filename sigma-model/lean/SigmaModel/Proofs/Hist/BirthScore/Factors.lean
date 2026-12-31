module

public import SigmaModel.Proofs.Hist.BirthScore.Words
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# The local factor of a word

It is nonnegative, depends only on the spins in the sites of the word, and is a
measurable function of the word. Used by `HistoryBirthScore` (P2:L2110–2128).
-/

public section

open SigmaModel.Compact SigmaModel.Hist MeasureTheory

namespace SigmaModel.HistoryBirthScore

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath : ℝ} {P : ℕ}

omit [DecidableEq X] [DecidableEq Y] in
theorem localWeight_nonneg (h : RuleProperties d C P c₀ cPath) (g : d.Word)
    (r : State X Y n) : 0 ≤ d.localWeight g r := by
  unfold StepData.localWeight
  refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => ?_)
    (Finset.prod_nonneg fun i _ => ?_)) (Finset.prod_nonneg fun z _ => ((h.cutoff z).2.2 _).1)
  · split
    · exact zero_le_one
    · exact ((h.jacobian _ _).2.2 _).1.le
  · split
    · exact zero_le_one
    · unfold StepData.attemptDensity
      split
      · obtain ⟨-, -, -, -, -, -, -, h1, -⟩ := h.normalized (g.attempt i).1
        exact (h1 _).1
      · obtain ⟨-, -, -, -, -, -, -, -, h2, -⟩ := h.normalized (g.attempt i).1
        exact h2 _

omit [DecidableEq X] [DecidableEq Y] in
/-- The local factor only reads the sites of the word. -/
theorem localWeight_local (h : RuleProperties d C P c₀ cPath) {g : d.Word}
    (hg : g.IsHistory d.cap) (r s : State X Y n) (hrs : d.Agree g.sites r s) :
    d.localWeight g r = d.localWeight g s := by
  have hpre : ∀ k, d.Agree g.sites (d.preTest g r k) (d.preTest g s k) := fun k =>
    inv_agree h _ _ r s hrs
  have hpatch : ∀ j ∈ g.1.1, (d.rules j).patch ⊆ g.sites := fun j hj o ho =>
    Finset.mem_biUnion.mpr ⟨j, hj, ho⟩
  have hlabel : ∀ i, (g.attempt i).1 ∈ g.1.1 := fun i =>
    (attempt_facts hg.1 (List.mem_ofFn.mpr ⟨i, rfl⟩)).1
  have hloc : ∀ i k, (d.rules (g.attempt i).1).pass (d.preTest g r k) =
        (d.rules (g.attempt i).1).pass (d.preTest g s k) ∧
      ∀ mark, (d.rules (g.attempt i).1).fail (d.preTest g r k, mark) =
        (d.rules (g.attempt i).1).fail (d.preTest g s k, mark) := by
    intro i k
    obtain ⟨-, -, -, h4⟩ := h.locality (g.attempt i).1
    have := h4 (d.preTest g r k) (d.preTest g s k)
      (fun x hx => hpre k (Sum.inl x) (hpatch _ (hlabel i) hx))
      (fun y hy => hpre k (Sum.inr y) (hpatch _ (hlabel i) hy))
    exact ⟨this.1, this.2.1⟩
  unfold StepData.localWeight StepData.jacobian
  congr 1
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    split
    · rfl
    · exact h.jacLocal _ _ _ _ fun z hz => hpre _ z (hpatch _ (hlabel i) hz)
  · refine Finset.prod_congr rfl fun i _ => ?_
    split
    · rfl
    · unfold StepData.attemptDensity
      split
      · exact (hloc i _).1
      · exact (hloc i _).2 _
  · refine Finset.prod_congr rfl fun z hz => ?_
    refine h.cutoffLocal z _ _ fun w hw => ?_
    have hz' := (Finset.mem_filter.mp hz).2
    obtain ⟨o, ho⟩ := hz'
    rw [Finset.mem_inter] at ho
    obtain ⟨j, hj, hoj⟩ := Finset.mem_biUnion.mp ho.2
    have hsub := h.cutoffPatch z j ⟨o, Finset.mem_inter.mpr ⟨ho.1, hoj⟩⟩
    have hjg : j ∈ g.1.1 := by
      rw [hg.2.2.1]
      refine Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩
      unfold neighbours
      exact Finset.mem_insert_self _ _
    have hu : d.Agree g.sites (g.undo r) (g.undo s) := inv_agree h _ _ r s hrs
    exact hu w (hpatch j hjg (hsub hw))

/-! ### Measurability in the word -/

theorem measurable_sigma_of {ι β : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    [MeasurableSpace β] (f : Sigma α → β) (hf : ∀ i, Measurable fun x => f ⟨i, x⟩) :
    Measurable f := fun _ hs => MeasurableSpace.measurableSet_iInf.mpr fun i => hf i hs

theorem measurable_sum_prod {M S β : Type*} [MeasurableSpace M] [MeasurableSpace S]
    [MeasurableSpace β] (f : (Unit ⊕ M) × S → β) (h1 : Measurable fun s => f (Sum.inl (), s))
    (h2 : Measurable fun p : M × S => f (Sum.inr p.1, p.2)) : Measurable f := by
  have h : Measurable (f ∘ (MeasurableEquiv.sumProdDistrib Unit M S).symm) := by
    refine measurable_fun_sum ?_ h2
    exact h1.comp measurable_snd
  have := h.comp (MeasurableEquiv.sumProdDistrib Unit M S).measurable
  simpa [Function.comp_def] using this

omit [DecidableEq X] [DecidableEq Y] in
/-- One inverse move is measurable jointly in its mark and the state. -/
theorem measurable_step (h : RuleProperties d C P c₀ cPath) (j : J) :
    Measurable fun p : (Unit ⊕ (d.rules j).Mark) × State X Y n =>
      (attemptMap (⟨j, p.1.getRight?⟩ : Attempt d.rules)).symm p.2 := by
  obtain ⟨-, -, -, -, -, h6, -⟩ := h.normalized j
  exact measurable_sum_prod _ measurable_id h6

omit [DecidableEq X] [DecidableEq Y] in
theorem measurable_inv_marks (h : RuleProperties d C P c₀ cPath) {k : ℕ} (label : Fin k → J)
    (L : List (Fin k)) (f : ((i : Fin k) → Unit ⊕ (d.rules (label i)).Mark) → State X Y n)
    (hf : Measurable f) :
    Measurable fun m => inv (L.map fun i => (⟨label i, (m i).getRight?⟩ : Attempt d.rules))
      (f m) := by
  induction L generalizing f with
  | nil => exact hf
  | cons i L ih =>
    exact ih _ ((measurable_step h (label i)).comp ((measurable_pi_apply i).prodMk hf))

open scoped Classical in
omit [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
/-- The local factor with its marks written as a sum type. -/
theorem localWeight_formula (w : d.Word) (r : State X Y n) :
    d.localWeight w r =
      (∏ i, (w.2.2 i).elim (fun _ => 1)
        (fun mk => d.invJac (w.1.2.2 i).1 mk (d.preTest w r (i.val + 1)))) *
      (∏ i, if d.last w i then 1 else
        (w.2.2 i).elim (fun _ => (d.rules (w.1.2.2 i).1).pass (d.preTest w r i.val))
          (fun mk => (d.rules (w.1.2.2 i).1).fail (d.preTest w r i.val, mk))) *
      ∏ z ∈ d.cutoffsFor w, d.cutoff z (w.undo r) := by
  classical
  unfold StepData.localWeight StepData.jacobian StepData.attemptDensity Hist.Word.attempt
  congr 1
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only
    generalize w.2.2 i = u
    cases u <;> rfl
  · refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only
    generalize w.2.2 i = u
    cases u <;> rfl

/-- The local factor is a measurable function of the word. -/
theorem measurable_localWeight (h : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (r : State X Y n) : Measurable fun g : d.Word => d.localWeight g r := by
  refine measurable_sigma_of _ fun s => ?_
  let label : Fin s.2.1.val → J := fun i => (s.2.2 i).1
  have key : ∀ F : ((i : Fin s.2.1.val) → Unit ⊕ (d.rules (label i)).Mark) → ℝ,
      Measurable F →
      (∀ p m, d.localWeight (⟨s, (p, m)⟩ : d.Word) r = F m) →
      Measurable fun x => d.localWeight (⟨s, x⟩ : d.Word) r := by
    intro F hF he
    have : (fun x => d.localWeight (⟨s, x⟩ : d.Word) r) = F ∘ Prod.snd :=
      funext fun x => he x.1 x.2
    rw [this]
    exact hF.comp measurable_snd
  let att : ((i : Fin s.2.1.val) → Unit ⊕ (d.rules (label i)).Mark) → Fin s.2.1.val →
      Attempt d.rules := fun m i => ⟨label i, (m i).getRight?⟩
  let pre : ((i : Fin s.2.1.val) → Unit ⊕ (d.rules (label i)).Mark) → ℕ → State X Y n :=
    fun m k => inv ((((List.finRange s.2.1.val).drop k).reverse).map (att m)) r
  have hpre : ∀ k, Measurable fun m => pre m k := fun k =>
    measurable_inv_marks h label _ (fun _ => r) measurable_const
  have hund : Measurable fun m => inv (((List.finRange s.2.1.val).reverse).map (att m)) r :=
    measurable_inv_marks h label _ (fun _ => r) measurable_const
  classical
  let fails : Finset J := s.2.2 |> fun w =>
    (Finset.univ.filter fun i => (w i).2 = true).image fun i => (w i).1
  let cuts : Finset (X ⊕ Y) := Finset.univ.filter fun z =>
    (d.cutoffPatch z ∩ fails.biUnion fun j => (d.rules j).moving).Nonempty
  refine key (fun m =>
    (∏ i, (m i).elim (fun _ => 1) (fun mk => d.invJac (label i) mk (pre m (i.val + 1)))) *
    (∏ i, if (∀ j, i < j → label j ≠ label i) then 1 else
      (m i).elim (fun _ => (d.rules (label i)).pass (pre m i.val))
        (fun mk => (d.rules (label i)).fail (pre m i.val, mk))) *
    ∏ z ∈ cuts, d.cutoff z (inv (((List.finRange s.2.1.val).reverse).map (att m)) r))
    ?_ ?_
  · refine (Measurable.mul (Finset.measurable_fun_prod _ fun i _ => ?_)
      (Finset.measurable_fun_prod _ fun i _ => ?_)).mul
      (Finset.measurable_fun_prod _ fun z _ => (h.cutoff z).1.comp hund)
    · refine (measurable_sum_prod (M := (d.rules (label i)).Mark) (S := State X Y n)
        (fun p => p.1.elim (fun _ => (1 : ℝ)) fun mk => d.invJac (label i) mk p.2)
        measurable_const (hs.jacMeasurable (label i))).comp
        ((measurable_pi_apply i).prodMk (hpre _))
    · split
      · exact measurable_const
      · obtain ⟨-, -, h3, h4, -⟩ := h.normalized (label i)
        refine (measurable_sum_prod (M := (d.rules (label i)).Mark) (S := State X Y n)
          (fun p => p.1.elim (fun _ => (d.rules (label i)).pass p.2)
            fun mk => (d.rules (label i)).fail (p.2, mk))
          h3 (h4.comp measurable_swap)).comp ((measurable_pi_apply i).prodMk (hpre _))
  · intro p m
    let w : d.Word := ⟨s, (p, m)⟩
    change d.localWeight w r = _
    have hatt : Hist.Word.attempts w = (List.finRange s.2.1.val).map (att m) :=
      List.ofFn_eq_map
    have hp : ∀ k, d.preTest w r k = pre m k := by
      intro k
      change inv (((Hist.Word.attempts w).drop k).reverse) r = _
      rw [hatt, ← List.map_drop, ← List.map_reverse]
    have hu : Hist.Word.undo w r =
        inv (((List.finRange s.2.1.val).reverse).map (att m)) r := by
      rw [undo_eq, hatt, ← List.map_reverse]
    rw [localWeight_formula]
    simp only [hp, hu]
    have hcuts : d.cutoffsFor w = cuts := by
      unfold StepData.cutoffsFor
      ext z
      simp only [cuts, Finset.mem_filter]
      rfl
    rw [hcuts]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl
      (Finset.prod_congr rfl fun i _ => ite_congr rfl (fun _ => rfl) fun _ => rfl)) rfl

end SigmaModel.HistoryBirthScore
