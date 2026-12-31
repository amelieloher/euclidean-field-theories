module

public import SigmaModel.Proofs.Hist.JointLaw.Change

/-!
# `HistoryJointLaw`, the density of a run at its output (P2:L1823–1857)

For a complete run of the pending rule, the incoming weight of the initial state, the
densities of the attempts and the Jacobian are the density of the joint law at the output.
-/

@[expose] public section

namespace SigmaModel.HistoryJointLaw

open SigmaModel.Hist SigmaModel.Compact

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P : ℕ}

omit [DecidableEq X] [DecidableEq Y] in
lemma inWeight_nonneg (hd : RuleProperties d C P c₀ cPath) (r : State X Y n) :
    0 ≤ d.inWeight r := by
  classical
  unfold StepData.inWeight
  split_ifs
  · exact mul_nonneg (Real.exp_pos _).le
      (Finset.prod_nonneg fun z _ => ((hd.cutoff z).2.2 r).1)
  · exact le_rfl

omit [DecidableEq X] [DecidableEq Y] in
lemma attemptDensity_nonneg (hd : RuleProperties d C P c₀ cPath) (g : d.Word)
    (r : State X Y n) (i : Fin g.1.2.1.val) : 0 ≤ d.attemptDensity g r i := by
  rw [attemptDensity_eq]
  obtain ⟨-, -, -, -, -, -, -, hp, hf, -⟩ := hd.normalized (g.attempt i).1
  unfold density
  split
  · exact (hp _).1
  · exact hf _

omit [DecidableEq X] [DecidableEq Y] in
lemma jacobian_pos (hd : RuleProperties d C P c₀ cPath) (g : d.Word) (r : State X Y n) :
    0 < d.jacobian g r := by
  rw [jacobian_eq]
  exact Finset.prod_pos fun i _ => jacFactor_pos hd _ _

omit [DecidableEq X] [DecidableEq Y] in
lemma localWeight_nonneg (hd : RuleProperties d C P c₀ cPath) (g : d.Word)
    (r : State X Y n) : 0 ≤ d.localWeight g r := by
  classical
  unfold StepData.localWeight
  refine mul_nonneg (mul_nonneg (jacobian_pos hd g r).le
    (Finset.prod_nonneg fun i _ => ?_))
    (Finset.prod_nonneg fun z _ => ((hd.cutoff z).2.2 _).1)
  split
  · exact zero_le_one
  · exact attemptDensity_nonneg hd g r i

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- A product over the histories of a collection is a product over its slots. -/
lemma prod_memberList {B : Type} [DecidableEq B] {block : X → B} {obsBlock : Y → B}
    {rules : J → MoveRule X Y B block obsBlock n} {budget : ℕ}
    (γ : Collection rules budget) (f : Word rules (budget := budget) → ℝ) :
    ((memberList γ).map f).prod = ∏ j, Sum.elim (fun _ => 1) f (γ j) := by
  classical
  have h : ∀ L : List J, ((L.filterMap fun j => (γ j).getRight?).map f).prod =
      (L.map fun j => Sum.elim (fun _ => 1) f (γ j)).prod := by
    intro L
    induction L with
    | nil => rfl
    | cons a L ih =>
      rcases ha : γ a with u | w
      · simp [ha, ih]
      · simp [ha, ih]
  unfold memberList
  rw [h, ← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
  rcases ha : γ j with u | w
  · rfl
  · exact absurd (by simp [members, ha]) hj

variable {o : Out J d.budget}
  {x : (↥(Finset.univ : Finset J) → ℝ) × Marks d.rules ((Finset.univ, o) : Shape J d.budget)}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma collection_fullWord (j : J) :
    (fullWord d o x).collection j =
      if region d o j = ∅ then Sum.inl () else Sum.inr (part o x j) :=
  (congrFun (collection_eq d.rules o x) j).trans (slot_readAt d.rules _ _ _)

omit [DecidableEq X] [DecidableEq Y] in
omit [NeZero R] in
/-- The restriction to an empty region has weight one. -/
lemma localWeight_part_empty (j : J) (h : region d o j = ∅) (r : State X Y n) :
    d.localWeight (part o x j) r = 1 := by
  classical
  have h0 : (part o x j).1.2.1.val = 0 := by
    change (pos ((Finset.univ, o) : Shape J d.budget) (region d o j)).length = 0
    rw [h]
    simp [pos]
  have : IsEmpty (Fin (part o x j).1.2.1.val) := by
    rw [h0]
    infer_instance
  have hm : (part o x j).moving = ∅ := by
    simp [Word.moving, Shape.failures, Finset.univ_eq_empty]
  have hc : d.cutoffsFor (part o x j) = ∅ := by
    simp [StepData.cutoffsFor, hm]
  unfold StepData.localWeight StepData.jacobian
  rw [hc, Finset.prod_empty, Finset.prod_of_isEmpty, Finset.prod_of_isEmpty, one_mul, one_mul]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma prod_localWeight_fullWord (r : State X Y n) :
    ((memberList (fullWord d o x).collection).map fun h => d.localWeight h r).prod =
      ∏ j, d.localWeight (part o x j) r := by
  rw [prod_memberList]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [collection_fullWord]
  split
  · rename_i h
    exact (localWeight_part_empty j h r).symm
  · rfl

/-- The Jacobian, the densities and the cutoffs of a run, factorised over its histories. -/
lemma run_factor (hd : RuleProperties d C P c₀ cPath) (hx : FullRun d o x)
    (r : State X Y n) :
    d.jacobian (fullWord d o x) r * (∏ i, d.attemptDensity (fullWord d o x) r i) *
        (∏ z, d.cutoff z ((fullWord d o x).undo r)) =
      (∏ l, (d.rules l).pass r) * (∏ j, d.localWeight (part o x j) r) *
        ∏ z ∈ Finset.univ \ d.cutoffsFor (fullWord d o x), d.cutoff z r := by
  classical
  have hLW : ∏ j, d.localWeight (part o x j) r =
      (∏ j, d.jacobian (part o x j) r) *
      (∏ j, ∏ i : Fin (part o x j).1.2.1.val,
        if d.last (part o x j) i then 1 else d.attemptDensity (part o x j) r i) *
      ∏ j, ∏ z ∈ d.cutoffsFor (part o x j), d.cutoff z ((part o x j).undo r) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rfl
  rw [jacobian_factor hd hx r, density_factor hd hx r, cutoff_factor hd hx r, hLW]
  ring

omit [DecidableEq X] [DecidableEq Y] in
/-- A run of positive density from an admissible state ends in the output domain. -/
lemma mem_output_of_run (hd : RuleProperties d C P c₀ cPath) (hx : FullRun d o x)
    (r : State X Y n) (hw : d.inWeight ((fullWord d o x).undo r) ≠ 0)
    (hD : (∏ i, d.attemptDensity (fullWord d o x) r i) ≠ 0) : r ∈ d.output := by
  classical
  have hrun : runState ((fullWord d o x).undo r) (fullWord d o x).attempts = r := by
    rw [word_undo]
    exact runState_undoList d _ r
  have hin : (fullWord d o x).undo r ∈ d.inputSupport :=
    subset_closure (lt_of_le_of_ne (inWeight_nonneg hd _) (Ne.symm hw))
  have hsup : SupportedWord ((fullWord d o x).undo r) (fullWord d o x).attempts := by
    intro k
    have hk : k.val < o.1.val := k.isLt.trans_eq List.length_ofFn
    have hget : (fullWord d o x).attempts[k] = (fullWord d o x).attempt ⟨k.val, hk⟩ :=
      List.getElem_ofFn _
    have hpre : runState ((fullWord d o x).undo r) ((fullWord d o x).attempts.take k.val) =
        d.preTest (fullWord d o x) r k.val := by
      rw [runState_take, hrun, preTest_eq]
    have hpos : 0 < d.attemptDensity (fullWord d o x) r ⟨k.val, hk⟩ :=
      lt_of_le_of_ne (attemptDensity_nonneg hd _ _ _)
        (Ne.symm (Finset.prod_ne_zero_iff.mp hD _ (Finset.mem_univ _)))
    rw [hget, hpre]
    rw [attemptDensity_eq] at hpos
    unfold Supported
    unfold density at hpos
    split
    · trivial
    · rename_i mark hm
      rw [hm] at hpos
      exact subset_closure hpos
  have hr : r ∈ d.running := by
    have h := (hd.runCount _ hin _ hsup).1 _ le_rfl
    rwa [List.take_length, hrun] at h
  refine hd.passOutput r hr fun l => ?_
  obtain ⟨-, -, -, -, -, -, -, hp, -⟩ := hd.normalized l
  refine lt_of_le_of_ne (hp r).1 (Ne.symm ?_)
  rw [density_factor hd hx r] at hD
  exact Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hD) l (Finset.mem_univ l)

open Classical in
omit [DecidableEq X] [DecidableEq Y] in
/-- The density of a run at its output is the density of the joint law (P2:L1847–1857). -/
lemma run_density (hd : RuleProperties d C P c₀ cPath) (hx : FullRun d o x)
    (hI : ∀ r, Collection.undo (fullWord d o x).collection
      (runState r (fullWord d o x).attempts) = r)
    (hS : ∀ r ∈ d.chart, ∀ γ : d.Collection, Collection.Valid d.cap γ →
      (∀ g ∈ memberList γ, r ∈ d.closedSupport g) → Collection.undo γ r ∈ d.chart)
    (r : State X Y n) :
    d.jacobian (fullWord d o x) r * d.inWeight ((fullWord d o x).undo r) *
        (∏ i, d.attemptDensity (fullWord d o x) r i) *
        (if Collection.Valid d.cap (fullWord d o x).collection then 1 else 0) =
      if r ∈ d.output then
        Real.exp (-d.b * d.energy r) * d.weight ∅ r (fullWord d o x).collection *
          ∏ l, (d.rules l).pass r
      else 0 := by
  by_cases hr : r ∈ d.output
  swap
  · rw [ite_eq_right hr]
    by_cases hw : d.inWeight ((fullWord d o x).undo r) = 0
    · rw [hw, mul_zero, zero_mul, zero_mul]
    by_cases hD : (∏ i, d.attemptDensity (fullWord d o x) r i) = 0
    · rw [hD, mul_zero, zero_mul]
    exact absurd (mem_output_of_run hd hx r hw hD) hr
  rw [ite_eq_left hr]
  have hundo : Collection.undo (fullWord d o x).collection r = (fullWord d o x).undo r := by
    have h := hI ((fullWord d o x).undo r)
    rwa [word_undo, runState_undoList, ← word_undo] at h
  have hkey := run_factor hd hx r
  rw [Finset.prod_eq_one (s := Finset.univ \ d.cutoffsFor (fullWord d o x))
    (fun z _ => hd.outputCutoffs r hr z), mul_one] at hkey
  have hmem := prod_localWeight_fullWord (d := d) (o := o) (x := x) r
  have hchart : r ∈ d.chart := hd.domains.2.2.2.2.2 hr
  by_cases hV : Collection.Valid d.cap (fullWord d o x).collection
  swap
  · have ha : ¬ d.active ∅ r (fullWord d o x).collection := fun h => hV h.2.1
    unfold StepData.weight
    rw [ite_eq_right hV, ite_eq_right ha]
    ring
  rw [ite_eq_left hV, mul_one]
  by_cases hpos : ∀ g ∈ memberList (fullWord d o x).collection, 0 < d.localWeight g r
  · have ha : d.active ∅ r (fullWord d o x).collection :=
      ⟨hchart, hV, fun g hg => ⟨id, hpos g hg⟩⟩
    have hwc : (fullWord d o x).undo r ∈ d.chart :=
      hundo ▸ hS r hchart _ hV fun g hg => subset_closure (hpos g hg)
    have he : Real.exp (-d.b * d.energy r) *
        Real.exp (d.exponent r (fullWord d o x).collection) =
        Real.exp (-d.b * d.energy ((fullWord d o x).undo r)) := by
      rw [← Real.exp_add, StepData.exponent, hundo]
      congr 1
      ring
    unfold StepData.weight StepData.inWeight
    rw [ite_eq_left ha, ite_eq_left hwc, hmem]
    calc d.jacobian (fullWord d o x) r *
          (Real.exp (-d.b * d.energy ((fullWord d o x).undo r)) *
            ∏ z, d.cutoff z ((fullWord d o x).undo r)) *
          (∏ i, d.attemptDensity (fullWord d o x) r i)
        = Real.exp (-d.b * d.energy ((fullWord d o x).undo r)) *
          (d.jacobian (fullWord d o x) r * (∏ i, d.attemptDensity (fullWord d o x) r i) *
            ∏ z, d.cutoff z ((fullWord d o x).undo r)) := by ring
      _ = _ := by
          rw [hkey, ← he]
          ring
  · have h0 : ∏ j, d.localWeight (part o x j) r = 0 := by
      rw [← hmem]
      push Not at hpos
      obtain ⟨g, hg, h⟩ := hpos
      exact List.prod_eq_zero (List.mem_map.mpr
        ⟨g, hg, le_antisymm h (localWeight_nonneg hd g r)⟩)
    have ha : ¬ d.active ∅ r (fullWord d o x).collection :=
      fun h => hpos fun g hg => (h.2.2 g hg).2
    unfold StepData.weight
    rw [ite_eq_right ha, mul_zero, zero_mul]
    rw [h0, mul_zero] at hkey
    unfold StepData.inWeight
    split_ifs
    · rw [show ∀ a e c D : ℝ, a * (e * c) * D = e * (a * D * c) from fun _ _ _ _ => by ring,
        hkey, mul_zero]
    · rw [mul_zero, zero_mul]

end

end SigmaModel.HistoryJointLaw
