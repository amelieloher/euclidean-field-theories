module

public import SigmaModel.Defs.Hist.Prefix
public import SigmaModel.Proofs.Moves.EndCounts.Words

/-! # Weight along a supported prefix (P2:L1949–1963)

The completed moves contribute one full energy drop each. The last fractional
move contributes its quadratic drop and preserves the noise-cutoff product.
-/

@[expose] public section

namespace SigmaModel.HistoryPrefixPaths

open Compact Hist

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P : ℕ}

private theorem agree_outside_move (hr : RuleProperties d C P c₀ cPath)
    (a : Attempt d.rules) (r : State X Y n) (A : Finset (Site R R))
    (hA : Disjoint A (d.rules a.1).moving) : d.Agree A (attemptMap a r) r := by
  obtain ⟨j, m⟩ := a
  cases m with
  | none => exact fun _ _ => rfl
  | some mark =>
    intro z hz
    cases z with
    | inl x =>
      exact (hr.locality j).2.1 r mark x (fun hx => Finset.disjoint_left.mp hA hz hx)
    | inr y =>
      exact (hr.locality j).2.2.1 r mark y (fun hy => Finset.disjoint_left.mp hA hz hy)

private theorem completed_energy (hr : RuleProperties d C P c₀ cPath)
    {r : State X Y n} (hr₀ : r ∈ d.inputSupport) {w : List (Attempt d.rules)}
    (hw : SupportedWord r w) (hf : ∀ a ∈ w, a.2.isSome = true) :
    d.energy (runState r w) - d.energy r ≤ -c₀ * w.length := by
  have hchart k (hk : k ≤ w.length) : runState r (w.take k) ∈ d.chart :=
    hr.domains.2.2.2.2.1 ((hr.runCount r hr₀ w hw).1 k hk)
  have h k (hk : k ≤ w.length) :
      d.energy (runState r (w.take k)) - d.energy r ≤ -c₀ * k := by
    induction k with
    | zero => simp [runState]
    | succ k ih =>
      have hlt : k < w.length := hk
      let a := getElem w k hlt
      have hstep : d.energy (attemptMap a (runState r (w.take k))) -
          d.energy (runState r (w.take k)) ≤ -c₀ := by
        have hs : Supported a (runState r (w.take k)) := hw ⟨k, hlt⟩
        have ha := hf a (List.getElem_mem hlt)
        cases hm : a.2 with
        | none => simp [hm] at ha
        | some mark =>
          have hsup : (runState r (w.take k), mark) ∈ (d.rules a.1).support := by
            simpa only [Supported, hm] using hs
          simpa only [attemptMap, hm] using
            (hr.descent a.1 mark _ hsup (Or.inl (hchart k hlt.le))).2.2
      rw [← List.take_append_getElem hlt, MoveEndCounts.runState_append_singleton]
      push_cast
      linarith [ih hlt.le]
  simpa using h w.length le_rfl

/-- The completed drops and the quadratic path estimate bound the energy ratio. -/
theorem path_energy_ratio (hr : RuleProperties d C P c₀ cPath) (hp : d.hasPaths = true)
    {r : State X Y n} (hr₀ : r ∈ d.inputSupport) {w : List (Attempt d.rules)}
    (hw : SupportedWord r w) (hf : ∀ a ∈ w, a.2.isSome = true)
    {j : J} {mark : (d.rules j).Mark}
    (hm : (runState r w, mark) ∈ (d.rules j).support)
    {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    Real.exp (d.b * (d.energy ((d.rules j).path mark s (runState r w)) - d.energy r)) ≤
      Real.exp (C ^ 2 / (2 * cPath)) *
        Real.exp (-c₀ * d.b * w.length - cPath / 2 * d.b * s ^ 2) := by
  have hchart : runState r w ∈ d.chart :=
    hr.domains.2.2.2.2.1 (by simpa using (hr.runCount r hr₀ w hw).1 w.length le_rfl)
  have hb : 0 < d.b := zero_lt_one.trans_le hr.positive.2.1
  have hc : 0 < cPath := hr.positive.2.2.2
  have hsqrt : 0 < Real.sqrt d.b := Real.sqrt_pos.2 hb
  have hsq := Real.sq_sqrt hb.le
  have hyoung : d.b * (C / Real.sqrt d.b * s - cPath * s ^ 2) ≤
      C ^ 2 / (2 * cPath) - cPath / 2 * d.b * s ^ 2 := by
    have hrewrite : d.b * (C / Real.sqrt d.b * s) = C * (Real.sqrt d.b * s) := by
      calc
        d.b * (C / Real.sqrt d.b * s) = Real.sqrt d.b ^ 2 * (C / Real.sqrt d.b * s) :=
          congrArg (fun b => b * (C / Real.sqrt d.b * s)) hsq.symm
        _ = _ := by field_simp
    rw [mul_sub, hrewrite, le_sub_iff_add_le]
    have h := sq_nonneg (cPath * (Real.sqrt d.b * s) - C)
    field_simp
    nlinarith only [h, congrArg (fun x : ℝ => cPath ^ 2 * x * s ^ 2) hsq]
  have hdrop := mul_le_mul_of_nonneg_left (completed_energy hr hr₀ hw hf) hb.le
  have hfrac := mul_le_mul_of_nonneg_left ((hr.path hp j mark _ hm hchart).2.2 s hs hs₁).2.2
    hb.le
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  calc
    _ = d.b * (d.energy ((d.rules j).path mark s (runState r w)) -
          d.energy (runState r w)) + d.b * (d.energy (runState r w) - d.energy r) := by ring
    _ ≤ _ := by linarith only [hdrop, hfrac, hyoung]

private theorem completed_cutoff (hr : RuleProperties d C P c₀ cPath)
    {r : State X Y n} (hr₀ : r ∈ d.inputSupport) {w : List (Attempt d.rules)}
    (hw : SupportedWord r w) (y : Y) :
    d.cutoff (Sum.inr y) r ≤ d.cutoff (Sum.inr y) (runState r w) := by
  have hchart k (hk : k ≤ w.length) : runState r (w.take k) ∈ d.chart :=
    hr.domains.2.2.2.2.1 ((hr.runCount r hr₀ w hw).1 k hk)
  have h k (hk : k ≤ w.length) :
      d.cutoff (Sum.inr y) r ≤ d.cutoff (Sum.inr y) (runState r (w.take k)) := by
    induction k with
    | zero => simp [runState]
    | succ k ih =>
      have hlt : k < w.length := hk
      let a := getElem w k hlt
      have hstep : d.cutoff (Sum.inr y) (runState r (w.take k)) ≤
          d.cutoff (Sum.inr y) (attemptMap a (runState r (w.take k))) := by
        have hsup : Supported a (runState r (w.take k)) := hw ⟨k, hlt⟩
        cases hm : a.2 with
        | none => simp [attemptMap, hm]
        | some mark =>
          have ha : (runState r (w.take k), mark) ∈ (d.rules a.1).support := by
            simpa only [Supported, hm] using hsup
          simpa only [attemptMap, hm] using
            (hr.noiseMonotone a.1 mark _ ha (hchart k hlt.le)).1 y
      rw [← List.take_append_getElem hlt, MoveEndCounts.runState_append_singleton]
      exact (ih hlt.le).trans hstep
  simpa using h w.length le_rfl

private theorem completed_agree (hr : RuleProperties d C P c₀ cPath)
    (r : State X Y n) (w : List (Attempt d.rules)) (A : Finset (Site R R))
    (hA : ∀ a ∈ w, Disjoint A (d.rules a.1).moving) : d.Agree A (runState r w) r := by
  induction w generalizing r with
  | nil => exact fun _ _ => rfl
  | cons a w ih =>
    rw [MoveEndCounts.runState_cons]
    intro z hz
    exact (ih _ (fun b hb => hA b (List.mem_cons_of_mem _ hb)) z hz).trans
      (agree_outside_move hr a r A (hA a List.mem_cons_self) z hz)

private theorem path_agree (hr : RuleProperties d C P c₀ cPath) (hp : d.hasPaths = true)
    (r : State X Y n) (w : List (Attempt d.rules)) (A : Finset (Site R R))
    (hA : ∀ a ∈ w, Disjoint A (d.rules a.1).moving)
    (j : J) (mark : (d.rules j).Mark) (hAj : Disjoint A (d.rules j).moving)
    {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    d.Agree A ((d.rules j).path mark s (runState r w)) r := by
  intro z hz
  have hm : d.blockOf z ∉ (d.rules j).moving := fun h => Finset.disjoint_left.mp hAj hz h
  exact (hr.pathLocal hp j mark s hs hs₁ _ (d.blockOf z) hm z
    (Finset.mem_singleton_self _)).trans (completed_agree hr r w A hA z hz)

/-- The fine cutoff indices whose patches meet a completed or fractional move. -/
def pathCutoffs (d : StepData X Y (Site R R) J n) (labels : List J) : Finset X := by
  classical
  exact (labels.toFinset).biUnion fun j =>
    Finset.univ.filter fun x => (d.cutoffPatch (Sum.inl x) ∩ (d.rules j).moving).Nonempty

private theorem path_cutoff_card (hr : RuleProperties d C P c₀ cPath) (labels : List J) :
    ((pathCutoffs d labels).card : ℝ) ≤ C * labels.length := by
  classical
  let A (j : J) : Finset X :=
    Finset.univ.filter fun x => (d.cutoffPatch (Sum.inl x) ∩ (d.rules j).moving).Nonempty
  have hA j : ((A j).card : ℝ) ≤ C := by
    refine le_trans ?_ (hr.cutoffCount j)
    apply Nat.cast_le.mpr
    exact Finset.card_le_card_of_injOn (f := Sum.inl)
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
      Sum.inl_injective.injOn
  calc
    _ ≤ ∑ j ∈ labels.toFinset, ((A j).card : ℝ) := by
      have h := Finset.card_biUnion_le (s := labels.toFinset) (t := A)
      exact_mod_cast h
    _ ≤ ∑ _ ∈ labels.toFinset, C := Finset.sum_le_sum fun j _ => hA j
    _ ≤ C * labels.length := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (List.toFinset_card_le labels))
        (zero_le_one.trans hr.positive.1)

/-- The omission set uses exactly the affected fine cutoffs below one. -/
def pathOmissions (d : StepData X Y (Site R R) J n)
    (labels : List J) (q : State X Y n) : Finset X := by
  classical
  exact (pathCutoffs d labels).filter fun x => d.cutoff (Sum.inl x) q < 1

private theorem fine_cutoff_ratio (hr : RuleProperties d C P c₀ cPath) (hp : d.hasPaths = true)
    (r : State X Y n) (w : List (Attempt d.rules)) (j : J) (mark : (d.rules j).Mark)
    {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) (x : X) :
    (by
      classical
      let q := (d.rules j).path mark s (runState r w)
      let D := pathOmissions d (j :: w.map Sigma.fst) q
      exact d.cutoff (Sum.inl x) r ≤
        if x ∈ D then (if d.cutoff (Sum.inl x) q < 1 then 1 else 0)
        else d.cutoff (Sum.inl x) q) := by
  classical
  dsimp only
  let q := (d.rules j).path mark s (runState r w)
  let A := d.cutoffPatch (Sum.inl x)
  let labels := j :: w.map Sigma.fst
  change d.cutoff (Sum.inl x) r ≤
    if x ∈ pathOmissions d labels q then (if d.cutoff (Sum.inl x) q < 1 then 1 else 0)
    else d.cutoff (Sum.inl x) q
  by_cases hx : x ∈ pathCutoffs d labels
  · by_cases hx₁ : d.cutoff (Sum.inl x) q < 1
    · simpa only [pathOmissions, Finset.mem_filter, hx, hx₁, and_self, ite_true] using
        (hr.cutoff (Sum.inl x)).2.2 r |>.2
    · simp only [pathOmissions, Finset.mem_filter, hx, hx₁, and_false, ite_false]
      rw [le_antisymm ((hr.cutoff (Sum.inl x)).2.2 q).2 (le_of_not_gt hx₁)]
      exact ((hr.cutoff (Sum.inl x)).2.2 r).2
  · have hdis k (hk : k ∈ labels) : Disjoint A (d.rules k).moving := by
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
      intro h
      exact hx (Finset.mem_biUnion.mpr ⟨k, List.mem_toFinset.mpr hk,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
    have he := hr.cutoffLocal (Sum.inl x) q r
      (path_agree hr hp r w A
        (fun a ha => hdis a.1 (List.mem_cons_of_mem _ (List.mem_map_of_mem ha)))
        j mark (hdis j List.mem_cons_self) hs hs₁)
    simpa only [pathOmissions, Finset.mem_filter, hx, false_and, ite_false] using he.symm.le

/-- The endpoint weight used by the path marginal before projecting to fine spins. -/
def omissionWeight (d : StepData X Y (Site R R) J n)
    (D : Finset X) (q : State X Y n) : ℝ := by
  classical
  exact if q ∈ d.chart then
    Real.exp (-d.b * d.energy q) *
      (∏ x : X, if x ∈ D then (if d.cutoff (Sum.inl x) q < 1 then 1 else 0)
        else d.cutoff (Sum.inl x) q) *
      (∏ y : Y, d.cutoff (Sum.inr y) q)
    else 0

theorem omissionWeight_measurable (hr : RuleProperties d C P c₀ cPath) (D : Finset X) :
    Measurable (omissionWeight d D) := by
  classical
  unfold omissionWeight
  refine Measurable.ite hr.domains.1.measurableSet ?_ measurable_const
  refine ((measurable_const.mul hr.energy.1).exp.mul
    (Finset.measurable_prod _ fun x _ => ?_)).mul
    (Finset.measurable_prod _ fun y _ => (hr.cutoff (Sum.inr y)).1)
  by_cases hx : x ∈ D
  · simp only [hx, ite_true]
    exact Measurable.ite (measurableSet_lt (hr.cutoff (Sum.inl x)).1 measurable_const)
      measurable_const measurable_const
  · simpa only [hx, ite_false] using (hr.cutoff (Sum.inl x)).1

theorem path_omission_count (hr : RuleProperties d C P c₀ cPath) (labels : List J) :
    ((pathCutoffs d labels).powerset.card : ℝ) ≤ (2 : ℝ) ^ (C * labels.length) := by
  rw [Finset.card_powerset, Nat.cast_pow]
  exact_mod_cast Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (path_cutoff_card hr labels)

theorem inWeight_measurable (hr : RuleProperties d C P c₀ cPath) :
    Measurable d.inWeight := by
  unfold StepData.inWeight
  exact Measurable.ite hr.domains.1.measurableSet
    ((measurable_const.mul hr.energy.1).exp.mul
      (Finset.measurable_prod _ fun z _ => (hr.cutoff z).1)) measurable_const

theorem inWeight_nonneg (hr : RuleProperties d C P c₀ cPath) (r : State X Y n) :
    0 ≤ d.inWeight r := by
  unfold StepData.inWeight
  split_ifs
  · exact mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun z _ => ((hr.cutoff z).2.2 r).1)
  · exact le_rfl

/-- On supported prefixes the input weight is dominated by the corresponding omitted weight. -/
theorem path_weight_le (hr : RuleProperties d C P c₀ cPath) (hp : d.hasPaths = true)
    {r : State X Y n} (hr₀ : r ∈ d.inputSupport) {w : List (Attempt d.rules)}
    (hw : SupportedWord r w) (hf : ∀ a ∈ w, a.2.isSome = true)
    {j : J} {mark : (d.rules j).Mark}
    (hm : (runState r w, mark) ∈ (d.rules j).support)
    {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    let q := (d.rules j).path mark s (runState r w)
    let D := pathOmissions d (j :: w.map Sigma.fst) q
    d.inWeight r ≤ (Real.exp (C ^ 2 / (2 * cPath)) *
        Real.exp (-c₀ * d.b * w.length - cPath / 2 * d.b * s ^ 2)) *
      omissionWeight d D q := by
  classical
  let q := (d.rules j).path mark s (runState r w)
  let D := pathOmissions d (j :: w.map Sigma.fst) q
  let K := Real.exp (C ^ 2 / (2 * cPath)) *
    Real.exp (-c₀ * d.b * w.length - cPath / 2 * d.b * s ^ 2)
  let cut x := if x ∈ D then (if d.cutoff (Sum.inl x) q < 1 then (1 : ℝ) else 0)
    else d.cutoff (Sum.inl x) q
  have hcut x : d.cutoff (Sum.inl x) r ≤ cut x :=
    fine_cutoff_ratio hr hp r w j mark hs hs₁ x
  have hrchart := hr.domains.2.2.2.2.1 (hr.domains.2.2.2.1 hr₀)
  have hpre : runState r w ∈ d.chart :=
    hr.domains.2.2.2.2.1 (by simpa using (hr.runCount r hr₀ w hw).1 w.length le_rfl)
  have hq : q ∈ d.chart :=
    hr.domains.2.2.2.2.1 (hr.pathRunning hp r hr₀ w hw j mark hm s hs hs₁)
  have hnoise y : d.cutoff (Sum.inr y) r ≤ d.cutoff (Sum.inr y) q :=
    (completed_cutoff hr hr₀ hw y).trans
      ((hr.noiseMonotone j mark _ hm hpre).2 hp s hs hs₁ y)
  have hE : Real.exp (-d.b * d.energy r) ≤ K * Real.exp (-d.b * d.energy q) := by
    have h := path_energy_ratio hr hp hr₀ hw hf hm hs hs₁
    change Real.exp (d.b * (d.energy q - d.energy r)) ≤ K at h
    have h' := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-d.b * d.energy q))
    rw [← Real.exp_add, show d.b * (d.energy q - d.energy r) + -d.b * d.energy q =
      -d.b * d.energy r by ring] at h'
    exact h'
  change d.inWeight r ≤ K * omissionWeight d D q
  rw [StepData.inWeight, ite_eq_left hrchart, omissionWeight, ite_eq_left hq, Fintype.prod_sum_type]
  change Real.exp (-d.b * d.energy r) *
      ((∏ x : X, d.cutoff (Sum.inl x) r) * (∏ y : Y, d.cutoff (Sum.inr y) r)) ≤
    K * (Real.exp (-d.b * d.energy q) * (∏ x : X, cut x) * (∏ y : Y, d.cutoff (Sum.inr y) q))
  rw [← mul_assoc]
  calc
    _ ≤ ((K * Real.exp (-d.b * d.energy q)) * (∏ x : X, cut x)) *
        (∏ y : Y, d.cutoff (Sum.inr y) q) := ?_
    _ = _ := by ac_rfl
  exact mul_le_mul
    (mul_le_mul hE (Finset.prod_le_prod₀ (fun x _ => ((hr.cutoff (Sum.inl x)).2.2 r).1)
      (fun x _ => hcut x)) (Finset.prod_nonneg fun x _ => ((hr.cutoff (Sum.inl x)).2.2 r).1)
      (by dsimp [K]; positivity))
    (Finset.prod_le_prod₀ (fun y _ => ((hr.cutoff (Sum.inr y)).2.2 r).1) (fun y _ => hnoise y))
    (Finset.prod_nonneg fun y _ => ((hr.cutoff (Sum.inr y)).2.2 r).1)
    (mul_nonneg (by dsimp [K]; positivity)
      (Finset.prod_nonneg fun x _ => (((hr.cutoff (Sum.inl x)).2.2 r).1).trans (hcut x)))

end
end SigmaModel.HistoryPrefixPaths


