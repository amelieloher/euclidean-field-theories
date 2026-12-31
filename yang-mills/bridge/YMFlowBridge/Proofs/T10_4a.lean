import YMFlowBridge.Statements.Admissible

/-!
# Proof of T10.4(a)

The gas is a sum over the finite sets `b` of labels of the products `∏_{i ∈ b} K_i`, which vanish unless the inventories of
`b` cover the flagged sites. The bound `KBound` gives `‖K_i‖ ≤ β_i` with `∑_{i ∋ x} β_i ≤ w` at each site `x`; hence the
gas is at most `exp (#flags · w)`, and `w` is OpenAI's `forcedAllowance`.
-/

namespace Bridge.T10_4a

open YM YM.RG Lattice Wilson

section Abstract

variable {s : Side} {G : Gauge}

/-- On the labels whose inventory lies in the flags, the sum of the bounds is at most `#flags · w`. -/
theorem sum_le_card_mul {A : Activities G s} {p : BudgetPoint} {w : ℝ} {β : ℕ → ℝ}
    (hβ : ∀ i, 0 ≤ β i)
    (hsum : ∀ x : Site s, SumBudget (fun i => if x ∈ (A.forced i).support then p.mass (A.forced i).support (β i) else 0) w)
    (D : Support s) (T : Finset ℕ) (hT : ∀ i ∈ T, (A.forced i).inventory ⊆ D) :
    ∑ i ∈ T, β i ≤ D.card * w := by
  have h1 : ∀ i ∈ T, β i ≤ ∑ x ∈ D, (if x ∈ (A.forced i).support then β i else 0) := by
    intro i hi
    obtain ⟨x, hx⟩ := (A.forced i).inventory_ne
    have hxD : x ∈ D := hT i hi hx
    have hxs : x ∈ (A.forced i).support := (A.forced i).inventory_sup hx
    calc β i = (if x ∈ (A.forced i).support then β i else 0) := by rw [if_pos hxs]
      _ ≤ _ := Finset.single_le_sum (f := fun x => if x ∈ (A.forced i).support then β i else 0)
          (fun y _ => by split_ifs <;> simp [hβ i]) hxD
  have h2 : ∀ x : Site s, ∑ i ∈ T, (if x ∈ (A.forced i).support then β i else 0) ≤ w := by
    intro x
    refine le_trans ?_ ((hsum x).2.1.sum_le_tsum T (fun i _ => (hsum x).1 i) |>.trans (hsum x).2.2)
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact p.loMass _ _ (hβ i)
    · exact le_rfl
  calc ∑ i ∈ T, β i ≤ ∑ i ∈ T, ∑ x ∈ D, (if x ∈ (A.forced i).support then β i else 0) :=
        Finset.sum_le_sum h1
    _ = ∑ x ∈ D, ∑ i ∈ T, (if x ∈ (A.forced i).support then β i else 0) := Finset.sum_comm
    _ ≤ ∑ _x ∈ D, w := Finset.sum_le_sum fun x _ => h2 x
    _ = D.card * w := by simp

/-- A term of the gas series is bounded by the product of the bounds over the labels whose inventory lies in the flags. -/
theorem occ_le {A : Activities G s} {p : BudgetPoint} {β : ℕ → ℝ} (hβ : ∀ i, 0 ≤ β i)
    (hK : ∀ i U, ‖A.K i U‖ ≤ β i) (U : Config G s) (T : Finset ℕ) (b : Finset ℕ) (hb : b ⊆ T) :
    A.gasOccurrence p b U ≤
      if b ⊆ T.filter (fun i => (A.forced i).inventory ⊆ flags p.threshold U) then ∏ i ∈ b, β i else 0 := by
  classical
  unfold Activities.gasOccurrence
  by_cases hadm : A.admissible p U b
  · have hsub : b ⊆ T.filter (fun i => (A.forced i).inventory ⊆ flags p.threshold U) := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨hb hi, ?_⟩
      rw [← hadm.2]
      exact Finset.subset_biUnion_of_mem (fun i => (A.forced i).inventory) hi
    rw [if_pos hadm, if_pos hsub]
    calc ∏ i ∈ b, A.K i U ≤ ‖∏ i ∈ b, A.K i U‖ := Real.le_norm_self _
      _ = ∏ i ∈ b, ‖A.K i U‖ := norm_prod _ _
      _ ≤ ∏ i ∈ b, β i := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => hK i U
  · rw [if_neg hadm]
    split_ifs
    · exact Finset.prod_nonneg fun i _ => hβ i
    · exact le_rfl

/-- The finite partial sums of the gas series. -/
theorem partial_le {A : Activities G s} {p : BudgetPoint} {w : ℝ} {β : ℕ → ℝ} (hβ : ∀ i, 0 ≤ β i)
    (hK : ∀ i U, ‖A.K i U‖ ≤ β i)
    (hsum : ∀ x : Site s, SumBudget (fun i => if x ∈ (A.forced i).support then p.mass (A.forced i).support (β i) else 0) w)
    (U : Config G s) (S : Finset (Finset ℕ)) :
    ∑ b ∈ S, A.gasOccurrence p b U ≤ Real.exp ((flags p.threshold U).card * w) := by
  classical
  set T : Finset ℕ := S.sup id with hTdef
  set T' : Finset ℕ := T.filter (fun i => (A.forced i).inventory ⊆ flags p.threshold U) with hT'
  have hbT : ∀ b ∈ S, b ⊆ T := fun b hb => Finset.le_sup (f := id) hb
  have h1 : ∑ b ∈ S, A.gasOccurrence p b U ≤ ∑ b ∈ S, (if b ⊆ T' then ∏ i ∈ b, β i else 0) :=
    Finset.sum_le_sum fun b hb => occ_le hβ hK U T b (hbT b hb)
  have h2 : ∑ b ∈ S, (if b ⊆ T' then ∏ i ∈ b, β i else 0) ≤ ∑ b ∈ T'.powerset, ∏ i ∈ b, β i := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun b _ _ => Finset.prod_nonneg fun i _ => hβ i
    intro b hb
    exact Finset.mem_powerset.mpr (Finset.mem_filter.mp hb).2
  have h3 : ∑ b ∈ T'.powerset, ∏ i ∈ b, β i = ∏ i ∈ T', (1 + β i) := (Finset.prod_one_add _).symm
  have h4 : ∏ i ∈ T', (1 + β i) ≤ Real.exp (∑ i ∈ T', β i) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun i _ => by linarith [hβ i]) fun i _ => ?_
    linarith [Real.add_one_le_exp (β i)]
  have h5 : ∑ i ∈ T', β i ≤ (flags p.threshold U).card * w :=
    sum_le_card_mul hβ hsum _ T' fun i hi => (Finset.mem_filter.mp hi).2
  exact h1.trans (h2.trans (h3.le.trans (h4.trans (Real.exp_le_exp.mpr h5))))

/-- The gas is at most `exp (#flags · w)`. -/
theorem gas_le {A : Activities G s} {p : BudgetPoint} {δ w : ℝ} (H : A.Valid p δ w) (U : Config G s) :
    A.gas p U ≤ Real.exp ((flags p.threshold U).card * w) := by
  obtain ⟨β, hβ, hsum⟩ := H.boundK
  exact ((Activities.gasSeries H).summable U).tsum_le_of_sum_le
    (partial_le (fun i => (hβ i).1) (fun i U => (hβ i).2 U) hsum U)

end Abstract

/-- OpenAI's forced allowance is the number in the statement. -/
theorem forcedAllowance_eq {G : Gauge} (c : Calendar G) (m : ℕ) :
    c.forcedAllowance m = Real.exp (-Real.exp (Real.log (Real.log (c.hatBeta m)) ^ 2 / 5)) := by
  unfold Calendar.forcedAllowance Calendar.monitor
  rw [← Real.exp_mul]
  congr 2
  rw [one_div, ← div_eq_mul_inv]

theorem proof : ∀ (n : ℕ), T10_4a.Stmt n := fun n p _ b => by
  refine ⟨0, fun F _ nn v i u w hc U => ?_⟩
  have hv := hc.lives.valid.labels
  refine ⟨?_, ?_⟩
  · have h := hc.pos U
    unfold Rep.eval at h
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp h
  · rw [← forcedAllowance_eq]
    exact gas_le hv U

end Bridge.T10_4a
