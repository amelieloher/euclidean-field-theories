module

public import YMFlow.M1.Proofs.Pointwise.Glue3

@[expose] public section

open scoped Matrix.Norms.Frobenius ContDiff ENNReal

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ} {R : Type} [DecidableEq R] [Fintype (Link R)]

omit [Fintype (Link R)] in
theorem supDeriv_empty {F : Field R (SU N) → ℝ} (hF : F 1 = 0) (hd : DependsOn F ((∅ : Finset (Link R)) : Set (Link R)))
    (l : ℕ) : supDeriv F ∅ l = 0 := by
  unfold supDeriv
  refine ENNReal.iSup_eq_zero.2 fun U => ?_
  have h : chart F ∅ U = fun _ => 0 := by
    funext a
    unfold chart
    rw [← hF]
    exact hd _ _ fun e he => absurd he (by simp)
  have : derivX F ∅ U l = 0 := by
    unfold derivX
    rw [h]
    by_cases hl : l = 0
    · subst hl
      ext x
      simp
    · rw [iteratedFDeriv_const_of_ne hl]
      rfl
  rw [this]
  exact ENNReal.coe_eq_zero.2 (NNReal.eq ContinuousMultilinearMap.opNorm_zero)

section Conv

variable {I : Type} {X : I → Finset (Link R)} {F : I → Field R (SU N) → ℝ}

omit [Fintype (Link R)] in
theorem supDeriv_ne_top (dep : ∀ i, DependsOn (F i) (X i : Set (Link R))) (flat : ∀ i, F i 1 = 0)
    {Cr2 : ℝ}
    (hrow2 : ∀ e, ∀ j ≤ 6, ∑' i, (if e ∈ X i then supDeriv (F i) (X i) j else 0) ≤
      ENNReal.ofReal Cr2) (i : I) {l : ℕ} (hl : l ≤ 6) : supDeriv (F i) (X i) l ≠ ⊤ := by
  by_cases hX : X i = ∅
  · rw [hX]
    refine ne_of_eq_of_ne (supDeriv_empty (flat i) ?_ l) ENNReal.zero_ne_top
    rw [← hX]; exact dep i
  · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 hX
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal Cr2) ENNReal.ofReal_ne_top ?_
    refine le_trans ?_ (hrow2 e l hl)
    calc supDeriv (F i) (X i) l = (if e ∈ X i then supDeriv (F i) (X i) l else 0) := by simp [he]
      _ ≤ _ := ENNReal.le_tsum (f := fun i => if e ∈ X i then supDeriv (F i) (X i) l else 0) i

theorem real_tsum_bound {f : I → ℝ≥0∞} (hfin : ∀ i, f i ≠ ⊤) {C : ℝ} (hC : 0 ≤ C)
    (h : ∑' i, f i ≤ ENNReal.ofReal C) :
    Summable (fun i => (f i).toReal) ∧ ∑' i, (f i).toReal ≤ C := by
  have hne : ∑' i, f i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  refine ⟨ENNReal.summable_toReal hne, ?_⟩
  rw [← ENNReal.tsum_toReal_eq hfin]
  exact ENNReal.toReal_le_of_le_ofReal hC h

omit [Fintype (Link R)] in
theorem ite_toReal (p : Prop) [Decidable p] (a : ℝ≥0∞) :
    (if p then a else 0).toReal = if p then a.toReal else 0 := by
  split_ifs <;> simp

omit [Fintype (Link R)] in
/-- The clause of the rows statement for `j ∈ {1,2}`, from the combined clause. -/
theorem clause_one (w : I → ℝ) (hw : ∀ i, 1 ≤ w i) {Cr1 : ℝ} (e : Link R)
    (hrow1 : ∑' i, (if e ∈ X i then ENNReal.ofReal (w i) *
      (supDeriv (F i) (X i) 1 + supDeriv (F i) (X i) 2) else 0) ≤ ENNReal.ofReal Cr1) {l : ℕ}
    (hl : l = 1 ∨ l = 2) :
    ∑' i, (if e ∈ X i then supDeriv (F i) (X i) l else 0) ≤ ENNReal.ofReal Cr1 := by
  refine le_trans (ENNReal.tsum_le_tsum fun i => ?_) hrow1
  split_ifs
  · have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (w i) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hw i)
    have h2 : supDeriv (F i) (X i) l ≤ supDeriv (F i) (X i) 1 + supDeriv (F i) (X i) 2 := by
      rcases hl with rfl | rfl
      · exact le_self_add
      · exact le_add_self
    calc supDeriv (F i) (X i) l ≤ supDeriv (F i) (X i) 1 + supDeriv (F i) (X i) 2 := h2
      _ = 1 * (supDeriv (F i) (X i) 1 + supDeriv (F i) (X i) 2) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_left h1 _
  · exact le_rfl

/-- Real row data from the rows statement. -/
noncomputable def ofRows (dep : ∀ i, DependsOn (F i) (X i : Set (Link R)))
    (ck : ∀ i U, ContDiffAt ℝ ((6 : ℕ) : WithTop ℕ∞) (chart (F i) (X i) U) 0)
    (flat : ∀ i, F i 1 = 0) (w : I → ℝ) (hw : ∀ i, 1 ≤ w i) {Cr1 Cr2 : ℝ} (h1 : 0 ≤ Cr1)
    (h2 : 0 ≤ Cr2)
    (hrow1 : ∀ e, ∑' i, (if e ∈ X i then ENNReal.ofReal (w i) *
      (supDeriv (F i) (X i) 1 + supDeriv (F i) (X i) 2) else 0) ≤ ENNReal.ofReal Cr1)
    (hrow2 : ∀ e, ∀ j ≤ 6, ∑' i, (if e ∈ X i then supDeriv (F i) (X i) j else 0) ≤
      ENNReal.ofReal Cr2) : RowData R N I where
  X := X
  F := F
  sd := fun i l => (supDeriv (F i) (X i) l).toReal
  B := fun l => if l = 1 ∨ l = 2 then Cr1 else Cr2
  B_nonneg := fun l => by
    split_ifs
    · exact h1
    · exact h2
  dep := dep
  ck := ck
  sd_nonneg := fun i l => ENNReal.toReal_nonneg
  sd_bound := fun i U l hl => by
    have hne := supDeriv_ne_top dep flat hrow2 i hl
    have h := ENNReal.toReal_mono hne (le_iSup (fun U => (‖derivX (F i) (X i) U l‖₊ : ℝ≥0∞)) U)
    have h' : ‖derivX (F i) (X i) U l‖ ≤ (supDeriv (F i) (X i) l).toReal := by simpa using h
    exact h'
  sd_empty := fun i l hX => by
    rw [hX]
    show (supDeriv (F i) ∅ l).toReal = 0
    have : DependsOn (F i) ((∅ : Finset (Link R)) : Set (Link R)) := by rw [← hX]; exact dep i
    rw [supDeriv_empty (flat i) this l]; rfl
  sum_le := fun e l hl => by
    have hfin : ∀ i, (if e ∈ X i then supDeriv (F i) (X i) l else 0) ≠ ⊤ := fun i => by
      split_ifs
      · exact supDeriv_ne_top dep flat hrow2 i hl
      · exact ENNReal.zero_ne_top
    by_cases hc : l = 1 ∨ l = 2
    · have := real_tsum_bound hfin h1 (clause_one w hw e (hrow1 e) hc)
      simp only [hc, if_true]
      simpa only [ite_toReal] using this
    · have := real_tsum_bound hfin h2 (hrow2 e l hl)
      simp only [hc, if_false]
      simpa only [ite_toReal] using this

end Conv

end YMFlow.M1.Pointwise
