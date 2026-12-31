module

public import SigmaModel.Proofs.Hist.RunLaw.Reference

/-!
# The mass of the words of bounded length (for `HistoryRunLaw`, P2:L1823–1833)

One step of the recursion for the density of a word, and the total mass one of the words of
length at most `k` when no supported experiment needs more than `k` further attempts.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistoryRunLaw

variable {X Y B J : Type} [Fintype X] [Fintype Y] [DecidableEq B] [Fintype J] [LinearOrder J]
  {n : ℕ} {block : X → B} {obs : Y → B} {rules : J → MoveRule X Y B block obs n}

omit [Fintype X] [Fintype Y] [LinearOrder J] in
theorem wordInt_const_mul (k : ℝ≥0∞) (hk : k ≠ ∞) (m : ℕ) (G : List (Attempt rules) → ℝ≥0∞) :
    wordInt m (fun w => k * G w) = k * wordInt m G := by
  induction m generalizing G with
  | zero => rfl
  | succ m ih =>
    simp only [wordInt, Finset.mul_sum, mul_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih, ← lintegral_const_mul' k _ hk]
    exact congrArg₂ _ rfl (lintegral_congr fun mark => ih _)

omit [Fintype X] [Fintype Y] [LinearOrder J] in
theorem wordInt_zero (m : ℕ) : wordInt (rules := rules) m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [wordInt, ih, lintegral_zero, add_zero, Finset.sum_const_zero]

omit [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J] in
theorem stepDens_ne_top (b : Bool) (a : Attempt rules) (z : Config X n × Config Y n) :
    stepDens b a z ≠ ∞ := by
  unfold stepDens
  split_ifs
  · exact ENNReal.one_ne_top
  · exact ENNReal.zero_ne_top
  · exact ENNReal.ofReal_ne_top

omit [Fintype X] [Fintype Y] in
open Classical in
theorem wordInt_runW_succ (F : Finset (J × ℕ)) (p : J → ℝ) (A : Finset J) (c : J → ℕ)
    (z : Config X n × Config Y n) (m : ℕ) :
    wordInt (rules := rules) (m + 1) (runW F p A c z) =
      ∑ j : J, if Least p A j then
        stepDens (rules := rules) (decide ((j, c j + 1) ∈ F)) ⟨j, none⟩ z *
            wordInt (rules := rules) m
              (runW F p (A.erase j) (Function.update c j (c j + 1)) z) +
          ∫⁻ mark, stepDens (rules := rules) (decide ((j, c j + 1) ∈ F)) ⟨j, some mark⟩ z *
            wordInt (rules := rules) m
              (runW F p (A ∪ neighbours rules j) (Function.update c j (c j + 1))
                ((rules j).map mark z)) ∂(rules j).reference
      else 0 := by
  rw [wordInt]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : Least p A j
  · rw [ite_eq_left hj]
    simp only [runW, ite_eq_left hj]
    congr 1
    · exact wordInt_const_mul _ (stepDens_ne_top _ _ _) _ _
    · exact lintegral_congr fun mark => wordInt_const_mul _ (stepDens_ne_top _ _ _) _ _
  · rw [ite_eq_right hj]
    simp only [runW, ite_eq_right hj, wordInt_zero, lintegral_zero, add_zero]

omit [Fintype X] [Fintype Y] in
theorem measurable_wordInt_runW (hr : ∀ j, (rules j).Normalized) (F : Finset (J × ℕ))
    (p : J → ℝ) (m : ℕ) (A : Finset J) (c : J → ℕ) :
    Measurable fun z : Config X n × Config Y n => wordInt (rules := rules) m (runW F p A c z) := by
  classical
  induction m generalizing A c with
  | zero =>
    simp only [wordInt, runW]
    exact measurable_const
  | succ m ih =>
    simp only [wordInt_runW_succ]
    refine Finset.measurable_sum _ fun j _ => ?_
    by_cases hj : Least p A j
    swap
    · simp only [ite_eq_right hj]
      exact measurable_const
    simp only [ite_eq_left hj]
    have := (hr j).1
    refine ((measurable_stepDens_none hr _ j).mul (ih _ _)).add ?_
    refine Measurable.lintegral_prod_right'
      (f := fun q : (Config X n × Config Y n) × (rules j).Mark =>
        stepDens (rules := rules) (decide ((j, c j + 1) ∈ F)) ⟨j, some q.2⟩ q.1 *
          wordInt m (runW F p (A ∪ neighbours rules j) (Function.update c j (c j + 1))
            ((rules j).map q.2 q.1))) ?_
    exact ((measurable_stepDens_some hr _ j).comp measurable_swap).mul
      ((ih _ _).comp ((measurable_map_mark hr j).comp measurable_swap))

omit [Fintype X] [Fintype Y] [Fintype J] in
theorem exists_least (p : J → ℝ) {A : Finset J} (hA : A.Nonempty) : ∃ j, Least p A j := by
  obtain ⟨j, hj, hmin⟩ := A.exists_min_image (fun j => toLex (p j, j)) hA
  exact ⟨j, hj, fun k hk => Prod.Lex.le_iff.mp (hmin k hk)⟩

omit [Fintype X] [Fintype Y] [Fintype J] in
theorem least_unique {p : J → ℝ} {A : Finset J} {j k : J} (hj : Least p A j)
    (hk : Least p A k) : j = k := by
  have h₁ : toLex (p j, j) ≤ toLex (p k, k) := Prod.Lex.le_iff.mpr (hj.2 k hk.1)
  have h₂ : toLex (p k, k) ≤ toLex (p j, j) := Prod.Lex.le_iff.mpr (hk.2 j hj.1)
  exact congrArg (fun q => (ofLex q).2) (le_antisymm h₁ h₂)

/-- A word whose every attempt is at a pending label. -/
def Adm : Finset J → List (Attempt rules) → Prop
  | _, [] => True
  | A, a :: w => a.1 ∈ A ∧ Adm (step A a) w

omit [Fintype X] [Fintype Y] in
theorem adm_append (A : Finset J) (w : List (Attempt rules)) (a : Attempt rules) :
    Adm A (w ++ [a]) ↔ Adm A w ∧ a.1 ∈ w.foldl step A := by
  induction w generalizing A with
  | nil => simp [Adm]
  | cons b w ih => simp only [List.cons_append, Adm, ih, List.foldl_cons, and_assoc]

omit [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J] in
theorem supportedWord_snoc {z : Config X n × Config Y n} {w : List (Attempt rules)}
    {a : Attempt rules} (hw : SupportedWord z w) (ha : Supported a (runState z w)) :
    SupportedWord z (w ++ [a]) := by
  induction w generalizing z with
  | nil => exact supportedWord_cons.mpr ⟨ha, fun k => k.elim0⟩
  | cons b w ih =>
    obtain ⟨hb, hw⟩ := supportedWord_cons.mp hw
    exact supportedWord_cons.mpr ⟨hb, ih hw ha⟩

omit [Fintype X] [Fintype Y] in
/-- The mass of the words of length at most `k` is one, if every supported admissible word has
at most `N - |pending|` letters and `k` is the number of letters left below `N`. -/
theorem sum_wordInt_eq_one (hr : ∀ j, (rules j).Normalized) (F : Finset (J × ℕ)) (p : J → ℝ)
    (A₀ : Finset J) (z₀ : Config X n × Config Y n) (N : ℕ)
    (hN : ∀ w : List (Attempt rules), SupportedWord z₀ w → Adm A₀ w →
      w.length + (w.foldl step A₀).card ≤ N)
    (k : ℕ) (w : List (Attempt rules)) (hw : SupportedWord z₀ w) (ha : Adm A₀ w)
    (hk : w.length + k = N) (c : J → ℕ) :
    ∑ m ∈ Finset.range (k + 1),
      wordInt (rules := rules) m (runW F p (w.foldl step A₀) c (runState z₀ w)) = 1 := by
  classical
  induction k generalizing w c with
  | zero =>
    have h0 : w.foldl step A₀ = ∅ := by
      have := hN w hw ha
      exact Finset.card_eq_zero.mp (by omega)
    simp [h0, wordInt, runW]
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [wordInt_runW_succ]
    by_cases hA : (w.foldl step A₀) = ∅
    · have hL : ∀ j, ¬ Least p (w.foldl step A₀) j := fun j h => by
        have := h.1
        simp [hA] at this
      simp only [ite_eq_right (hL _), Finset.sum_const_zero, zero_add]
      simp [hA, wordInt, runW]
    obtain ⟨j, hj⟩ := exists_least p (Finset.nonempty_iff_ne_empty.mpr hA)
    have hsum : ∀ f : J → ℝ≥0∞,
        (∑ i, if Least p (w.foldl step A₀) i then f i else 0) = f j := by
      intro f
      rw [Finset.sum_eq_single j]
      · exact ite_eq_left hj
      · exact fun i _ hi => ite_eq_right fun h => hi (least_unique h hj)
      · exact fun h => absurd (Finset.mem_univ j) h
    have h0 : wordInt (rules := rules) 0
        (runW F p (w.foldl step A₀) c (runState z₀ w)) = 0 := by
      simp only [wordInt, runW, ite_eq_right hA]
    simp only [hsum, h0, add_zero]
    set A := w.foldl step A₀ with hAdef
    set z := runState z₀ w with hzdef
    set b := decide ((j, c j + 1) ∈ F) with hb
    set c' := Function.update c j (c j + 1) with hc'
    have next : ∀ a : Attempt rules, a.1 = j → Supported a z →
        ∑ m ∈ Finset.range (k + 1),
          wordInt (rules := rules) m (runW F p (step A a) c' (attemptMap a z)) = 1 := by
      intro a haj hsa
      have hlen : (w ++ [a]).length + k = N := by
        simp only [List.length_append, List.length_singleton]
        omega
      have h := ih (w ++ [a]) (supportedWord_snoc hw hsa)
        ((adm_append _ _ _).mpr ⟨ha, haj ▸ hj.1⟩) hlen c'
      simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil, runState,
        hAdef, hzdef] using h
    have hnone := next ⟨j, none⟩ rfl trivial
    have hmeas : ∀ m, Measurable fun mark : (rules j).Mark =>
        stepDens (rules := rules) b ⟨j, some mark⟩ z *
          wordInt (rules := rules) m
            (runW F p (A ∪ neighbours rules j) c' ((rules j).map mark z)) := by
      intro m
      exact ((measurable_stepDens_some hr b j).comp measurable_prodMk_right).mul
        ((measurable_wordInt_runW hr F p m _ _).comp
          ((measurable_map_mark hr j).comp measurable_prodMk_right))
    have hsome : ∀ mark : (rules j).Mark,
        ∑ m ∈ Finset.range (k + 1), stepDens (rules := rules) b ⟨j, some mark⟩ z *
          wordInt (rules := rules) m
            (runW F p (A ∪ neighbours rules j) c' ((rules j).map mark z)) =
        stepDens (rules := rules) b ⟨j, some mark⟩ z := by
      intro mark
      rw [← Finset.mul_sum]
      by_cases h : stepDens (rules := rules) b ⟨j, some mark⟩ z = 0
      · rw [h, zero_mul]
      rw [show (∑ m ∈ Finset.range (k + 1), wordInt (rules := rules) m
          (runW F p (A ∪ neighbours rules j) c' ((rules j).map mark z))) = 1
          from next ⟨j, some mark⟩ rfl (supported_of_stepDens h), mul_one]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      ← lintegral_finsetSum _ fun m _ => hmeas m]
    rw [show (∑ m ∈ Finset.range (k + 1),
        wordInt (rules := rules) m (runW F p (A.erase j) c' z)) = 1
        from hnone, mul_one, lintegral_congr hsome]
    cases hbv : b
    · simp only [stepDens, Bool.false_eq_true, ite_false]
      obtain ⟨hint, hsum1⟩ := (hr j).2.2.2.2.2.2.2.2.2 z
      rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun mark => (hr j).2.2.2.2.2.2.2.2.1 _),
        ← ENNReal.ofReal_add ((hr j).2.2.2.2.2.2.2.1 z).1
          (integral_nonneg fun mark => (hr j).2.2.2.2.2.2.2.2.1 _), hsum1,
        ENNReal.ofReal_one]
    · simp [stepDens]

end SigmaModel.HistoryRunLaw
