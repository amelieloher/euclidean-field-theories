module

public import SigmaModel.Proofs.Hist.SelectedMarks.Recursion
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Integrating the marks of a word (P2:L1947, `HistorySelectedMarks.Stmt`)

For fixed labels and failure flags the marks have a product reference law. The integral of the
integrand `tail` against it is the iterated integral `tree`. The joint measurability of `tail`
in the field, the recorded marks and all marks of the word is proved first.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistorySelectedMarks

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ}
  (d : StepData X Y (Site R R) J n)

/-- The attempt at `j` carrying the mark `z`. -/
def att (j : J) (z : Unit ⊕ (d.rules j).Mark) : Attempt d.rules := ⟨j, z.getRight?⟩

/-- The reference law of the mark of an attempt with the given failure flag. -/
noncomputable def mref (p : J × Bool) : Measure (Unit ⊕ (d.rules p.1).Mark) :=
  if p.2 then (d.rules p.1).reference.map Sum.inr else Measure.dirac (Sum.inl ())

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] in
theorem isProbability_mref (hd : ∀ j, (d.rules j).Normalized) (p : J × Bool) :
    IsProbabilityMeasure (mref d p) := by
  have := (hd p.1).1
  unfold mref
  split
  · refine ⟨?_⟩
    rw [Measure.map_apply measurable_inr MeasurableSet.univ, Set.preimage_univ, measure_univ]
  · infer_instance

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] in
theorem measurable_step (hd : ∀ j, (d.rules j).Normalized) (j : J) :
    Measurable fun p : State X Y n × (Unit ⊕ (d.rules j).Mark) =>
      attemptMap (att d j p.2) p.1 := by
  obtain ⟨-, -, -, -, hmap, -⟩ := hd j
  refine measurable_of_sum ?_ ?_
  · exact measurable_fst
  · exact hmap.comp measurable_swap

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] in
theorem measurable_fac (hd : ∀ j, (d.rules j).Normalized) (F : Finset (J × ℕ)) (i : J × ℕ)
    (j : J) : Measurable fun p : State X Y n × (Unit ⊕ (d.rules j).Mark) =>
      fac d F p.1 i (att d j p.2) := by
  obtain ⟨-, -, hpass, hfail, -⟩ := hd j
  refine measurable_of_sum ?_ ?_
  · by_cases hi : i ∈ F
    · simp only [fac, ite_eq_left hi]
      exact measurable_const
    · simp only [fac, ite_eq_right hi]
      exact ENNReal.measurable_ofReal.comp (hpass.comp measurable_fst)
  · by_cases hi : i ∈ F
    · simp only [fac, ite_eq_left hi]
      exact measurable_const
    · simp only [fac, ite_eq_right hi]
      exact ENNReal.measurable_ofReal.comp hfail

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] in
theorem measurable_upd {t : ℕ} (q : Request (J := J) t) (c : J → ℕ) (j : J) :
    Measurable fun p : (Fin t → TaggedMark d) × (Unit ⊕ (d.rules j).Mark) =>
      upd d q c (att d j p.2) p.1 := by
  refine Measurable.of_eval fun i => ?_
  unfold upd
  by_cases h : q i = (j, c j + 1)
  · have h' : ∀ z : Unit ⊕ (d.rules j).Mark, q i = ((att d j z).1, c (att d j z).1 + 1) :=
      fun _ => h
    simp only [ite_eq_left (h' _)]
    refine measurable_of_sum ?_ ?_
    · exact (measurable_const :
        Measurable fun _ : (Fin t → TaggedMark d) × Unit => (⟨j, Sum.inl ()⟩ : TaggedMark d))
    · exact (measurable_tagFail d j).comp measurable_snd
  · have h' : ∀ z : Unit ⊕ (d.rules j).Mark, ¬ q i = ((att d j z).1, c (att d j z).1 + 1) :=
      fun _ => h
    simp only [ite_eq_right (h' _)]
    exact (measurable_pi_apply i).comp measurable_fst

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- Joint measurability of the integrand in the field, the recorded marks and the marks. -/
theorem measurable_tail (hd : ∀ j, (d.rules j).Normalized) (F : Finset (J × ℕ)) {t : ℕ}
    (q : Request (J := J) t) (pr : J → ℝ) (S : (Fin t → TaggedMark d) → ℝ≥0∞)
    (hS : Measurable S) {m : ℕ} (f : Fin m → J) (A : Finset J) (c : J → ℕ) :
    Measurable fun w : (State X Y n × (Fin t → TaggedMark d)) ×
        ((i : Fin m) → Unit ⊕ (d.rules (f i)).Mark) =>
      tail d F q pr S w.1.1 A c w.1.2 (List.ofFn fun i => att d (f i) (w.2 i)) := by
  classical
  induction m generalizing A c with
  | zero =>
    simp only [List.ofFn_zero, tail]
    split
    · exact hS.comp (measurable_snd.comp measurable_fst)
    · exact measurable_const
  | succ m ih =>
    let G : ((State X Y n × (Fin t → TaggedMark d)) ×
          ((i : Fin m) → Unit ⊕ (d.rules (f i.succ)).Mark)) ×
          (Unit ⊕ (d.rules (f 0)).Mark) → ℝ≥0∞ := fun p =>
      tail d F q pr S p.1.1.1 A c p.1.1.2
        (att d (f 0) p.2 :: List.ofFn fun i => att d (f i.succ) (p.1.2 i))
    have hG : Measurable G := by
      refine measurable_of_sum ?_ ?_
      · change Measurable fun p : ((State X Y n × (Fin t → TaggedMark d)) ×
            ((i : Fin m) → Unit ⊕ (d.rules (f i.succ)).Mark)) × Unit =>
          if Least pr A (f 0) ∧ (Asked q (f 0, c (f 0) + 1) → false = true) then
            fac d F p.1.1.1 (f 0, c (f 0) + 1) (att d (f 0) (Sum.inl ())) *
              tail d F q pr S p.1.1.1 (A.erase (f 0)) (bump c (f 0))
                (upd d q c (att d (f 0) (Sum.inl ())) p.1.1.2)
                (List.ofFn fun i => att d (f i.succ) (p.1.2 i))
          else 0
        split
        · have hx : Measurable fun p : ((State X Y n × (Fin t → TaggedMark d)) ×
              ((i : Fin m) → Unit ⊕ (d.rules (f i.succ)).Mark)) × Unit => p.1.1.1 :=
            measurable_fst.comp (measurable_fst.comp measurable_fst)
          have hy : Measurable fun p : ((State X Y n × (Fin t → TaggedMark d)) ×
              ((i : Fin m) → Unit ⊕ (d.rules (f i.succ)).Mark)) × Unit => p.1.1.2 :=
            measurable_snd.comp (measurable_fst.comp measurable_fst)
          have hr : Measurable fun p : ((State X Y n × (Fin t → TaggedMark d)) ×
              ((i : Fin m) → Unit ⊕ (d.rules (f i.succ)).Mark)) × Unit => p.1.2 :=
            measurable_snd.comp measurable_fst
          have hz : Measurable fun _ : ((State X Y n × (Fin t → TaggedMark d)) ×
              ((i : Fin m) → Unit ⊕ (d.rules (f i.succ)).Mark)) × Unit =>
              (Sum.inl () : Unit ⊕ (d.rules (f 0)).Mark) := measurable_const
          refine ((measurable_fac d hd F _ (f 0)).comp (hx.prodMk hz)).mul ?_
          have hu := (measurable_upd d q c (f 0)).comp (hy.prodMk hz)
          exact (ih (fun i => f i.succ) _ _).comp ((hx.prodMk hu).prodMk hr)
        · exact measurable_const
      · change Measurable fun p : ((State X Y n × (Fin t → TaggedMark d)) ×
            ((i : Fin m) → Unit ⊕ (d.rules (f i.succ)).Mark)) × (d.rules (f 0)).Mark =>
          if Least pr A (f 0) ∧ (Asked q (f 0, c (f 0) + 1) → true = true) then
            fac d F p.1.1.1 (f 0, c (f 0) + 1) (att d (f 0) (Sum.inr p.2)) *
              tail d F q pr S (attemptMap (att d (f 0) (Sum.inr p.2)) p.1.1.1)
                (A ∪ neighbours d.rules (f 0)) (bump c (f 0))
                (upd d q c (att d (f 0) (Sum.inr p.2)) p.1.1.2)
                (List.ofFn fun i => att d (f i.succ) (p.1.2 i))
          else 0
        split
        · have hx : Measurable fun p : ((State X Y n × (Fin t → TaggedMark d)) ×
              ((i : Fin m) → Unit ⊕ (d.rules (f i.succ)).Mark)) × (d.rules (f 0)).Mark =>
              p.1.1.1 := measurable_fst.comp (measurable_fst.comp measurable_fst)
          have hy : Measurable fun p : ((State X Y n × (Fin t → TaggedMark d)) ×
              ((i : Fin m) → Unit ⊕ (d.rules (f i.succ)).Mark)) × (d.rules (f 0)).Mark =>
              p.1.1.2 := measurable_snd.comp (measurable_fst.comp measurable_fst)
          have hr : Measurable fun p : ((State X Y n × (Fin t → TaggedMark d)) ×
              ((i : Fin m) → Unit ⊕ (d.rules (f i.succ)).Mark)) × (d.rules (f 0)).Mark =>
              p.1.2 := measurable_snd.comp measurable_fst
          have hz : Measurable fun p : ((State X Y n × (Fin t → TaggedMark d)) ×
              ((i : Fin m) → Unit ⊕ (d.rules (f i.succ)).Mark)) × (d.rules (f 0)).Mark =>
              (Sum.inr p.2 : Unit ⊕ (d.rules (f 0)).Mark) := measurable_inr.comp measurable_snd
          refine ((measurable_fac d hd F _ (f 0)).comp (hx.prodMk hz)).mul ?_
          have hs := (measurable_step d hd (f 0)).comp (hx.prodMk hz)
          have hu := (measurable_upd d q c (f 0)).comp (hy.prodMk hz)
          exact (ih (fun i => f i.succ) _ _).comp ((hs.prodMk hu).prodMk hr)
        · exact measurable_const
    have hsplit : Measurable fun w : (State X Y n × (Fin t → TaggedMark d)) ×
        ((i : Fin (m + 1)) → Unit ⊕ (d.rules (f i)).Mark) =>
        ((w.1, fun i : Fin m => w.2 i.succ), w.2 0) :=
      (measurable_fst.prodMk (Measurable.of_eval fun i : Fin m =>
        (measurable_pi_apply i.succ).comp measurable_snd)).prodMk
        ((measurable_pi_apply 0).comp measurable_snd)
    simp only [List.ofFn_succ]
    exact hG.comp hsplit

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- The integral over all marks along fixed labels and flags is the iterated integral. -/
theorem lintegral_tail (hd : ∀ j, (d.rules j).Normalized) (F : Finset (J × ℕ)) {t : ℕ}
    (q : Request (J := J) t) (pr : J → ℝ) (S : (Fin t → TaggedMark d) → ℝ≥0∞)
    (hS : Measurable S) {m : ℕ} (s : Fin m → J × Bool) (x : State X Y n) (A : Finset J)
    (c : J → ℕ) (y : Fin t → TaggedMark d) :
    ∫⁻ mk, tail d F q pr S x A c y (List.ofFn fun i => att d (s i).1 (mk i))
        ∂Measure.pi (fun i => mref d (s i)) = tree d F q pr S x A c y (List.ofFn s) := by
  classical
  have := isProbability_mref d hd
  induction m generalizing x A c y with
  | zero =>
    rw [lintegral_unique, measure_univ, mul_one]
    simp only [List.ofFn_zero, tail, tree]
  | succ m ih =>
    have hm : Measurable fun mk : (i : Fin (m + 1)) → Unit ⊕ (d.rules (s i).1).Mark =>
        tail d F q pr S x A c y (List.ofFn fun i => att d (s i).1 (mk i)) :=
      (measurable_tail d hd F q pr S hS (fun i => (s i).1) A c).comp
        (measurable_prodMk_left (x := (x, y)))
    rw [lintegral_pi_cons (fun i => mref d (s i)) _ hm]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    set G : (Unit ⊕ (d.rules (s 0).1).Mark) → ℝ≥0∞ := fun z =>
      ∫⁻ w, tail d F q pr S x A c y
        (att d (s 0).1 z :: List.ofFn fun i => att d (s i.succ).1 (w i))
        ∂Measure.pi (fun i => mref d (s i.succ)) with hG
    change ∫⁻ z, G z ∂mref d (s 0) =
      tree d F q pr S x A c y (s 0 :: List.ofFn fun i => s i.succ)
    have hGm : Measurable G := by
      refine Measurable.lintegral_prod_right' (f := fun p : (Unit ⊕ (d.rules (s 0).1).Mark) ×
        ((i : Fin m) → Unit ⊕ (d.rules (s i.succ).1).Mark) =>
        tail d F q pr S x A c y
          (att d (s 0).1 p.1 :: List.ofFn fun i => att d (s i.succ).1 (p.2 i))) ?_
      have hc : Measurable fun p : (Unit ⊕ (d.rules (s 0).1).Mark) ×
          ((i : Fin m) → Unit ⊕ (d.rules (s i.succ).1).Mark) =>
          (((x, y), Fin.cons (α := fun i => Unit ⊕ (d.rules (s i).1).Mark) p.1 p.2) :
            (State X Y n × (Fin t → TaggedMark d)) ×
              ((i : Fin (m + 1)) → Unit ⊕ (d.rules (s i).1).Mark)) := by
        refine measurable_const.prodMk (Measurable.of_eval fun i => ?_)
        refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Fin.cons_zero]
          exact measurable_fst
        · simp only [Fin.cons_succ]
          exact (measurable_pi_apply i).comp measurable_snd
      have := (measurable_tail d hd F q pr S hS (fun i => (s i).1) A c).comp hc
      simpa only [Function.comp_def, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ] using this
    have hfin : ∀ (p : J × ℕ) (a : Attempt d.rules), fac d F x p a ≠ ∞ := by
      intro p a
      unfold fac
      split
      · split <;> simp
      · exact ENNReal.ofReal_ne_top
    have hstep : ∀ z, G z =
        if Least pr A (s 0).1 ∧ (Asked q ((s 0).1, c (s 0).1 + 1) → z.getRight?.isSome) then
          fac d F x ((s 0).1, c (s 0).1 + 1) (att d (s 0).1 z) *
            tree d F q pr S (attemptMap (att d (s 0).1 z) x) (nxt d A (att d (s 0).1 z))
              (bump c (s 0).1) (upd d q c (att d (s 0).1 z) y) (List.ofFn fun i => s i.succ)
        else 0 := by
      intro z
      simp only [hG, tail]
      by_cases h : Least pr A (s 0).1 ∧
          (Asked q ((s 0).1, c (s 0).1 + 1) → z.getRight?.isSome)
      · rw [ite_eq_left h, ← ih (fun i => s i.succ), ← lintegral_const_mul' _ _ (hfin _ _)]
        exact lintegral_congr fun w => ite_eq_left h
      · rw [ite_eq_right h]
        exact (lintegral_congr fun w => ite_eq_right h).trans lintegral_zero
    generalize s 0 = a at G hGm hstep ⊢
    obtain ⟨j, b⟩ := a
    cases b
    · change ∫⁻ z, G z ∂Measure.dirac (Sum.inl ()) = _
      rw [lintegral_dirac' _ hGm, hstep, tree]
      dsimp only
      by_cases h : Least pr A j ∧ ¬ Asked q (j, c j + 1)
      · rw [ite_eq_left h]
        refine (ite_eq_left ⟨h.1, fun ha => absurd ha h.2⟩).trans ?_
        have hu : upd d q c (att d j (Sum.inl ())) y = y := upd_of_not_asked d q c _ y h.2
        rw [hu]
        rfl
      · rw [ite_eq_right h]
        exact ite_eq_right fun g => h ⟨g.1, fun ha => Bool.false_ne_true (g.2 ha)⟩
    · change ∫⁻ z, G z ∂(d.rules j).reference.map Sum.inr = _
      rw [lintegral_map hGm measurable_inr, tree]
      by_cases h : Least pr A j
      · rw [ite_eq_left h]
        refine lintegral_congr fun mk => ?_
        rw [hstep]
        exact ite_eq_left ⟨h, fun _ => rfl⟩
      · rw [ite_eq_right h]
        refine (lintegral_congr fun mk => ?_).trans lintegral_zero
        rw [hstep]
        exact ite_eq_right fun g => h g.1

end SigmaModel.HistorySelectedMarks
