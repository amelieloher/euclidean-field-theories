module

public import SigmaModel.Proofs.Hist.RunLaw.Step
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The reference measure of the words as a recursion (for `HistoryRunLaw`, P2:L1781–1785)

The sum over the label and failure sequences of one length of the product integrals over the
marks is an iterated sum and integral over the successive attempts.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistoryRunLaw

variable {X Y B J : Type} [Fintype X] [Fintype Y] [DecidableEq B] [Fintype J] [LinearOrder J]
  {n : ℕ} {block : X → B} {obs : Y → B} {rules : J → MoveRule X Y B block obs n}

/-- The reference of one mark; `b` says that the attempt fails. -/
noncomputable def markRef (rules : J → MoveRule X Y B block obs n) (j : J) (b : Bool) :
    Measure (Unit ⊕ (rules j).Mark) :=
  if b then (rules j).reference.map Sum.inr else Measure.dirac (Sum.inl ())

/-- Sum and integral over all words of length `m`. -/
noncomputable def wordInt : ℕ → (List (Attempt rules) → ℝ≥0∞) → ℝ≥0∞
  | 0, G => G []
  | m + 1, G => ∑ j : J, (wordInt m (fun w => G (⟨j, none⟩ :: w)) +
      ∫⁻ mark, wordInt m (fun w => G (⟨j, some mark⟩ :: w)) ∂(rules j).reference)

omit [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J] in
theorem isProbability_markRef (hr : ∀ j, (rules j).Normalized) (j : J) (b : Bool) :
    IsProbabilityMeasure (markRef rules j b) := by
  have := (hr j).1
  unfold markRef
  split_ifs
  · exact (Measure.isProbabilityMeasure_map_iff measurable_inr.aemeasurable).mpr this
  · infer_instance

theorem lintegral_pi_succ {m : ℕ} {α : Fin (m + 1) → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] {f : (∀ i, α i) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ u, f u ∂Measure.pi μ =
      ∫⁻ a, ∫⁻ v, f (Fin.cons a v) ∂Measure.pi (fun i => μ i.succ) ∂μ 0 := by
  have h := (measurePreserving_piFinSuccAbove μ 0).symm _
  have he : ∀ q : α 0 × (∀ i : Fin m, α i.succ),
      (MeasurableEquiv.piFinSuccAbove α 0).symm q = Fin.cons q.1 q.2 := by
    intro q
    change Fin.insertNth (α := α) 0 q.1 q.2 = _
    funext i
    induction i using Fin.cases with
    | zero => exact Fin.insertNth_apply_same (α := α) 0 q.1 q.2
    | succ i => exact Fin.insertNth_apply_succAbove (α := α) 0 q.1 q.2 i
  rw [← h.lintegral_comp hf]
  refine (lintegral_prod _ (hf.comp (MeasurableEquiv.measurable _)).aemeasurable).trans ?_
  refine lintegral_congr fun a => lintegral_congr fun v => ?_
  exact congrArg f (he (a, v))

omit [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J] in
theorem lintegral_markRef_true (j : J) (f : Unit ⊕ (rules j).Mark → ℝ≥0∞) :
    ∫⁻ u, f u ∂markRef rules j true = ∫⁻ mark, f (Sum.inr mark) ∂(rules j).reference :=
  MeasurableEmbedding.lintegral_map
    ⟨Sum.inr_injective, measurable_inr, fun _ h => h.inr_image⟩ f

omit [Fintype X] [Fintype Y] [Fintype J] [LinearOrder J] in
theorem lintegral_markRef_false (j : J) (f : Unit ⊕ (rules j).Mark → ℝ≥0∞) :
    ∫⁻ u, f u ∂markRef rules j false = f (Sum.inl ()) := by
  have he : markRef rules j false =
      (Measure.dirac ()).map (Sum.inl : Unit → Unit ⊕ (rules j).Mark) := by
    rw [Measure.map_dirac' measurable_inl]
    rfl
  have h : MeasurableEmbedding (Sum.inl : Unit → Unit ⊕ (rules j).Mark) :=
    ⟨Sum.inl_injective, measurable_inl, fun _ h => h.inl_image⟩
  rw [he, h.lintegral_map, lintegral_dirac]

omit [Fintype X] [Fintype Y] [LinearOrder J] in
theorem sum_lintegral_eq_wordInt (hr : ∀ j, (rules j).Normalized)
    (G : List (Attempt rules) → ℝ≥0∞)
    (hG : ∀ (m : ℕ) (s : Fin m → J), Measurable fun u : (i : Fin m) → Unit ⊕ (rules (s i)).Mark =>
      G (List.ofFn fun i => (⟨s i, (u i).getRight?⟩ : Attempt rules)))
    (m : ℕ) :
    ∑ t : Fin m → J × Bool,
      ∫⁻ u, G (List.ofFn fun i => (⟨(t i).1, (u i).getRight?⟩ : Attempt rules))
        ∂Measure.pi (fun i => markRef rules (t i).1 (t i).2) = wordInt m G := by
  have := isProbability_markRef hr
  induction m generalizing G with
  | zero =>
    rw [Fintype.sum_unique]
    simp only [List.ofFn_zero, lintegral_const, measure_univ, mul_one, wordInt]
  | succ m ih =>
    have hcons : ∀ (j : J) (v : Unit ⊕ (rules j).Mark) (k : ℕ) (s : Fin k → J),
        Measurable fun u : (i : Fin k) → Unit ⊕ (rules (s i)).Mark =>
          G ((⟨j, v.getRight?⟩ : Attempt rules) ::
            List.ofFn fun i => (⟨s i, (u i).getRight?⟩ : Attempt rules)) := by
      intro j v k s
      let s' : Fin (k + 1) → J := Fin.cons j s
      have hc : Measurable fun u : (i : Fin k) → Unit ⊕ (rules (s i)).Mark =>
          (Fin.cons (α := fun i => Unit ⊕ (rules (s' i)).Mark) v u :
            (i : Fin (k + 1)) → Unit ⊕ (rules (s' i)).Mark) := by
        refine Measurable.of_eval fun i => ?_
        induction i using Fin.cases with
        | zero => exact measurable_const
        | succ i => exact measurable_pi_apply i
      refine (congrArg Measurable (funext fun u => ?_)).mp ((hG (k + 1) s').comp hc)
      simp only [Function.comp, List.ofFn_succ]
      rfl
    have hsplit : ∀ a : J × Bool,
        ∑ t : Fin m → J × Bool,
          ∫⁻ u, G (List.ofFn fun i => (⟨((Fin.cons a t : Fin (m + 1) → J × Bool) i).1,
              (u i).getRight?⟩ : Attempt rules))
            ∂Measure.pi (fun i => markRef rules ((Fin.cons a t : Fin (m + 1) → J × Bool) i).1
              ((Fin.cons a t : Fin (m + 1) → J × Bool) i).2) =
          ∫⁻ v, wordInt m (fun w => G ((⟨a.1, v.getRight?⟩ : Attempt rules) :: w))
            ∂markRef rules a.1 a.2 := by
      intro a
      let g : (t : Fin m → J × Bool) → (Unit ⊕ (rules a.1).Mark) ×
          ((i : Fin m) → Unit ⊕ (rules (t i).1).Mark) → ℝ≥0∞ := fun t q =>
        G ((⟨a.1, q.1.getRight?⟩ : Attempt rules) ::
          List.ofFn fun i => (⟨(t i).1, (q.2 i).getRight?⟩ : Attempt rules))
      have hg : ∀ t, Measurable (g t) ∧
          ∫⁻ u, G (List.ofFn fun i => (⟨((Fin.cons a t : Fin (m + 1) → J × Bool) i).1,
              (u i).getRight?⟩ : Attempt rules))
            ∂Measure.pi (fun i => markRef rules ((Fin.cons a t : Fin (m + 1) → J × Bool) i).1
              ((Fin.cons a t : Fin (m + 1) → J × Bool) i).2) =
          ∫⁻ v, ∫⁻ u, g t (v, u) ∂Measure.pi (fun i => markRef rules (t i).1 (t i).2)
            ∂markRef rules a.1 a.2 := by
        intro t
        let s : Fin (m + 1) → J × Bool := Fin.cons a t
        have hf := hG (m + 1) fun i => (s i).1
        have hc : Measurable fun q : (Unit ⊕ (rules a.1).Mark) ×
            ((i : Fin m) → Unit ⊕ (rules (t i).1).Mark) =>
            (Fin.cons (α := fun i => Unit ⊕ (rules (s i).1).Mark) q.1 q.2 :
              (i : Fin (m + 1)) → Unit ⊕ (rules (s i).1).Mark) := by
          refine Measurable.of_eval fun i => ?_
          induction i using Fin.cases with
          | zero => exact measurable_fst
          | succ i => exact (measurable_pi_apply i).comp measurable_snd
        have he : ∀ (v : Unit ⊕ (rules a.1).Mark)
            (u : (i : Fin m) → Unit ⊕ (rules (t i).1).Mark),
            G (List.ofFn fun i => (⟨(s i).1,
              ((Fin.cons (α := fun i => Unit ⊕ (rules (s i).1).Mark) v u :
                (i : Fin (m + 1)) → Unit ⊕ (rules (s i).1).Mark) i).getRight?⟩ :
                  Attempt rules)) = g t (v, u) := by
          intro v u
          simp only [g, List.ofFn_succ]
          rfl
        have hge : Measurable (g t) := by
          refine (congrArg Measurable (funext fun q => ?_)).mp (hf.comp hc)
          exact he q.1 q.2
        refine ⟨hge, ?_⟩
        refine (lintegral_pi_succ (fun i => markRef rules (s i).1 (s i).2) hf).trans ?_
        exact lintegral_congr fun v => lintegral_congr fun u => he v u
      rw [Finset.sum_congr rfl fun t _ => (hg t).2,
        ← lintegral_finsetSum _ fun t _ => (hg t).1.lintegral_prod_right']
      exact lintegral_congr fun v =>
        ih (fun w => G ((⟨a.1, v.getRight?⟩ : Attempt rules) :: w)) (hcons a.1 v)
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => J × Bool).sum_comp, Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun a _ => hsplit a).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [wordInt, Fintype.sum_bool, lintegral_markRef_true, lintegral_markRef_false]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm]
    rfl

end SigmaModel.HistoryRunLaw
