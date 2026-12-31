module

public import SigmaModel.Proofs.Tilt.SharedLaw.Schedules

/-!
# Outcome densities for TiltSharedLaw
For one fixed word shape, independent seeds give the product of the conditional densities
(P2:L1823–1830, L5668–5671).
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.Tilt SigmaModel.HistoryRunLaw
open scoped ENNReal

namespace SigmaModel.TiltSharedLaw

noncomputable section

variable {X Y B J : Type} [Fintype X] [Fintype Y] [Fintype B] [DecidableEq B]
  [Fintype J] [LinearOrder J] {n : ℕ}
  (d : StepData X Y B J n) {Ω : J → Type} [∀ j, MeasurableSpace (Ω j)]
  (ν : ∀ j, Measure (Ω j))
  (out : ∀ j, State X Y n × Ω j → Unit ⊕ (d.rules j).Mark)
  (differ : ∀ j, Set ((State X Y n × State X Y n) × Ω j)) (K : ℝ)
  (hs : ∀ j, IsSampler (d.rules j) (ν j) (out j) (differ j) K)

private theorem measurable_cons {m : ℕ} {A : Fin (m+1) → Type*}
    [∀ i, MeasurableSpace (A i)] (a : A 0) :
    Measurable (Fin.cons (α := A) a) := by
  refine Measurable.of_eval fun i => ?_
  cases i using Fin.cases with
  | zero => exact measurable_const
  | succ i => exact measurable_pi_apply i

include hs in
omit [Fintype X] [Fintype Y] [Fintype B] [Fintype J] [LinearOrder J] in
theorem lintegral_outcome_branch (hn : ∀ j, (d.rules j).Normalized)
    (j : J) (r : State X Y n) (b : Bool)
    {G : Unit ⊕ (d.rules j).Mark → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ w, (if (out j (r,w)).isRight = b then G (out j (r,w)) else 0) ∂ν j =
      ∫⁻ a, stepDens (rules := d.rules) false ⟨j,a.getRight?⟩ r * G a
        ∂markRef d.rules j b := by
  let F : Unit ⊕ (d.rules j).Mark → ℝ≥0∞ := fun a => if a.isRight = b then G a else 0
  have hF : Measurable F := Measurable.ite
    ((measurable_fun_sum measurable_const measurable_const : Measurable
      (Sum.isRight : Unit ⊕ (d.rules j).Mark → Bool)) (MeasurableSet.singleton b))
    hG measurable_const
  have hmap := (hs j).law r
  have hfail : Measurable (fun mark => ENNReal.ofReal ((d.rules j).fail (r,mark))) :=
    (measurable_stepDens_some hn false j).comp measurable_prodMk_right
  have hin : Measurable (fun a : (d.rules j).Mark => F (Sum.inr a)) := hF.comp measurable_inr
  change (∫⁻ w, F (out j (r,w)) ∂ν j) = _
  have ho : Measurable (fun w => out j (r,w)) :=
    (hs j).measurable.comp measurable_prodMk_left
  rw [← lintegral_map hF ho, hmap,
    lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _ hF,
    lintegral_map hF measurable_inr,
    lintegral_withDensity_eq_lintegral_mul _ hfail hin]
  cases b
  · rw [lintegral_markRef_false]
    simp [F, stepDens]
  · rw [lintegral_markRef_true]
    simp [F, stepDens]

omit [Fintype X] [Fintype Y] [Fintype B] [Fintype J] [LinearOrder J] in
private theorem measurable_flags {m : ℕ} (s : Fin m → J × Bool) :
    MeasurableSet {u : ∀ i, Unit ⊕ (d.rules (s i).1).Mark | ∀ i, (u i).isRight = (s i).2} := by
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i : Fin m => ?_
  exact ((measurable_fun_sum measurable_const measurable_const : Measurable
    (Sum.isRight : Unit ⊕ (d.rules (s i).1).Mark → Bool)).comp (measurable_pi_apply i))
      (MeasurableSet.singleton _)

include hs in
omit [Fintype X] [Fintype Y] [Fintype B] [Fintype J] in
theorem lintegral_replay_shape (hn : ∀ j, (d.rules j).Normalized)
    {m : ℕ} (s : Fin m → J × Bool) (r : State X Y n) (c : J → ℕ)
    {G : (∀ i, Unit ⊕ (d.rules (s i).1).Mark) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ w, (if ∀ i, (replay d out (fun i => (s i).1) r w i).isRight = (s i).2
        then G (replay d out (fun i => (s i).1) r w) else 0)
        ∂Measure.pi (fun i => ν (s i).1) =
      ∫⁻ u, runDens ∅ c r (scheduledAttempts d (fun i => (s i).1) u) * G u
        ∂Measure.pi (fun i => markRef d.rules (s i).1 (s i).2) := by
  classical
  let : ∀ j, IsProbabilityMeasure (ν j) := fun j => (hs j).prob
  let := isProbability_markRef hn
  induction m generalizing r c with
  | zero =>
    have hG₀ : ∀ u, G u = G (fun i => i.elim0) := fun u =>
      congrArg G (Subsingleton.elim u _)
    simp only [Fin.forall_fin_zero, ite_true, scheduledAttempts, List.ofFn_zero, runDens,
      one_mul, hG₀, lintegral_const, measure_univ, mul_one]
  | succ m ih =>
    let j := (s 0).1
    let t : Fin m → J × Bool := fun i => s i.succ
    let c' := Function.update c j (c j + 1)
    let F : (∀ i, Unit ⊕ (d.rules (s i).1).Mark) → ℝ≥0∞ :=
      fun u => if ∀ i, (u i).isRight = (s i).2 then G u else 0
    have hF : Measurable F := Measurable.ite (measurable_flags d s) hG measurable_const
    have hleft : Measurable (fun w => F (replay d out (fun i => (s i).1) r w)) :=
      hF.comp ((measurable_replay d out hn (fun j => (hs j).measurable)
        (fun i => (s i).1)).comp (measurable_prodMk_left (x := r)))
    have hright : Measurable (fun u =>
        runDens ∅ c r (scheduledAttempts d (fun i => (s i).1) u) * G u) :=
      ((measurable_runDens hn ∅ (fun i => (s i).1) c).comp
      (measurable_prodMk_left (x := r))).mul hG
    change (∫⁻ w, F (replay d out (fun i => (s i).1) r w) ∂Measure.pi _) = _
    rw [lintegral_pi_succ _ hleft, lintegral_pi_succ _ hright]
    let H : Unit ⊕ (d.rules j).Mark → ℝ≥0∞ := fun a =>
      ∫⁻ u, runDens ∅ c' (attemptMap ⟨j,a.getRight?⟩ r)
        (scheduledAttempts d (fun i => (t i).1) u) * G (Fin.cons a u)
        ∂Measure.pi (fun i => markRef d.rules (t i).1 (t i).2)
    have hH : Measurable H := by
      apply Measurable.lintegral_prod_right' (f := fun q =>
        runDens ∅ c' (attemptMap ⟨j,q.1.getRight?⟩ r)
          (scheduledAttempts d (fun i => (t i).1) q.2) * G (Fin.cons q.1 q.2))
      refine ((measurable_runDens hn ∅ (fun i => (t i).1) c').comp
        (((measurable_advance d hn j).comp (measurable_fst.prodMk measurable_const)).prodMk
          measurable_snd)).mul (hG.comp (Measurable.of_eval fun i => ?_))
      cases i using Fin.cases with
      | zero => exact measurable_fst
      | succ i => exact (measurable_pi_apply i).comp measurable_snd
    calc
      _ = ∫⁻ w, (if (out j (r,w)).isRight = (s 0).2 then H (out j (r,w)) else 0) ∂ν j := by
        apply lintegral_congr
        intro w
        let a := out j (r,w)
        change (∫⁻ u, F (replay d out (fun i => (s i).1) r (Fin.cons w u))
          ∂Measure.pi (fun i : Fin m => ν (t i).1)) = _
        simp only [F, replay, Fin.cons_zero, Fin.cons_succ, Fin.forall_fin_succ]
        by_cases ha : a.isRight = (s 0).2
        · simp only [a, j] at ha
          simp only [j, ha, true_and, ite_true]
          exact ih t (attemptMap ⟨j,a.getRight?⟩ r) c'
            (hG.comp (measurable_cons a))
        · simp only [a, j] at ha
          simp only [j, ha, false_and, ite_false, lintegral_zero]
      _ = ∫⁻ a, stepDens (rules := d.rules) false ⟨j,a.getRight?⟩ r * H a
          ∂markRef d.rules j (s 0).2 :=
        lintegral_outcome_branch d ν out differ K hs hn j r (s 0).2 hH
      _ = _ := by
        apply lintegral_congr
        intro a
        simp only [H]
        rw [← lintegral_const_mul' _ _ (stepDens_ne_top _ _ _)]
        apply lintegral_congr
        intro u
        simp only [scheduledAttempts_succ, Fin.cons_zero, Fin.cons_succ, runDens,
          Finset.notMem_empty, decide_false, mul_assoc, j, t, c']

end

end SigmaModel.TiltSharedLaw

