module

public import SigmaModel.Statements.Cluster.Expansion
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
`ScreenSelectionMeasurable` for the construction at L6169–L6174. The last clause follows
an earlier argument in the same repository.
-/

public section

namespace SigmaModel

variable {Ω V : Type} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]

private theorem measurable_screenMinimum (W : Ω → V → ScreenLabels V → ℝ)
    (hW : ∀ v g, Measurable fun q => W q v g) (v : V) :
    Measurable fun q => screenMinimum (W q) v := by
  refine measurable_of_Ioi fun a => ?_
  have hset : (fun q => screenMinimum (W q) v) ⁻¹' Set.Ioi a =
      ⋂ g : ScreenLabels V, (fun q => Real.exp (W q v g)) ⁻¹' Set.Ioi a := by
    ext q
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iInter]
    have hiff : a < screenMinimum (W q) v ↔
        ∀ g ∈ (Finset.univ : Finset (ScreenLabels V)), a < Real.exp (W q v g) :=
      Finset.lt_inf'_iff _
    simpa only [Finset.mem_univ, true_implies] using hiff
  rw [hset]
  exact MeasurableSet.iInter fun g => (hW v g).exp measurableSet_Ioi

private theorem measurableSet_screenSelected (p : Ω → V → ℝ)
    (hp : ∀ v, Measurable fun q => p q v) (J : Finset V) :
    MeasurableSet {q : Ω × (V → ℝ) | screenSelected (p q.1) q.2 = J} := by
  let A : V → Set (Ω × (V → ℝ)) := fun v => {q | q.2 v < p q.1 v}
  have hA (v : V) : MeasurableSet (A v) :=
    measurableSet_lt ((measurable_pi_apply v).comp measurable_snd)
      ((hp v).comp measurable_fst)
  have hset : {q : Ω × (V → ℝ) | screenSelected (p q.1) q.2 = J} =
      ⋂ v, if v ∈ J then A v else (A v)ᶜ := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, screenSelected, Finset.ext_iff,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine forall_congr' fun v => ?_
    by_cases hv : v ∈ J <;> simp [A, hv]
  rw [hset]
  refine MeasurableSet.iInter fun v => ?_
  by_cases hv : v ∈ J
  · simpa only [hv, ite_true] using hA v
  · simpa only [hv, ite_false] using (hA v).compl

private theorem measurable_screenSelected_joint (p : Ω → ScreenLabels V → V → ℝ)
    (hp : ∀ g v, Measurable fun q => p q g v) :
    letI : MeasurableSpace (ScreenLabels V) := ⊤
    let _ : MeasurableSpace (Finset V) := ⊤
    Measurable fun q : (Ω × ScreenLabels V) × (V → ℝ) =>
      screenSelected (p q.1.1 q.1.2) q.2 := by
  let _ : MeasurableSpace (ScreenLabels V) := ⊤
  let _ : MeasurableSpace (Finset V) := ⊤
  let _ : MeasurableSingletonClass (ScreenLabels V) := ⟨fun _ => trivial⟩
  have h : Measurable fun q : (Ω × (V → ℝ)) × ScreenLabels V =>
      screenSelected (p q.1.1 q.2) q.1.2 := by
    refine measurable_from_prod_countable_left fun g => measurable_to_countable' fun J => ?_
    exact measurableSet_screenSelected (fun q => p q g) (hp g) J
  exact h.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)

private theorem measurable_screenPosteriorWeight (W : Ω → V → ScreenLabels V → ℝ)
    (hW : ∀ v g, Measurable fun q => W q v g)
    (hmin : ∀ v, Measurable fun q => screenMinimum (W q) v)
    (J : Finset V) (g : ScreenLabels V) :
    Measurable fun q => screenPosteriorWeight (W q) J g := by
  unfold screenPosteriorWeight
  exact (Finset.measurable_prod _ fun v _ => hmin v).mul
    (Finset.measurable_prod _ fun v _ => (hW v g).exp.sub (hmin v))

private theorem measurable_screenIncrement (F : Ω → ScreenLabels V → ℝ)
    (e : V ≃ Fin (Fintype.card V)) (h : ∀ g, Measurable fun q => F q g)
    (v : V) (g : ScreenLabels V) : Measurable fun q => screenIncrement e (F q) v g := by
  unfold screenIncrement
  refine Measurable.div_const ?_ _
  exact Finset.measurable_sum _ fun k _ => (h _).sub (h _)

theorem ScreenSelectionMeasurable.proof : ScreenSelectionMeasurable.Stmt := by
  intro Ω V _ _ _ W hW
  have hmin := measurable_screenMinimum W hW
  have hp (v : V) (g : ScreenLabels V) : Measurable fun q => screenSelectProb (W q) g v := by
    unfold screenSelectProb
    exact measurable_const.sub ((hmin v).mul (hW v g).neg.exp)
  exact ⟨hp, fun g J => measurableSet_screenSelected _ (fun v => hp v g) J,
    measurable_screenSelected_joint _ (fun g v => hp v g),
    measurable_screenPosteriorWeight W hW hmin, measurable_screenIncrement⟩

end SigmaModel
