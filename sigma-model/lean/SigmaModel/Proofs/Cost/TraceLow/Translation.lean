module

public import SigmaModel.Statements.Cost.Trace
public import SigmaModel.Proofs.Loc.History.Translation
public import SigmaModel.Proofs.Bg.Laws.Kernel.Transport
public import SigmaModel.Proofs.Cost.Tuples.Relabel

/-! Moving the lower-left corner of the square to the history grid origin, L5115. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostTraceLow

private theorem mem_square_translate {R v : ℕ} (a x : Site R R) :
    x ∈ square 0 v ↔ x + a ∈ square a v := by
  simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
    exact ⟨i, j, ⟨hi, hj⟩, by simp [add_comm]⟩
  · rintro ⟨i, j, ⟨hi, hj⟩, he⟩
    exact ⟨i, j, ⟨hi, hj⟩, by
      apply add_right_cancel (b := a)
      simpa [add_comm] using he⟩

/-- The conditional cost under a common translation of the sites and exterior. -/
theorem trace_translate {R n v : ℕ} (β h : ℝ) (a : Site R R)
    (η : Config (Site R R) n) :
    FormCalc.traceRatio β h 0 v (fun x => η (x + a)) =
      FormCalc.traceRatio β h a v η := by
  let Q := square (0 : Site R R) v
  let Q' := square a v
  let f (x : Site R R) := x + a
  have hf : Function.Injective f := fun _ _ h => add_right_cancel h
  let e : Q ≃ Q' := Equiv.ofBijective
    (fun x => ⟨f x, (mem_square_translate a x).mp x.property⟩)
    ⟨fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h)), fun y => by
      have hy : y.val - a ∈ Q := (mem_square_translate a (y.val - a)).mpr
        (by simpa only [sub_add_cancel] using y.property)
      exact ⟨⟨y.val - a, hy⟩, Subtype.ext (sub_add_cancel _ _)⟩⟩
  have hmap := Bg.CondLawTransport.proof n R R R R β Q Q' f e (fun _ => rfl) hf.injOn
    (fun i x _ => by simp [f, add_right_comm]) (fun x => η (x + a)) η (fun _ _ => rfl)
  have hmp : MeasurePreserving (fun (q : Config Q n) y => q (e.symm y))
      (condLaw β Q (fun x => η (x + a))) (condLaw β Q' η) :=
    ⟨Measurable.of_eval fun _ => measurable_pi_apply _, hmap⟩
  unfold FormCalc.traceRatio traceCost
  congr 1
  exact Finset.sum_congr rfl fun p _ => CostTuples.rotCost_relabel e hmp _ (planeGen p.1 p.2)

private theorem translated_law {R n : ℕ} [NeZero R] (hn : 3 ≤ n)
    (β : ℝ) (a : Site R R) :
    (torusLaw β R R n).map (fun q x => q (x + a)) = torusLaw β R R n := by
  have he := LocMicroscopicTranslation.proof n hn (Periods.square R R) β a
  change (periodLaw (Bg.reduceSite R R) n β).map (fun q x => q (x + a)) =
    periodLaw (Bg.reduceSite R R) n β at he
  rwa [periodLaw_reduceSite] at he

/-- Any trace bound at the origin holds at a translated square. -/
theorem traceBound_translate {R n v : ℕ} [NeZero R] (hn : 3 ≤ n)
    (β B h m C : ℝ) (a : Site R R) (hb : TraceBound (R := R) (n := n) β B 0 v h m C) :
    TraceBound (n := n) β B a v h m C := by
  obtain ⟨G, hG, hnorm, hae⟩ := hb
  let μ := torusLaw β R R n
  let f (q : Config (Site R R) n) x := q (x + a)
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  have hmap : μ.map f = μ := translated_law hn β a
  refine ⟨G ∘ f, hG.comp hf, ?_, ?_⟩
  · rw [← eLpNorm_map_measure hG.aestronglyMeasurable hf.aemeasurable, hmap]
    exact hnorm
  · have h' : ∀ᵐ η ∂μ, 0 ≤ G (f η) ∧
        traceCost (condLaw β (square (0 : Site R R) v) (f η)) (β / h ^ 2) /
          (((n : ℝ) - 1) * (B / β)) - 1 ≤ G (f η) := by
      have hAE : ∀ᵐ η ∂μ.map f, 0 ≤ G η ∧
          traceCost (condLaw β (square (0 : Site R R) v) η) (β / h ^ 2) /
            (((n : ℝ) - 1) * (B / β)) - 1 ≤ G η := by rwa [hmap]
      exact ae_of_ae_map hf.aemeasurable hAE
    filter_upwards [h'] with η hx
    refine ⟨hx.1, ?_⟩
    have he := trace_translate (v := v) β h a η
    unfold FormCalc.traceRatio at he
    rw [← div_div] at hx ⊢
    rw [← he]
    exact hx.2

end SigmaModel.CostTraceLow
