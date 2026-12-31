module

public import SigmaModel.Proofs.Hist.JetInsertion.Main
public import SigmaModel.Proofs.Hist.JetLocalisation.Measurable

/-! Integrability of the short insertion integrands for `HistoryJetLocalisation`, P2:L2243–2275. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open MeasureTheory Filter Hist Compact HistoryJetInsertion

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}

theorem Setup_integrable_integrand (S : Setup d) {E : Set d.Word}
    (hE : MeasurableSet E) {γ : d.Collection} (ha : d.active E S.r₀ γ)
    (I : Fin m → X ⊕ Y) (w : Fin m → Amb n) (hw : ∀ i, ‖w i‖ ≤ 1) (hm : m ≤ 9)
    (A : Finset (Fin m)) (P : Finpartition (Finset.univ \ A)) :
    Integrable (S.integrand I w E P γ)
      (Measure.pi (fun _ : P.parts =>
        historyReference (rules := d.rules) (budget := d.budget) d.cap)) := by
  classical
  let μ := historyReference (rules := d.rules) (budget := d.budget) d.cap
  have : IsFiniteMeasure μ := isFiniteMeasure_historyReference S.props
  let ν := Measure.pi (fun _ : P.parts => μ)
  have hae : ∀ᵐ x ∂ν, ∀ j, (x j).IsHistory d.cap := by
    refine eventually_all.mpr fun j => ?_
    have h : ∀ᵐ g ∂μ, g.IsHistory d.cap := ae_restrict_mem (measurableSet_isHistory d.cap)
    exact (Measure.quasiMeasurePreserving_eval (μ := fun _ : P.parts => μ) j).ae h
  have hint (s : P.parts ↪ J) : Integrable (fun x => S.piece I w E P s (γ, x)) ν := by
    obtain ⟨M, hM⟩ := S.bdd_piece I w E P hw hm s
    exact Integrable.of_bound ((S.measurable_piece I w E P hE s).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hM _)
  have hprod : Integrable (fun x => d.weight E S.r₀ γ * S.integrand I w E P γ x) ν := by
    refine (integrable_finsetSum Finset.univ fun s _ => hint s).congr ?_
    exact hae.mono fun x hx => (S.weight_mul_integrand I w E P ha.1 ha.2.1 hx).symm
  have hpos : 0 < d.weight E S.r₀ γ := by
    rw [StepData.weight, ite_eq_left ha]
    exact mul_pos (Real.exp_pos _) (List.prod_pos fun x hx => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      exact (ha.2.2 g hg).2)
  refine (hprod.const_mul (d.weight E S.r₀ γ)⁻¹).congr (ae_of_all _ fun x => ?_)
  simp [← mul_assoc, inv_mul_cancel₀ hpos.ne']

end SigmaModel.HistoryJetLocalisation
