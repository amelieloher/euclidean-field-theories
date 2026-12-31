module

public import KPZ.Proofs.Sec07.Ordered.Composition
public import KPZ.Proofs.Sec07.Ordered.Endpoints
import KPZ.Proofs.Sec05.Value.Stationary

/-! Adding an endpoint coboundary by adjoining two instantaneous increments. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.OrderedProof

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure Height}

theorem ordered_integral_preserving {A : Type} [MeasurableSpace A] {ν : Measure A}
    {X : Ω → A} (hX : MeasurePreserving X P ν) {f : A → ℝ} (hf : Measurable f) :
    (∫ ω, f (X ω) ∂P) = ∫ x, f x ∂ν := by
  rw [← hX.map_eq]
  exact (integral_map hX.aemeasurable hf.aestronglyMeasurable).symm

private noncomputable def instantaneous {X : Ω → Height} (hX : MeasurePreserving X P μ)
    (g : Lp ℝ 2 μ) : Entries P μ X X (g ∘ X) where
  minus := g
  plus := g
  transition := LinearMap.id
  minus_pair f := by
    rw [realLp_inner_eq_integral]
    exact (ordered_integral_preserving hX ((Lp.stronglyMeasurable f).measurable.mul
      (Lp.stronglyMeasurable g).measurable)).symm
  plus_pair f := by
    rw [realLp_inner_eq_integral]
    exact (ordered_integral_preserving hX ((Lp.stronglyMeasurable g).measurable.mul
      (Lp.stronglyMeasurable f).measurable)).symm
  transition_pair f k := by
    rw [LinearMap.id_apply, realLp_inner_eq_integral]
    exact (ordered_integral_preserving hX ((Lp.stronglyMeasurable f).measurable.mul
      (Lp.stronglyMeasurable k).measurable)).symm

private theorem instantaneous_action {X : Ω → Height} (hX : MeasurePreserving X P μ)
    (g : Lp ℝ 2 μ) : (instantaneous hX g).action = incrementTranslation g := by
  have hs : (∫ ω, g (X ω) ^ 2 ∂P) = ‖g‖ ^ 2 := by
    rw [ordered_integral_preserving hX ((Lp.stronglyMeasurable g).measurable.pow_const 2),
      ← real_inner_self_eq_norm_sq, realLp_inner_eq_integral]
    simp only [pow_two]
  funext z
  simp only [Entries.action, instantaneous, Function.comp_apply, hs, incrementTranslation,
    LinearMap.id_apply]

theorem Entries.conjugate [IsProbabilityMeasure P] (h : Foundations.ConditionalPredictionLp.Stmt)
    {X Y : Ω → Height} {I : Ω → ℝ} (e : Entries P μ X Y I)
    (hX : MeasurePreserving X P μ) (hY : MeasurePreserving Y P μ)
    (hI : MemLp I 2 P) (g : Lp ℝ 2 μ) :
    ∃ e' : Entries P μ X Y (((↑(-g : Lp ℝ 2 μ) : Height → ℝ) ∘ X) + I + (g ∘ Y)),
      e'.action = incrementTranslation (-g) ∘ e.action ∘ incrementTranslation g := by
  have hL := (Lp.memLp (-g)).comp_measurePreserving hX
  have hR := (Lp.memLp g).comp_measurePreserving hY
  obtain ⟨mid⟩ := entries_exists h hX hY (hL.add hI)
  obtain ⟨out⟩ := entries_exists h hX hY ((hL.add hI).add hR)
  have he := (instantaneous hX (-g)).concat e mid hX hY hL hI (by
    intro f k
    have hex : ∃ w : Lp ℝ 2 μ, endpointTest X ((-g) ∘ X) f = w ∘ X := by
      cases f with
      | none => exact ⟨-g, rfl⟩
      | some f => exact ⟨f, rfl⟩
    obtain ⟨w, hw⟩ := hex
    rw [hw]
    simp only [Function.comp_apply]
    rw [← e.predict_pair w k, realLp_inner_eq_integral]
    exact (ordered_integral_preserving hX ((Lp.stronglyMeasurable w).measurable.mul
      (Lp.stronglyMeasurable (e.predict k)).measurable)).symm)
  have ho := mid.concat (instantaneous hY g) out hX hY (hL.add hI) hR (by
    intro f k
    cases k <;> rfl)
  exact ⟨out, by rw [ho, he, instantaneous_action, instantaneous_action, Function.comp_assoc]⟩

theorem ordered_conjugate [IsProbabilityMeasure P] (h : Foundations.ConditionalPredictionLp.Stmt)
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {Θ : Height → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hI : MemLp (heightIncrement η d v ξ Θ t) 2 (μ.prod P))
    (e : Entries (μ.prod P) μ Prod.fst (rightState η d v ξ t)
      (heightIncrement η d v ξ Θ t)) (g : Lp ℝ 2 μ) :
    IsOrderedIncrementMatrix η d v μ P ξ (fun h => Θ h + g (center l h)) t
      (incrementTranslation (-g) ∘ e.action ∘ incrementTranslation g) := by
  let : IsProbabilityMeasure μ := hμ.1
  have hX : MeasurePreserving (Prod.fst : Height × Ω → Height) (μ.prod P) μ :=
    measurePreserving_fst
  have hY := rightState_preserving hd hv hdl hlt hξ hμ ht
  have hL := (Lp.memLp (-g)).comp_measurePreserving hX
  have hR := (Lp.memLp g).comp_measurePreserving hY
  obtain ⟨e', he⟩ := e.conjugate h hX hY hI g
  have hneg := hX.quasiMeasurePreserving.ae (Lp.coeFn_neg g)
  have hEq : ((((↑(-g : Lp ℝ 2 μ) : Height → ℝ) ∘ Prod.fst) + heightIncrement η d v ξ Θ t + (g ∘ rightState η d v ξ t)) :
      Height × Ω → ℝ) =ᵐ[μ.prod P] heightIncrement η d v ξ (fun h => Θ h + g (center l h)) t := by
    filter_upwards [hneg, ordered_periodic_start (P := P) hμ] with z hn hz
    change (-g) z.1 + (Θ (rightHeight η d v ξ t z) - Θ z.1) +
      g (center l (rightHeight η d v ξ t z)) =
        Θ (rightHeight η d v ξ t z) + g (center l (rightHeight η d v ξ t z)) -
          (Θ z.1 + g (center l z.1))
    rw [ValueProof.center_eq hz.2, show (-g) z.1 = -g z.1 from hn]
    ring
  obtain ⟨e'', he'⟩ := e'.action_congr Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl hEq
  have hNew : MemLp (heightIncrement η d v ξ (fun h => Θ h + g (center l h)) t)
      2 (μ.prod P) := ((hL.add hI).add hR).ae_eq hEq
  have hOrd := Entries.isOrdered (η := η) (d := d) (v := v) (ξ := ξ)
    (Θ := fun h => Θ h + g (center l h)) (t := t) e'' hNew
  exact (he'.trans he) ▸ hOrd

end KPZ.OrderedProof
