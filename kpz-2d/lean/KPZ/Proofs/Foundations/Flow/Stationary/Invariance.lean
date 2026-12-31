module

public import KPZ.Statements.Foundations.Stationary
public import KPZ.Statements.Foundations.FlowLaw
public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Foundations.Flow.Stationary.Transport
import KPZ.Proofs.Foundations.Flow.Tools
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Flow.Tools.IsoLinear
import KPZ.Proofs.Foundations.Maps.MapNoise
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Common.Cell

/-!
# Time and spatial invariance of the stationary law

The equivariance of the time transitions and of torus isometries gives the
invariances in Proposition 5.1 (Step 3 of its proof).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations

open StationaryProof

private theorem periodic_iso {l : ℝ≥0∞} {h : Height} (hp : IsPeriodic l h)
    (e : Plane ≃ᵃⁱ[ℝ] Plane) (he : ∀ x y, x - y ∈ lattice l ↔ e x - e y ∈ lattice l) :
    IsPeriodic l (h.comp ⟨e, e.continuous⟩) := by
  intro b hb x
  have hb' : e (x + b) - e x ∈ lattice l := (he _ _).1 (by rwa [add_sub_cancel_left])
  have hper := hp _ hb' (e x)
  rw [add_sub_cancel] at hper
  exact hper

private theorem mean_iso {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {h : Height} (hp : IsPeriodic l h) (e : Plane ≃ᵃⁱ[ℝ] Plane)
    (he : ∀ x y, x - y ∈ lattice l ↔ e x - e y ∈ lattice l) :
    cellMean l (h.comp ⟨e, e.continuous⟩) = cellMean l h := by
  let f : Plane → Plane := fun z => torusRep l (e z)
  have hf : Measurable f := (KPZ.Maps.measurable_torusRep l).comp e.continuous.measurable
  have hm := Tools.map_fiber e hl hlt he
  change (volume.restrict (cell l)).map f = _ at hm
  have hint : Integrable h ((volume.restrict (cell l)).map f) := by
    rw [hm]
    have hc : IntegrableOn h (Metric.closedBall (0 : Plane) l.toReal) :=
      h.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    exact hc.mono_set (KPZ.cell_subset_ball hl hlt)
  have hi := integral_map hf.aemeasurable hint.aestronglyMeasurable
  rw [hm] at hi
  unfold cellMean
  congr 1
  rw [hi]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => (Tools.apply_torusRep hp (e x)).symm)

private theorem centered_iso {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {h : Height} (hp : IsPeriodic l h) (e : Plane ≃ᵃⁱ[ℝ] Plane)
    (he : ∀ x y, x - y ∈ lattice l ↔ e x - e y ∈ lattice l) :
    center l (h.comp ⟨e, e.continuous⟩) = (center l h).comp ⟨e, e.continuous⟩ := by
  ext x
  change h (e x) - cellMean l (h.comp ⟨e, e.continuous⟩) = h (e x) - cellMean l h
  rw [mean_iso hl hlt hp e he]

theorem stationaryInvariance_of (h2 : StationaryLaw.Stmt) (h4 : FlowTransform.Stmt)
    (h6 : FlowLaw.Stmt) : StationaryInvariance.Stmt := by
  intro η d v l hd hv hdl hlt μ hμ
  constructor
  · intro Ω _ P _ ξ hξ s H hH hmap hind t hst
    exact time_stationary h6 hd hv hdl hlt hμ hξ hst hH hmap hind
  intro e he
  have hl := lt_of_lt_of_le (ENNReal.ofReal_pos.2 hd) hdl
  let F : Height → Height := fun h => h.comp ⟨e, e.continuous⟩
  have hF : Measurable F := (ContinuousMap.continuous_precomp _).measurable
  obtain ⟨Ω, mΩ, P, ξ, hP, hξ⟩ := exists_regular l hl
  let := mΩ
  let := hP
  let : IsProbabilityMeasure μ := hμ.1
  let S : ℝ × Plane → ℝ × Plane := fun p => (p.1, torusRep l (e p.2))
  obtain ⟨hS, hSmap, _⟩ := torusIsometry η d v l hd hv hdl hlt e he
  have hSmap' : (spaceTimeMeasure l).map S =
      ENNReal.ofReal ((1 : ℝ) ^ 2)⁻¹ • spaceTimeMeasure l := by
    rw [show (spaceTimeMeasure l).map S = _ from hSmap]
    simp
  let ξe : NoiseSpace l → Ω → ℝ := mapNoise S 1 ξ
  have hξe : IsRegularWhiteNoise l ξe P :=
    (mapNoise_isWhiteNoise l l S 1 hS one_ne_zero hSmap' Ω P ξ hξ.toIsWhiteNoise).2.1 hξ
  let ζ : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
  let ζe : NoiseSpace l → Height × Ω → ℝ := fun f q => ξe f q.2
  have hζ : IsRegularWhiteNoise l ζ (μ.prod P) := product_noise hξ μ
  have hζe : IsRegularWhiteNoise l ζe (μ.prod P) := product_noise hξe μ
  have hfst : (μ.prod P).map Prod.fst = μ := measurePreserving_fst.map_eq
  have hstart := start_support hl hlt hμ measurable_fst hfst
  have hH : Measurable (F ∘ (Prod.fst : Height × Ω → Height)) := hF.comp measurable_fst
  have hmap : (μ.prod P).map (F ∘ Prod.fst) = μ.map F := by
    rw [← Measure.map_map hF measurable_fst, hfst]
  have hstat : IsStationaryLaw η d v l ((μ.prod P).map (F ∘ Prod.fst)) := by
    apply stationary_from_start h6 hd hv hdl hlt hζ hH (image_start_indep hξ hF 0)
    · filter_upwards [hstart] with q hq
      exact ⟨periodic_iso hq.1 e he, (mean_iso hl hlt hq.1 e he).trans hq.2⟩
    · intro t ht
      let U : Height × Ω → Height := fun q => flow η d v ζe 0 t q.1 q
      have hU : Measurable U := measurable_random_flow hd hv hdl hζe ht.le measurable_fst
      have hlaw : (μ.prod P).map (center l ∘ U) = μ :=
        hμ.2.2 _ _ ζe hζe Prod.fst measurable_fst hfst (product_indep hξe μ _) t ht
      have htr := (h4 η d v l hd hv hdl hlt _ _ ζ hζ 0 t ht.le).2.1 e he
      have hEq : (fun q : Height × Ω => center l (flow η d v ζ 0 t (F q.1) q))
          =ᵐ[μ.prod P] F ∘ center l ∘ U := by
        filter_upwards [htr, hstart, flow_periodic_of_center_law hl hlt hμ hU hlaw]
          with q hq hp hper
        have hflow : F (U q) = flow η d v ζ 0 t (F q.1) q := hq q.1 hp.1
        rw [← hflow]
        exact centered_iso hl hlt hper e he
      change (μ.prod P).map (fun q : Height × Ω => center l (flow η d v ζ 0 t (F q.1) q)) = _
      rw [Measure.map_congr hEq, ← Measure.map_map hF ((measurable_center hl hlt).comp hU),
        hlaw, hmap]
  rw [hmap] at hstat
  obtain ⟨ν, _, huniq⟩ := h2 η d v l hd hv hdl hlt
  exact (huniq _ hstat).trans (huniq _ hμ).symm

end KPZ.Foundations
