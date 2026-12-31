module

public import KPZ.Proofs.Sec05.Grid.Heat
public import KPZ.Statements.Transform
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Common.Lattice

/-!
# Centering the starting position of a lattice lift

The lift law is invariant under choosing a different representative for
the starting position. Thus the Gaussian weights can be
estimated on the half-open centered cell.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ

private def grid_lift_add_equiv {l : ℝ≥0∞} (w : lattice l) : lattice l ≃ lattice l where
  toFun β := ⟨(w : Plane) + β, KPZ.add_mem_lattice w.property β.property⟩
  invFun β :=
    ⟨-(w : Plane) + β, KPZ.add_mem_lattice (WeightAux.neg_mem_lattice w.property) β.property⟩
  left_inv β := Subtype.ext (neg_add_cancel_left (w : Plane) β)
  right_inv β := Subtype.ext (add_neg_cancel_left (w : Plane) β)

public theorem grid_liftedMeans_centered (l : ℝ≥0∞) (B : ℝ) (A : Measure Plane) :
    liftedMeans l B (A.map (torusRep l)) = liftedMeans l B A := by
  let : Countable (lattice l) := KPZ.countable_lattice l
  let F (β : lattice l) (y : Plane) := B⁻¹ • (y + (β : Plane))
  let p (β : lattice l) (y : Plane) :=
    ENNReal.ofReal (heatKernel B (y + β) / periodize l (heatKernel B) y)
  have hc : Continuous (heatKernel B) := by unfold heatKernel; fun_prop
  have hd : Measurable (periodize l (heatKernel B)) :=
    Measurable.tsum fun β => hc.measurable.comp (measurable_id.sub_const (β : Plane))
  have hp (β : lattice l) : Measurable (p β) :=
    (hc.measurable.comp (measurable_id.add_const (β : Plane))).div hd |>.ennreal_ofReal
  have hF (β : lattice l) : Measurable (F β) := by dsimp [F]; fun_prop
  ext S hS
  let g (β : lattice l) : Plane → ℝ≥0∞ := (F β ⁻¹' S).indicator (p β)
  have hg (β : lattice l) : Measurable (g β) := (hp β).indicator ((hF β) hS)
  have happly (μ : Measure Plane) :
      liftedMeans l B μ S = ∫⁻ y, ∑' β, g β y ∂μ := by
    rw [liftedMeans, Measure.sum_apply _ hS, lintegral_tsum (fun β => (hg β).aemeasurable)]
    apply tsum_congr
    intro β
    change ((μ.withDensity (p β)).map (F β)) S = ∫⁻ y, g β y ∂μ
    dsimp only [g]
    rw [Measure.map_apply (hF β) hS, withDensity_apply _ ((hF β) hS),
      lintegral_indicator ((hF β) hS)]
  rw [happly, happly,
    lintegral_map (Measurable.tsum hg) (Maps.measurable_torusRep l)]
  apply lintegral_congr
  intro y
  let w : lattice l := ⟨torusRep l y - y, WeightAux.torusRep_sub_mem l y⟩
  let e := grid_lift_add_equiv w
  have he : torusRep l y = y + (w : Plane) := by dsimp [w]; abel
  rw [← e.tsum_eq (fun β => g β y)]
  apply tsum_congr
  intro β
  have htrans : torusRep l y + (β : Plane) = y + (e β : Plane) := by
    change torusRep l y + (β : Plane) = y + ((w : Plane) + (β : Plane))
    rw [← add_assoc, ← he]
  have hden : periodize l (heatKernel B) (torusRep l y) =
      periodize l (heatKernel B) y := by
    rw [he, WeightAux.periodize_add_lattice l _ _ w.property]
  have hFe : F β (torusRep l y) = F (e β) y := congrArg (B⁻¹ • ·) htrans
  have hpe : p β (torusRep l y) = p (e β) y := by dsimp [p]; rw [htrans, hden]
  by_cases hy : F (e β) y ∈ S
  · have hy' : torusRep l y ∈ F β ⁻¹' S := by change F β (torusRep l y) ∈ S; rwa [hFe]
    dsimp only [g]
    rw [Set.indicator_of_mem hy', Set.indicator_of_mem (show y ∈ F (e β) ⁻¹' S from hy), hpe]
  · have hy' : torusRep l y ∉ F β ⁻¹' S := by change F β (torusRep l y) ∉ S; rwa [hFe]
    dsimp only [g]
    rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem (show y ∉ F (e β) ⁻¹' S from hy)]

public theorem grid_torusRep_abs {l : ℝ≥0∞} (hl : 0 < l.toReal) (x : Plane) (i : Fin 2) :
    |torusRep l x i| ≤ l.toReal / 2 := by
  have hr : torusRep l x i ∈ Set.Ico (-(l.toReal / 2)) (-(l.toReal / 2) + l.toReal) := by
    simpa only [torusRep, dite_eq_left hl] using toIcoMod_mem_Ico hl (-(l.toReal / 2)) (x i)
  exact abs_le.mpr ⟨hr.1, by linarith [hr.2]⟩

public theorem grid_pairDensity_centered (η : Mollifier) {l : ℝ≥0∞} (hl : 0 < l)
    {h : ℝ} (hh : 0 < h) (A : Measure Plane) [IsFiniteMeasure A] :
    pairDensity η l h (A.map (torusRep l)) = pairDensity η l h A := by
  let ρ := periodize l (rescale h η.autocorr)
  have hc : Continuous ρ := resolvent_continuous_periodize_autocorr η hh hl
  have hm := Maps.measurable_torusRep l
  have hinv (x y : Plane) : ρ (torusRep l x - torusRep l y) = ρ (x - y) := by
    have hx := WeightAux.torusRep_sub_mem l x
    have hy := WeightAux.neg_mem_lattice (WeightAux.torusRep_sub_mem l y)
    have he : torusRep l x - torusRep l y = x - y + ((torusRep l x - x) + -(torusRep l y - y)) := by
      abel
    dsimp [ρ]
    rw [he, WeightAux.periodize_add_lattice l _ _ (KPZ.add_mem_lattice hx hy)]
  change (∫ x, ∫ y, ρ (x - y) ∂A.map (torusRep l) ∂A.map (torusRep l)) =
    ∫ x, ∫ y, ρ (x - y) ∂A ∂A
  have houter : Measurable (fun x : Plane => ∫ y, ρ (x - y) ∂A.map (torusRep l)) :=
    (hc.comp (continuous_fst.sub continuous_snd)).stronglyMeasurable.integral_prod_right'.measurable
  rw [integral_map hm.aemeasurable houter.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  have hi : Continuous (fun y : Plane => ρ (torusRep l x - y)) :=
    hc.comp (continuous_const.sub continuous_id)
  rw [integral_map hm.aemeasurable hi.measurable.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ (hinv x))

end KPZ
