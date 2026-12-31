module

public import KPZ.Defs.ValueAlong
public import KPZ.Statements.Sec05.Basic
public import KPZ.Statements.Foundations.Stationary
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import Mathlib.MeasureTheory.Group.Integral
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Translating the maximiser and its pair density

Translation invariance in Step 1 of the proof of Proposition 5.10 applies to the displaced
planar lift, with its centre moved to the origin.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Energy

open Foundations.HeightHeat

@[expose] public noncomputable def translateHeight (x : Plane) (h : Height) : Height :=
  h.comp ⟨AffineIsometryEquiv.constVAdd ℝ Plane x, (AffineIsometryEquiv.constVAdd ℝ Plane x).continuous⟩

public theorem translateHeight_apply (x : Plane) (h : Height) (y : Plane) :
    translateHeight x h y = h (x + y) := by
  change h (x + y) = _
  rfl

public theorem measurable_translateHeight (x : Plane) : Measurable (translateHeight x) :=
  (ContinuousMap.continuous_precomp _).measurable

public theorem map_translateHeight (hI : Foundations.StationaryInvariance.Stmt)
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) (x : Plane) :
    μ.map (translateHeight x) = μ := by
  apply (hI η d v l hd hv hdl hlt μ hμ).2 (AffineIsometryEquiv.constVAdd ℝ Plane x)
  intro y z
  change y - z ∈ lattice l ↔ (x + y) - (x + z) ∈ lattice l
  rw [add_sub_add_left_eq_sub]

public theorem integral_shifted_maximiser {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {s : ℝ} (hs : 0 < s) {h : Height} (hh : IsPeriodic l h) (x : Plane) (f : Plane → ℝ) :
    (∫ y, f (y - x) ∂maximiser s h x) =
      ∫ y, f y ∂maximiser s (translateHeight x h) 0 := by
  obtain ⟨B, hB⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh
  have hp := average_pos hs h.continuous.measurable (fun z => (le_abs_self _).trans (hB z)) x
  have hp' := average_pos hs (translateHeight x h).continuous.measurable
    (fun z => by rw [translateHeight_apply]; exact (le_abs_self _).trans (hB _)) 0
  rw [maximiser_integral_eq hs h.continuous.measurable x hp,
    maximiser_integral_eq hs (translateHeight x h).continuous.measurable 0 hp']
  have he (f : Plane → ℝ) :
      heatAverage s (fun y => f (y - x) * Real.exp (h y)) x =
        heatAverage s (fun y => f y * Real.exp (translateHeight x h y)) 0 := by
    unfold heatAverage
    rw [← integral_add_left_eq_self (fun y => heatKernel s (x - y) *
      (f (y - x) * Real.exp (h y))) x]
    simp only [add_sub_cancel_left, sub_add_eq_sub_sub, sub_self, translateHeight_apply]
  have hnorm := he (fun _ => 1)
  simp only [one_mul] at hnorm
  rw [he, hnorm]

public theorem pairDensity_shift {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {s : ℝ} (hs : 0 < s) {h : Height} (hh : IsPeriodic l h) (x : Plane)
    (η : Mollifier) (r : ℝ) :
    pairDensity η l r (maximiser s h x) =
      pairDensity η l r (maximiser s (translateHeight x h) 0) := by
  let f := periodize l (rescale r η.autocorr)
  let A := maximiser s h x
  let B := maximiser s (translateHeight x h) 0
  have he (y z : Plane) : y - z = (y - x) - (z - x) := by abel
  change (∫ y, ∫ z, f (y - z) ∂A ∂A) = ∫ y, ∫ z, f (y - z) ∂B ∂B
  -- Shift one integration variable at a time.
  calc
    _ = ∫ y, ∫ z, f ((y - x) - (z - x)) ∂A ∂A :=
      integral_congr_ae (ae_of_all _ fun y =>
        integral_congr_ae (ae_of_all _ fun z => congrArg f (he y z)))
    _ = ∫ y, ∫ z, f ((y - x) - z) ∂B ∂A :=
      integral_congr_ae (ae_of_all _ fun y =>
        integral_shifted_maximiser hl hlt hs hh x (fun z => f ((y - x) - z)))
    _ = ∫ y, ∫ z, f (y - z) ∂B ∂B :=
      integral_shifted_maximiser hl hlt hs hh x (fun y => ∫ z, f (y - z) ∂B)

public theorem measurable_pairDensity_centre (η : Mollifier) {r : ℝ} (hr : 0 < r)
    {l : ℝ≥0∞} (hl : 0 < l) (s : ℝ) :
    Measurable (fun p : Plane × Height => pairDensity η l r (maximiser s p.2 p.1)) := by
  let f (p : Plane × Height) : (ℝ × Height) × (Plane × Plane) := ((s, p.2), (p.1, p.1))
  have hf : Measurable f :=
    (measurable_const.prodMk measurable_snd).prodMk (measurable_fst.prodMk measurable_fst)
  have he : pairPotential η r 1 = rescale r η.autocorr := by
    funext y
    simp only [pairPotential, one_mul]
  have H := (Foundations.maximiserMeasurable.2.2.1 η r 1 l hr hl).comp hf
  simpa only [pairing, torusPotential, he, pairDensity, Function.comp_def, f] using H

end KPZ.Energy
