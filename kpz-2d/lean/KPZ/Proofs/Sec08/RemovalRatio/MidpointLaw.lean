module

public import KPZ.Proofs.Foundations.FeynmanKac.PairLaw
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Split.Gluing
import KPZ.Proofs.Sec08.RemovalRatio.Midpoint
import KPZ.Proofs.Sec08.RemovalRatio.Trim
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Common.GaussianKernels
import KPZ.Proofs.Common.Bridge

/-!
# Disintegrating at the midpoint after the optional insertion

The tilt in Step 1 of the proof of Lemma 8.5 changes the Gaussian midpoint law and leaves
the bridges of the two halves conditionally independent.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace KPZ.Removal

/-- Per-coordinate variance of the midpoint for a half-duration `h`. -/
@[expose] public noncomputable def midpointVariance (h : ℝ) (q : Option Plane) : ℝ :=
  if q.isSome then h / (2 + h) else h / 2

/-- Mean of the midpoint with the optional Gaussian insertion. -/
@[expose] public noncomputable def midpointMean (h : ℝ) (q : Option Plane) (x y : Plane) : Plane :=
  let a := (1 / 2 : ℝ) • (x + y)
  match q with
  | none => a
  | some p => (1 + h / 2)⁻¹ • (a + (h / 2) • p)

/-- The path weight from Lemma 8.5 at the midpoint, or the constant one. -/
@[expose] public noncomputable def midpointInsertion (q : Option Plane) (r : ℝ) (X : Path) :
    ℝ≥0∞ :=
  match q with
  | none => 1
  | some p => ENNReal.ofReal (Real.exp (-‖X r - p‖ ^ 2 / 2))

/-- The factor left by normalising the Gaussian midpoint density. -/
@[expose] public noncomputable def midpointNormalizer (h : ℝ) (q : Option Plane) (x y : Plane) :
    ℝ≥0∞ :=
  match q with
  | none => 1
  | some p => ENNReal.ofReal (2 * Real.pi *
      heatKernel (1 + h / 2) (p - (1 / 2 : ℝ) • (x + y)))

/-- The tilted midpoint law as a measure on the plane. -/
@[expose] public noncomputable def midpointMeasure (h : ℝ) (q : Option Plane) (x y : Plane) :
    Measure Plane :=
  volume.withDensity fun u =>
    ENNReal.ofReal (heatKernel (midpointVariance h q) (u - midpointMean h q x y))

public theorem midpointVariance_pos {h : ℝ} (hh : 0 < h) (q : Option Plane) :
    0 < midpointVariance h q := by cases q <;> simp [midpointVariance] <;> positivity

public theorem midpointNormalizer_pos {h : ℝ} (hh : 0 < h) (q : Option Plane) (x y : Plane) :
    0 < midpointNormalizer h q x y := by
  cases q with
  | none => simp [midpointNormalizer]
  | some q =>
    apply ENNReal.ofReal_pos.2
    unfold heatKernel
    positivity

public theorem midpointNormalizer_ne_top (h : ℝ) (q : Option Plane) (x y : Plane) :
    midpointNormalizer h q x y ≠ ⊤ := by cases q <;> simp [midpointNormalizer]

public theorem measurable_midpointInsertion (q : Option Plane) (r : ℝ) :
    Measurable (midpointInsertion q r) := by
  cases q with
  | none => exact measurable_const
  | some q =>
    change Measurable (fun X : Path => ENNReal.ofReal (Real.exp (-‖X r - q‖ ^ 2 / 2)))
    have h : Measurable (fun X : Path => X r) := ContinuousMap.measurable_eval r
    exact (((((h.sub_const q).norm.pow_const (2 : ℕ)).neg).div_const 2).exp).ennreal_ofReal

private theorem measurable_midpointDensity (h : ℝ) (q : Option Plane) (x y : Plane) :
    Measurable (fun u => ENNReal.ofReal (heatKernel (midpointVariance h q)
      (u - midpointMean h q x y))) :=
  ENNReal.measurable_ofReal.comp (resolvent_measurable_heatKernel.comp
    (measurable_const.prodMk (measurable_id.sub_const _)))

public theorem midpointMeasure_probability {h : ℝ} (hh : 0 < h)
    (q : Option Plane) (x y : Plane) : IsProbabilityMeasure (midpointMeasure h q x y) := by
  constructor
  rw [midpointMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact KPZ.lintegral_heatKernel_sub_right (midpointVariance_pos hh q) _

private theorem midpointDensity_factor {s h : ℝ} (hh : 0 < h)
    (q : Option Plane) (x y u : Plane) :
    Foundations.FeynmanKac.joinDensity s (s + h) (s + 2 * h) x y u *
      (match q with
      | none => 1
      | some p => ENNReal.ofReal (Real.exp (-‖u - p‖ ^ 2 / 2))) =
    midpointNormalizer h q x y *
      ENNReal.ofReal (heatKernel (midpointVariance h q) (u - midpointMean h q x y)) := by
  have he : s + h - s = h := by ring
  have he' : s + 2 * h - (s + h) = h := by ring
  have he'' : s + 2 * h - s = 2 * h := by ring
  rw [Foundations.FeynmanKac.joinDensity, he, he', he'', ratio_midpoint_heat hh]
  cases q with
  | none => simp [midpointNormalizer, midpointVariance, midpointMean]
  | some q =>
    simp only [midpointNormalizer, midpointVariance, Option.isSome_some, ite_true, midpointMean]
    rw [← ENNReal.ofReal_mul (resolvent_heatKernel_nonneg (by positivity) _),
      ratio_heat_insert (by positivity : 0 < h / 2),
      ENNReal.ofReal_mul (by
        exact mul_nonneg (by positivity) (resolvent_heatKernel_nonneg (by positivity) _))]
    congr 3
    field_simp

private theorem bridgePath_right {r s : ℝ} (hrs : r < s) (x y : Plane)
    (b : C(unitInterval, Plane)) (hb : b 1 = 0) : bridgePath r s x y b s = y := by
  have hθ : Set.projIcc (0 : ℝ) 1 zero_le_one ((s - r) / (s - r)) = 1 := by
    apply Subtype.ext
    simp [Set.projIcc, (sub_pos.2 hrs).ne']
  simp [bridgePath, hθ, hb]

/-- At fixed endpoints the weighted integral of a measurable functional of the
two halves factors through the midpoint law with its deterministic normalizer. -/
public theorem ratio_midpoint_halves {s h : ℝ} (hh : 0 < h) (q : Option Plane) (x y : Plane)
    {F : Path × Path → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ X, midpointInsertion q (s + h) X *
      F (Path.clamp s (s + h) X, Path.clamp (s + h) (s + 2 * h) X)
      ∂bridge s (s + 2 * h) x y) =
      midpointNormalizer h q x y *
        ∫⁻ u, ∫⁻ p, F p ∂((bridge s (s + h) x u).prod (bridge (s + h) (s + 2 * h) u y))
          ∂midpointMeasure h q x y := by
  let c := s + h
  let t := s + 2 * h
  have hsc : s < c := by dsimp [c]; linarith
  have hct : c < t := by dsimp [c, t]; linarith
  let L (X : Path) := (Path.clamp s c X, Path.clamp c t X)
  let Ψ (p : Path × Path) := midpointInsertion q c p.1 * F p
  let J (u : Plane) := Foundations.FeynmanKac.joinDensity s c t x y u
  let B := Foundations.FeynmanKac.halves s c t x y
  have hL : Measurable L := (KPZ.measurable_clamp s c).prodMk (KPZ.measurable_clamp c t)
  have hΨ : Measurable Ψ := ((measurable_midpointInsertion q c).comp measurable_fst).mul hF
  have hB : Measurable B := Foundations.FeynmanKac.measurable_halves s c t x y
  have hJ : Measurable J := Foundations.FeynmanKac.measurable_joinDensity s c t x y
  have hI (X : Path) : midpointInsertion q c (Path.clamp s c X) = midpointInsertion q c X := by
    cases q <;> simp [midpointInsertion, Path.clamp, max_eq_right hsc.le]
  have hmain : (∫⁻ X, midpointInsertion q c X * F (L X) ∂bridge s t x y) =
      ∫⁻ u, J u * ∫⁻ p, Ψ (B (u, p)) ∂(stdBridge.prod stdBridge) := by
    have hrew (X : Path) : midpointInsertion q c X * F (L X) = Ψ (L X) := by
      change midpointInsertion q c X * F (L X) = midpointInsertion q c (Path.clamp s c X) * F (L X)
      rw [hI]
    simp_rw [hrew]
    rw [← lintegral_map hΨ hL]
    change (∫⁻ p, Ψ p ∂(bridge s t x y).map L) = _
    rw [Foundations.FeynmanKac.pair_law hsc hct x y, lintegral_map hΨ hB]
    have hmeas : Measurable (fun p => Ψ (B p)) := hΨ.comp hB
    rw [lintegral_prod _ hmeas.aemeasurable]
    exact lintegral_withDensity_eq_lintegral_mul _ hJ hmeas.lintegral_prod_right'
  change (∫⁻ X, midpointInsertion q c X * F (L X) ∂bridge s t x y) = _
  rw [hmain]
  let V (u : Plane) := ∫⁻ p, F (B (u, p)) ∂(stdBridge.prod stdBridge)
  have hV : Measurable V := (hF.comp hB).lintegral_prod_right'
  have hind (u : Plane) :
      V u = ∫⁻ p, F p ∂((bridge s c x u).prod (bridge c t u y)) := by
    have h₁ : Measurable (bridgePath s c x u) :=
      (Foundations.Measurability.measurable_bridgePath s c).comp
        (measurable_const (a := (x, u)) |>.prodMk measurable_id)
    have h₂ : Measurable (bridgePath c t u y) :=
      (Foundations.Measurability.measurable_bridgePath c t).comp
        (measurable_const (a := (u, y)) |>.prodMk measurable_id)
    rw [bridge, bridge, Measure.map_prod_map _ _ h₁ h₂, lintegral_map hF (h₁.prodMap h₂)]
    rfl
  let ins (u : Plane) : ℝ≥0∞ := q.elim 1 (fun p => ENNReal.ofReal (Real.exp (-‖u - p‖ ^ 2 / 2)))
  have hpoint (u : Plane) : (∫⁻ p, Ψ (B (u, p)) ∂(stdBridge.prod stdBridge)) = ins u * V u := by
    have hmeas : Measurable (fun p => F (B (u, p))) := hF.comp (hB.comp measurable_prodMk_left)
    change (∫⁻ p, Ψ (B (u, p)) ∂(stdBridge.prod stdBridge)) =
      ins u * (∫⁻ p, F (B (u, p)) ∂(stdBridge.prod stdBridge))
    rw [← lintegral_const_mul _ hmeas]
    apply lintegral_congr_ae
    have hp := measurePreserving_fst (μ := stdBridge) (ν := stdBridge)
    filter_upwards [hp.quasiMeasurePreserving.ae Foundations.split_bridge_endpoints] with p hp
    have he : (B (u, p)).1 c = u := bridgePath_right hsc x u p.1 hp.2
    cases q <;> simp [Ψ, midpointInsertion, ins, he]
  have hfactor (u : Plane) : J u * ins u =
    midpointNormalizer h q x y *
      ENNReal.ofReal (heatKernel (midpointVariance h q) (u - midpointMean h q x y)) := by
    have h := midpointDensity_factor (s := s) hh q x y u
    cases q <;> simpa [ins, J, c, t] using h
  calc
    _ = ∫⁻ u, midpointNormalizer h q x y *
        (ENNReal.ofReal (heatKernel (midpointVariance h q) (u - midpointMean h q x y)) * V u) := by
      apply lintegral_congr
      intro u
      rw [hpoint, ← mul_assoc, hfactor, mul_assoc]
    _ = _ := by
      have hW : Measurable (fun u => ENNReal.ofReal
          (heatKernel (midpointVariance h q) (u - midpointMean h q x y)) * V u) :=
        (measurable_midpointDensity h q x y).mul hV
      rw [lintegral_const_mul _ hW]
      congr 1
      refine (lintegral_withDensity_eq_lintegral_mul _
        (measurable_midpointDensity h q x y) hV).symm.trans ?_
      exact lintegral_congr hind

end KPZ.Removal
