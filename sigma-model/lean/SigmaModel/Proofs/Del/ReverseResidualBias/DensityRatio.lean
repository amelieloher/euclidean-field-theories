module

public import SigmaModel.Statements.Del.ReverseBias
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Bounding the exponential factor of a transported cut

P2:L3796–3806. Compare the ratio at a point of the source restriction with
its average against the target cutoff, using the oscillation bound.
-/

public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff
open scoped ENNReal

namespace SigmaModel.DelReverseResidualBias

/-- A log-density value bounded above by every value on the cutoff support
up to a given oscillation is bounded by the cutoff average at the same loss. -/
theorem density_ratio_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ψ E : Ω → ℝ} (hi : Integrable ψ μ) (hψ : ∀ᵐ z ∂μ, 0 ≤ ψ z)
    {E₀ δ Z : ℝ} (hZ : 0 < Z) (hm : 1/2 ≤ ∫ z, ψ z ∂μ)
    (hmass : (∫⁻ z, ENNReal.ofReal (ψ z * Real.exp (E z)) ∂μ) = ENNReal.ofReal Z)
    (hosc : ∀ᵐ z ∂μ, 0 < ψ z → E₀ - E z ≤ δ) :
    Real.exp E₀ / Z ≤ 2 * Real.exp δ := by
  let t := Real.exp (E₀ - δ)
  have ht : 0 < t := Real.exp_pos _
  have hi' := hi.const_mul t
  have hcomp : (∫⁻ z, ENNReal.ofReal (t * ψ z) ∂μ) ≤ ENNReal.ofReal Z := by
    rw [← hmass]
    refine lintegral_mono_ae ?_
    filter_upwards [hψ, hosc] with z hz ho
    rcases hz.eq_or_lt with hz | hz
    · rw [← hz, zero_mul, mul_zero]
    · apply ENNReal.ofReal_le_ofReal
      rw [mul_comm (ψ z)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [ho hz])) hz.le
  have hle : t * (∫ z, ψ z ∂μ) ≤ Z := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi' (hψ.mono fun z hz => mul_nonneg ht.le hz),
      integral_const_mul] at hcomp
    exact (ENNReal.ofReal_le_ofReal_iff hZ.le).mp hcomp
  have hhalf := (mul_le_mul_of_nonneg_left hm ht.le).trans hle
  have hhalf' : Real.exp E₀ / 2 ≤ Z * Real.exp δ := by
    calc
      _ = (t * (1/2)) * Real.exp δ := by
        unfold t
        rw [show Real.exp (E₀ - δ) * (1/2) * Real.exp δ =
          (Real.exp (E₀ - δ) * Real.exp δ) / 2 by ring, ← Real.exp_add, sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right hhalf (Real.exp_nonneg _)
  refine (div_le_iff₀ hZ).2 ?_
  linarith

variable {g : Grid} [LinearOrder g.TestLabel]

/-- Bound the exponential ratio on the restricted source support, before multiplying by the
pointwise cutoff. The value bound also applies to the empty collection. -/
theorem transport_exp_le (D : ConditionalData g 2)
    (p : StepData g.X g.Y g.Y g.TestLabel 3)
    {V V' : Config g.Y 3} {F P₀ : Finset g.Y} {Sstar : Config g.Y 3 → Config g.X 3}
    {χ : PassProfile (1/2) 1} {v eps a₀ : ℝ} {T : Config g.X 3 ≃ Config g.X 3}
    (htr : DelRestrictedTransport D p Sstar V V' P₀ F eps v χ T a₀)
    [IsFiniteMeasure (DelJointDraw D p V)] [IsFiniteMeasure (DelJointDraw D p V')]
    (hb : 0 ≤ D.b)
    (hgood : ∀ᵐ z ∂DelJointDraw D p V, (z.1,V) ∈ p.output ∧ p.active ∅ (z.1,V) z.2)
    (hZ₀ : 1/2 ≤ ∫ z, DelJointCut p F (Sstar V) χ v z ∂DelJointDraw D p V)
    (hZ₁ : 1/2 ≤ ∫ z, DelJointCut p F (Sstar V) χ v (T.symm z.1,z.2) ∂DelJointDraw D p V') :
    ∀ z : Config g.X 3 × p.Collection, (z.1,V) ∈ p.output → p.active ∅ (z.1,V) z.2 →
      0 < DelJointCut p F (Sstar V) χ v z →
      Real.exp (a₀ + D.b * DelTransportIncrement D p V V' T z) /
        (∫ w, DelJointCut p F (Sstar V) χ v w ∂DelJointDraw D p V) ≤
        2 * Real.exp (D.b * (eps / 16)) := by
  obtain ⟨hTm, hIm, hψ, hinc, -, -, hmap, hosc⟩ := htr
  let Ω := Config g.X 3 × p.Collection
  let move (z : Ω) := (T z.1,z.2)
  let back (z : Ω) := (T.symm z.1,z.2)
  have hmove : Measurable move := (hTm.comp measurable_fst).prodMk measurable_snd
  have hback : Measurable back := (hIm.comp measurable_fst).prodMk measurable_snd
  let ψ := DelJointCut p F (Sstar V) χ v
  let Ψ (z : Ω) := ψ (back z)
  let E (z : Ω) := a₀ + D.b * DelTransportIncrement D p V V' T z
  let ρ := DelJointDraw D p V
  let ρ' := DelJointDraw D p V'
  let Λ := ρ.withDensity (fun z => ENNReal.ofReal (ψ z))
  let Z := ∫ z, ψ z ∂ρ
  have hψb (z : Ω) : 0 ≤ ψ z ∧ ψ z ≤ 1 := by
    unfold ψ DelJointCut
    split
    · exact ⟨Finset.prod_nonneg fun _ _ => (χ.bounds _).1,
        Finset.prod_le_one₀ (fun _ _ => (χ.bounds _).1) (fun _ _ => (χ.bounds _).2)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hi : Integrable ψ ρ := Integrable.of_bound hψ.aestronglyMeasurable 1
    (.of_forall fun z => by rw [Real.norm_of_nonneg (hψb z).1]; exact (hψb z).2)
  have hi' : Integrable Ψ ρ' := Integrable.of_bound (hψ.comp hback).aestronglyMeasurable 1
    (.of_forall fun z => by rw [Real.norm_of_nonneg (hψb (back z)).1]; exact (hψb (back z)).2)
  have hback' : (Λ.map move).map back = Λ := by
    rw [Measure.map_map hback hmove]
    have e : back ∘ move = id := by funext z; simp [back, move]
    rw [e, Measure.map_id]
  have hgoodΛ : ∀ᵐ z ∂Λ, (z.1,V) ∈ p.output ∧ p.active ∅ (z.1,V) z.2 :=
    (withDensity_absolutelyContinuous _ _).ae_le hgood
  have htr' : Λ.map move = ρ'.withDensity (fun z => ENNReal.ofReal (Ψ z * Real.exp (E (back z)))) :=
    hmap
  let good (z : Ω) := (z.1,V) ∈ p.output ∧ p.active ∅ (z.1,V) z.2
  have htarget : ∀ᵐ z ∂ρ', 0 < Ψ z → good (back z) := by
    have ha : ∀ᵐ z ∂Λ.map move, good (back z) :=
      ae_of_ae_map hback.aemeasurable (by rw [hback']; exact hgoodΛ)
    have hm : Measurable (fun z => Ψ z * Real.exp (E (back z))) :=
      (hψ.comp hback).mul (((((hinc.comp hback).const_mul _).const_add _)).exp)
    rw [htr', ae_withDensity_iff hm.ennreal_ofReal] at ha
    exact ha.mono fun _ hz hpos => hz (ENNReal.ofReal_pos.mpr (mul_pos hpos (Real.exp_pos _))).ne'
  have hmass : ∫⁻ z, ENNReal.ofReal (Ψ z * Real.exp (E (back z))) ∂ρ' = ENNReal.ofReal Z := by
    have hu : (Λ.map move) Set.univ = Λ Set.univ := by
      rw [Measure.map_apply hmove MeasurableSet.univ, Set.preimage_univ]
    rw [htr', withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    rw [hu]
    unfold Λ Z
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun z => (hψb z).1)]
  intro z hzout hzact hz
  refine density_ratio_le ρ' hi' (.of_forall fun y => (hψb (back y)).1)
    (lt_of_lt_of_le (by norm_num) (show (1/2 : ℝ) ≤ Z from hZ₀))
    hZ₁ hmass ?_
  filter_upwards [htarget] with y hyv hy
  obtain ⟨hyout, hyact⟩ := hyv hy
  have h := hosc z (back y) hz hy hzout hyout hzact hyact
  have hh := mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp h).1 hb
  unfold E
  linarith

end SigmaModel.DelReverseResidualBias
