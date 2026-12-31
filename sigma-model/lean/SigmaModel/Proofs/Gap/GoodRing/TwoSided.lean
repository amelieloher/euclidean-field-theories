module

public import SigmaModel.Statements.Bg.Laws.TotalVariation
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The two bad-side tests for a density against a product law

The measure-theoretic core of GapBadSide (P2:L5982–5986). If `h` is the density of a
joint probability `μ` with respect to the product `ν₁ × ν₂` of its marginals, then the
points with `h > 2`, or whose section has `ν₂ {h < 1/2} > 1/32`, have `μ`-mass at most
`66` times the total variation distance of `μ` and `ν₁ × ν₂`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapBadSide

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem sub_le_tv {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω) {A : Set Ω}
    (hA : MeasurableSet A) : μ A - ν A ≤ Bg.tv μ ν ∧ ν A - μ A ≤ Bg.tv μ ν := by
  have h : (μ A - ν A) + (ν A - μ A) ≤ Bg.tv μ ν :=
    le_iSup₂ (f := fun B (_ : MeasurableSet B) => (μ B - ν B) + (ν B - μ B)) A hA
  exact ⟨le_self_add.trans h, le_add_self.trans h⟩

/-- Upper test: the set where the density exceeds two has mass at most twice the distance. -/
theorem measure_two_lt_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] {h : Ω → ℝ≥0∞} (hh : Measurable h)
    [IsFiniteMeasure (ν.withDensity h)] :
    ν.withDensity h {x | 2 < h x} ≤ 2 * Bg.tv (ν.withDensity h) ν := by
  set μ := ν.withDensity h
  set A := {x | 2 < h x}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hh
  have h2 : 2 * ν A ≤ μ A := by
    rw [show μ A = ∫⁻ x in A, h x ∂ν from withDensity_apply _ hA, ← setLIntegral_const]
    exact setLIntegral_mono hh fun x hx => le_of_lt hx
  have h1 : ν A ≤ μ A - ν A := by
    refine ENNReal.le_sub_of_add_le_left (measure_ne_top _ _) ?_
    rwa [← two_mul]
  calc μ A = (μ A - ν A) + ν A :=
        (tsub_add_cancel_of_le (le_trans (by
          rw [two_mul]; exact le_self_add) h2)).symm
    _ ≤ (μ A - ν A) + (μ A - ν A) := add_le_add le_rfl h1
    _ ≤ 2 * Bg.tv μ ν := by
      rw [two_mul]
      exact add_le_add (sub_le_tv μ ν hA).1 (sub_le_tv μ ν hA).1

/-- Both tests together (P2:L5984). -/
theorem measure_bad_le (ν₁ : Measure α) (ν₂ : Measure β) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] {h : α × β → ℝ≥0∞} (hh : Measurable h)
    [IsProbabilityMeasure ((ν₁.prod ν₂).withDensity h)]
    (hfst : ((ν₁.prod ν₂).withDensity h).fst = ν₁) :
    MeasurableSet {p : α × β | 2 < h p ∨ 1 / 32 < ν₂ {b | h (p.1, b) < 1 / 2}} ∧
      (ν₁.prod ν₂).withDensity h
          {p : α × β | 2 < h p ∨ 1 / 32 < ν₂ {b | h (p.1, b) < 1 / 2}} ≤
        66 * Bg.tv ((ν₁.prod ν₂).withDensity h) (ν₁.prod ν₂) := by
  set ν := ν₁.prod ν₂
  set μ := ν.withDensity h
  have hlow : MeasurableSet {p : α × β | h p < 1 / 2} := measurableSet_lt hh measurable_const
  set B := {a : α | 1 / 32 < ν₂ {b | h (a, b) < 1 / 2}}
  have hB : MeasurableSet B :=
    measurableSet_lt measurable_const (measurable_measure_prodMk_left hlow)
  have hA : MeasurableSet {p : α × β | 2 < h p} := measurableSet_lt measurable_const hh
  have hset : {p : α × β | 2 < h p ∨ 1 / 32 < ν₂ {b | h (p.1, b) < 1 / 2}} =
      {p | 2 < h p} ∪ Prod.fst ⁻¹' B := rfl
  refine ⟨hset ▸ hA.union (measurable_fst hB), ?_⟩
  set E := Prod.fst ⁻¹' B ∩ {p : α × β | h p < 1 / 2}
  have hE : MeasurableSet E := (measurable_fst hB).inter hlow
  have hνE : (1 / 32) * ν₁ B ≤ ν E := by
    rw [show ν E = ∫⁻ a, ν₂ (Prod.mk a ⁻¹' E) ∂ν₁ from Measure.prod_apply hE,
      ← setLIntegral_const]
    refine le_trans (setLIntegral_mono (measurable_measure_prodMk_left hE) fun a ha => ?_)
      (setLIntegral_le_lintegral B _)
    have : Prod.mk a ⁻¹' E = {b | h (a, b) < 1 / 2} := by
      ext b
      exact ⟨fun hb => hb.2, fun hb => ⟨ha, hb⟩⟩
    rw [this]
    exact le_of_lt ha
  have hμE : μ E ≤ (1 / 2) * ν E := by
    rw [show μ E = ∫⁻ x in E, h x ∂ν from withDensity_apply _ hE, ← setLIntegral_const]
    exact setLIntegral_mono measurable_const fun x hx => le_of_lt hx.2
  have hhalf : (1 / 2 : ℝ≥0∞) * ν E + (1 / 2) * ν E = ν E := by
    rw [← add_mul, one_div, ENNReal.inv_two_add_inv_two, one_mul]
  have hE2 : (1 / 2) * ν E ≤ Bg.tv μ ν := by
    refine le_trans ?_ (sub_le_tv μ ν hE).2
    refine ENNReal.le_sub_of_add_le_left (measure_ne_top _ _) ?_
    exact (add_le_add hμE le_rfl).trans hhalf.le
  have hB2 : ν₁ B ≤ 64 * Bg.tv μ ν := by
    have h64 : (64 : ℝ≥0∞) * ((1 / 2) * ((1 / 32) * ν₁ B)) = ν₁ B := by
      have : (64 : ℝ≥0∞) = 2 * 32 := by norm_num
      rw [this, one_div, one_div, mul_assoc, ← mul_assoc (32 : ℝ≥0∞) 2⁻¹,
        mul_comm (32 : ℝ≥0∞) 2⁻¹, mul_assoc (2⁻¹ : ℝ≥0∞) 32,
        ENNReal.mul_inv_cancel_left (by norm_num) (by norm_num),
        ENNReal.mul_inv_cancel_left (by norm_num) (by norm_num)]
    rw [← h64]
    exact mul_le_mul_right ((mul_le_mul_right hνE _).trans hE2) _
  have hfirst : μ (Prod.fst ⁻¹' B) = ν₁ B := by
    rw [← Measure.fst_apply hB]
    exact congrArg (fun m : Measure α => m B) hfst
  calc μ {p : α × β | 2 < h p ∨ 1 / 32 < ν₂ {b | h (p.1, b) < 1 / 2}}
      ≤ μ {p | 2 < h p} + μ (Prod.fst ⁻¹' B) := by
        rw [hset]; exact measure_union_le _ _
    _ ≤ 2 * Bg.tv μ ν + 64 * Bg.tv μ ν :=
        add_le_add (measure_two_lt_le ν hh) (hfirst ▸ hB2)
    _ = 66 * Bg.tv μ ν := by
        rw [← add_mul]; norm_num

end SigmaModel.GapBadSide
