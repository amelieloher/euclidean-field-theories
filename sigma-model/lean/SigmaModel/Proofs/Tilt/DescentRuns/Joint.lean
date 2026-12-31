module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Joint laws of a past and a draw (for `TiltDescentRuns`, P2:L5615–5621)

A joint law `law (X, Z) = law X ⊗ κ` is kept under a change of density which is read from `X`,
and under a map of the past together with a map of the draw.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.TiltDescentRuns

variable {Ω α β γ δ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] [MeasurableSpace δ]

/-- A density which is a function of the past does not change the conditional law of the draw. -/
theorem map_pair_withDensity (μ : Measure Ω) [SFinite μ] {X : Ω → α} {Z : Ω → β}
    (hX : Measurable X) (hZ : Measurable Z) (κ : Kernel α β) [IsSFiniteKernel κ]
    (h : μ.map (fun ω => (X ω, Z ω)) = μ.map X ⊗ₘ κ) {w : α → ℝ≥0∞} (hw : Measurable w) :
    (μ.withDensity fun ω => w (X ω)).map (fun ω => (X ω, Z ω)) =
      (μ.withDensity fun ω => w (X ω)).map X ⊗ₘ κ := by
  have hXZ : Measurable fun ω => (X ω, Z ω) := hX.prodMk hZ
  have h1 : (μ.withDensity fun ω => w (X ω)).map X = (μ.map X).withDensity w := by
    ext B hB
    rw [Measure.map_apply hX hB, withDensity_apply _ (hX hB), withDensity_apply _ hB,
      setLIntegral_map hB hw hX]
  ext A hA
  rw [Measure.map_apply hXZ hA, withDensity_apply _ (hXZ hA), h1, Measure.compProd_apply hA,
    lintegral_withDensity_eq_lintegral_mul _ hw (Kernel.measurable_kernel_prodMk_left hA)]
  have h2 : ∫⁻ ω in (fun ω => (X ω, Z ω)) ⁻¹' A, w (X ω) ∂μ =
      ∫⁻ p in A, w p.1 ∂μ.map (fun ω => (X ω, Z ω)) :=
    (setLIntegral_map (f := fun p : α × β => w p.1) hA (hw.comp measurable_fst) hXZ).symm
  have hF : Measurable (A.indicator fun p : α × β => w p.1) :=
    (hw.comp measurable_fst).indicator hA
  rw [h2, h, ← lintegral_indicator hA, Measure.lintegral_compProd hF]
  refine lintegral_congr fun a => ?_
  have hA' : MeasurableSet (Prod.mk a ⁻¹' A : Set β) := measurable_prodMk_left hA
  change _ = w a * κ a (Prod.mk a ⁻¹' A)
  rw [← lintegral_indicator_const hA']
  rfl

/-- Maps of the past and of the draw, when the image of the draw has a kernel which is read from
the image of the past. -/
theorem map_pair_push (μ : Measure Ω) [SFinite μ] {X : Ω → α} {Z : Ω → β}
    (hX : Measurable X) (hZ : Measurable Z) (κ : Kernel α β) [IsSFiniteKernel κ]
    (h : μ.map (fun ω => (X ω, Z ω)) = μ.map X ⊗ₘ κ) {g : α → γ} (hg : Measurable g)
    {f : α × β → δ} (hf : Measurable f) (η : Kernel γ δ) [IsSFiniteKernel η]
    (hk : ∀ᵐ a ∂μ.map X, (κ a).map (fun b => f (a, b)) = η (g a)) :
    μ.map (fun ω => (g (X ω), f (X ω, Z ω))) = μ.map (fun ω => g (X ω)) ⊗ₘ η := by
  have hXZ : Measurable fun ω => (X ω, Z ω) := hX.prodMk hZ
  have hΦ : Measurable fun p : α × β => (g p.1, f p) := (hg.comp measurable_fst).prodMk hf
  have h1 : μ.map (fun ω => (g (X ω), f (X ω, Z ω))) =
      (μ.map X ⊗ₘ κ).map (fun p => (g p.1, f p)) := by
    rw [← h, Measure.map_map hΦ hXZ]
    rfl
  have h2 : μ.map (fun ω => g (X ω)) = (μ.map X).map g := (Measure.map_map hg hX).symm
  ext A hA
  rw [h1, h2, Measure.map_apply hΦ hA, Measure.compProd_apply (hΦ hA),
    Measure.compProd_apply hA, lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hg]
  refine lintegral_congr_ae ?_
  filter_upwards [hk] with a ha
  rw [← ha, Measure.map_apply (f := fun b => f (a, b)) (hf.comp measurable_prodMk_left)
    (measurable_prodMk_left hA)]
  rfl

end SigmaModel.TiltDescentRuns
