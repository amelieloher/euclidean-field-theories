module

public import SigmaModel.Proofs.Point.FreeHeat.Marginal

/-! Bounded pullback of L² classes for PointFreeGenerator and PointFreeHeatApprox,
L7458–L7463 and survey §3.3. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FreeHeat

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {μ : Measure X} {ν : Measure Y} {r : X → Y} {c : ENNReal}

/-- Reclassify a square-integrable function under a dominated measure. -/
def changeLp (hc : c ≠ ⊤) {ρ : Measure Y} (h : ρ ≤ c • ν) :
    Lp E 2 ν →L[ℂ] Lp E 2 ρ :=
  let L : Lp E 2 ν →L[ℝ] Lp E 2 ρ := Lp.LpToLpOfMeasureLeSMul hc h
  LinearMap.mkContinuous
    { toFun := L
      map_add' := L.map_add
      map_smul' := fun a f => by
        apply Lp.ext
        have ha := Measure.absolutelyContinuous_of_le_smul h
        filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul hc h (a • f),
          Lp.coeFn_LpToLpOfMeasureLeSMul hc h f, Lp.coeFn_smul a (L f),
          ha.ae_eq (Lp.coeFn_smul a f)] with q h₁ h₂ h₃ h₄
        exact h₁.trans (h₄.trans (h₃.trans (congrArg (a • ·) h₂)).symm) }
    ‖L‖ L.le_opNorm

/-- Pullback under a map with bounded marginal density. -/
def pullLp (hr : Measurable r) (hc : c ≠ ⊤) (h : μ.map r ≤ c • ν) :
    Lp E 2 ν →L[ℂ] Lp E 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ r ⟨hr, rfl⟩).toContinuousLinearMap.comp (changeLp hc h)

theorem pullLp_ae (hr : Measurable r) (hc : c ≠ ⊤) (h : μ.map r ≤ c • ν)
    (f : Lp E 2 ν) :
    pullLp hr hc h f =ᵐ[μ] fun q => f (r q) := by
  let hm : MeasurePreserving r μ (μ.map r) := ⟨hr, rfl⟩
  exact (Lp.coeFn_compMeasurePreserving (changeLp hc h f) hm).trans
    (hm.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_LpToLpOfMeasureLeSMul hc h f))

theorem pullLp_norm_le (hr : Measurable r) {a : ℝ} (ha : 0 ≤ a)
    (h : μ.map r ≤ ENNReal.ofReal a • ν) (f : Lp E 2 ν) :
    ‖pullLp hr ENNReal.ofReal_ne_top h f‖ ≤ Real.sqrt a * ‖f‖ := by
  let L : Lp E 2 ν →L[ℝ] Lp E 2 (μ.map r) := Lp.LpToLpOfMeasureLeSMul
    ENNReal.ofReal_ne_top h
  have hL : ‖L‖ ≤ Real.sqrt a := by
    have h' := Lp.norm_LpToLpOfMeasureLeSMul_le (E := E) (p := 2)
      ENNReal.ofReal_ne_top h
    rwa [ENNReal.toReal_ofReal ha, show ((1 / 2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num,
      ← Real.sqrt_eq_rpow] at h'
  change ‖Lp.compMeasurePreserving r ⟨hr, rfl⟩ (L f)‖ ≤ _
  rw [Lp.norm_compMeasurePreserving]
  exact (L.le_opNorm f).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

/-- A fixed counting-measure slice is obtained by a bounded pullback. -/
theorem slice_map_le {J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J] [Countable J]
    [SFinite μ] (j : J) :
    μ.map (fun q => (q, j)) ≤ (1 : ENNReal) • μ.prod Measure.count := by
  rw [one_smul, ← Measure.prod_dirac]
  apply Measure.prod_mono le_rfl
  have he := Measure.restrict_singleton (Measure.count : Measure J) j
  rw [Measure.count_singleton, one_smul] at he
  rw [← he]
  exact Measure.restrict_le_self

def slice {J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J] [Countable J]
    [SFinite μ] (j : J) : Lp E 2 (μ.prod (Measure.count : Measure J)) →L[ℂ] Lp E 2 μ :=
  pullLp (measurable_id.prodMk measurable_const) ENNReal.one_ne_top (slice_map_le j)

theorem slice_ae {J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J] [Countable J]
    [SFinite μ] (j : J) (f : Lp E 2 (μ.prod (Measure.count : Measure J))) :
    slice j f =ᵐ[μ] fun q => f (q, j) :=
  pullLp_ae _ _ _ _

end

end SigmaModel.FreeHeat

