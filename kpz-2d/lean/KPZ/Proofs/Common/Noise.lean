module

public import KPZ.Defs.Noise
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# White-noise test functions

Restriction is linear and decreases the norm. It agrees almost everywhere
with the indicator of the restriction set times the original function.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

/-- Restriction agrees almost everywhere with multiplication by the indicator. -/
theorem restrictTest_ae {l : ℝ≥0∞} {S : Set (ℝ × Plane)} (hS : MeasurableSet S) (h : NoiseSpace l) :
    (restrictTest S h : ℝ × Plane → ℝ) =ᵐ[spaceTimeMeasure l] S.indicator h := by
  have hm := (Lp.memLp h).indicator hS
  simp only [restrictTest, hm, ↓reduceDIte]
  exact MemLp.coeFn_toLp _

/-- Restriction preserves addition. -/
theorem restrictTest_add {l : ℝ≥0∞} {S : Set (ℝ × Plane)} (hS : MeasurableSet S) (h h' :
  NoiseSpace l) :
    restrictTest S (h + h') = restrictTest S h + restrictTest S h' := by
  refine Lp.ext ?_
  filter_upwards [restrictTest_ae hS (h + h'), restrictTest_ae hS h, restrictTest_ae hS h',
    Lp.coeFn_add h h', Lp.coeFn_add (restrictTest S h) (restrictTest S h')] with p h1 h2 h3 h4 h5
  rw [h5, Pi.add_apply, h1, h2, h3]
  by_cases hp : p ∈ S
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Set.indicator_of_mem hp, h4]
    rfl
  · simp [Set.indicator_of_notMem hp]

/-- Restriction preserves scalar multiplication. -/
theorem restrictTest_smul {l : ℝ≥0∞} {S : Set (ℝ × Plane)} (hS : MeasurableSet S) (c : ℝ) (h :
  NoiseSpace l) :
    restrictTest S (c • h) = c • restrictTest S h := by
  refine Lp.ext ?_
  filter_upwards [restrictTest_ae hS (c • h), restrictTest_ae hS h,
    Lp.coeFn_smul c h, Lp.coeFn_smul c (restrictTest S h)] with p h1 h2 h3 h4
  rw [h4, Pi.smul_apply, h1, h2]
  by_cases hp : p ∈ S
  · simp [Set.indicator_of_mem hp, h3]
  · simp [Set.indicator_of_notMem hp]

/-- Restriction decreases the norm. -/
theorem norm_restrictTest_le {l : ℝ≥0∞} {S : Set (ℝ × Plane)} (hS : MeasurableSet S) (h :
  NoiseSpace l) :
    ‖restrictTest S h‖ ≤ ‖h‖ := by
  have hm := (Lp.memLp h).indicator hS
  have : restrictTest S h = hm.toLp _ := by
    simp only [restrictTest, hm, ↓reduceDIte]
  rw [this, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top h) (eLpNorm_indicator_le _ hS)

/-- Restriction fixes a test vanishing outside the set. -/
theorem restrictTest_eq_of_supported {l : ℝ≥0∞} {S : Set (ℝ × Plane)} (hS : MeasurableSet S)
    {h : NoiseSpace l} (hh : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ S → h p = 0) :
    restrictTest S h = h := by
  apply Lp.ext
  filter_upwards [restrictTest_ae hS h, hh] with p h₁ h₂
  rw [h₁]
  by_cases hp : p ∈ S
  · exact indicator_of_mem hp _
  · rw [indicator_of_notMem hp, h₂ hp]

/-- Restriction vanishes on a test supported in the complement. -/
theorem restrictTest_eq_zero {l : ℝ≥0∞} {R : Set (ℝ × Plane)} (hR : MeasurableSet R)
    {h : NoiseSpace l} (hh : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ Rᶜ → h p = 0) :
    restrictTest R h = 0 := by
  apply Lp.ext
  filter_upwards [restrictTest_ae hR h, hh,
    Lp.coeFn_zero ℝ 2 (spaceTimeMeasure l)] with p hp hzero h0
  rw [hp, h0, Pi.zero_apply]
  by_cases hm : p ∈ R
  · rw [indicator_of_mem hm, hzero (notMem_compl_iff.mpr hm)]
  · exact indicator_of_notMem hm _

/-- Space-time measure is a product of time and restricted spatial volume. -/
theorem spaceTimeMeasure_eq (l : ℝ≥0∞) :
    spaceTimeMeasure l = (volume : Measure ℝ).prod (volume.restrict (cell l)) := by
  rw [spaceTimeMeasure, Measure.volume_eq_prod, ← Measure.restrict_univ (μ := (volume : Measure ℝ)),
    Measure.prod_restrict, Measure.restrict_univ]

end KPZ
