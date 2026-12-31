module

public import KPZ.Defs.Noise
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Restriction of a test function to a region

For a measurable region `D` of space-time and `h ∈ H = L²(ℝ × 𝕋_l)`, `restrictNoise D hD h = 1_D h`
is again in `H`. It vanishes off `D`, is additive over disjoint regions, and `1_{E_n} h → h` in `H`
for an increasing sequence `E_n` with `h = 0` almost everywhere off `⋃ E_n` (dominated
convergence).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology

namespace KPZ.Foundations.NoiseGen

variable {l : ℝ≥0∞}

/-- The test function `h` restricted to a measurable region `D`, `1_D h ∈ H`. -/
noncomputable def restrictNoise (D : Set (ℝ × Plane)) (hD : MeasurableSet D) (h : NoiseSpace l) :
    NoiseSpace l :=
  ((Lp.memLp h).indicator hD).toLp (D.indicator h)

theorem restrictNoise_coeFn (D : Set (ℝ × Plane)) (hD : MeasurableSet D) (h : NoiseSpace l) :
    ⇑(restrictNoise D hD h) =ᵐ[spaceTimeMeasure l] D.indicator h :=
  MemLp.coeFn_toLp _

theorem restrictNoise_vanishes {D S : Set (ℝ × Plane)} (hD : MeasurableSet D) (hDS : D ⊆ S)
    (h : NoiseSpace l) :
    ∀ᵐ p ∂spaceTimeMeasure l, p ∉ S → restrictNoise D hD h p = 0 := by
  filter_upwards [restrictNoise_coeFn D hD h] with p hp hpS
  rw [hp]
  exact Set.indicator_of_notMem (fun hpD => hpS (hDS hpD)) _

theorem restrictNoise_empty (h : NoiseSpace l) :
    restrictNoise ∅ MeasurableSet.empty h = 0 := by
  refine Lp.ext ?_
  filter_upwards [restrictNoise_coeFn ∅ MeasurableSet.empty h, Lp.coeFn_zero ℝ 2 (spaceTimeMeasure l)]
    with p h1 h2
  rw [h1, h2]; simp

theorem restrictNoise_congr {D D' : Set (ℝ × Plane)} (hD : MeasurableSet D)
    (hD' : MeasurableSet D') (hDD' : D = D') (h : NoiseSpace l) :
    restrictNoise D hD h = restrictNoise D' hD' h := by
  subst hDD'
  rfl

theorem restrictNoise_union {D D' : Set (ℝ × Plane)} (hD : MeasurableSet D)
    (hD' : MeasurableSet D') (hdisj : Disjoint D D') (h : NoiseSpace l) :
    restrictNoise (D ∪ D') (hD.union hD') h = restrictNoise D hD h + restrictNoise D' hD' h := by
  refine Lp.ext ?_
  filter_upwards [restrictNoise_coeFn (D ∪ D') (hD.union hD') h, restrictNoise_coeFn D hD h,
    restrictNoise_coeFn D' hD' h,
    Lp.coeFn_add (restrictNoise D hD h) (restrictNoise D' hD' h)] with p h1 h2 h3 h4
  rw [h4, Pi.add_apply, h1, h2, h3, Set.indicator_union_of_disjoint hdisj]

/-- `1_{E_n} h → h` in `H` for an increasing sequence of regions exhausting the support of `h`. -/
theorem tendsto_restrictNoise {E : ℕ → Set (ℝ × Plane)} (hE : ∀ n, MeasurableSet (E n))
    (hmono : Monotone E) (h : NoiseSpace l)
    (hsupp : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ ⋃ n, E n → h p = 0) :
    Tendsto (fun n => restrictNoise (E n) (hE n) h) atTop (𝓝 h) := by
  have hsq : ∀ n, ‖restrictNoise (E n) (hE n) h - h‖ ^ 2 =
      ∫ p, ((E n).indicator h p - h p) ^ 2 ∂spaceTimeMeasure l := by
    intro n
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [restrictNoise_coeFn (E n) (hE n) h,
      Lp.coeFn_sub (restrictNoise (E n) (hE n) h) h] with p h1 h2
    rw [h2, Pi.sub_apply, h1]
    simp [sq]
  have hlim : Tendsto (fun n => ∫ p, ((E n).indicator h p - h p) ^ 2 ∂spaceTimeMeasure l) atTop
      (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := spaceTimeMeasure l)
      (F := fun n p => ((E n).indicator h p - h p) ^ 2) (f := fun _ => (0 : ℝ))
      (fun p => h p ^ 2)
      (fun n => (((Lp.memLp h).indicator (hE n)).aestronglyMeasurable.sub
        (Lp.memLp h).aestronglyMeasurable).pow 2)
      (Lp.memLp h).integrable_sq ?_ ?_
    · simpa using this
    · intro n
      refine Eventually.of_forall fun p => ?_
      by_cases hp : p ∈ E n
      · simp [Set.indicator_of_mem hp]; positivity
      · simp [Set.indicator_of_notMem hp]
    · filter_upwards [hsupp] with p hp
      by_cases hpU : p ∈ ⋃ n, E n
      · obtain ⟨N, hN⟩ := Set.mem_iUnion.1 hpU
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        simp [Set.indicator_of_mem (hmono hn hN)]
      · have hn : ∀ n, p ∉ E n := fun n hn' => hpU (Set.mem_iUnion.2 ⟨n, hn'⟩)
        refine tendsto_const_nhds.congr fun n => ?_
        simp [Set.indicator_of_notMem (hn n), hp hpU]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 := (Real.continuous_sqrt.tendsto 0).comp (hlim.congr (fun n => (hsq n).symm))
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h2

end KPZ.Foundations.NoiseGen
