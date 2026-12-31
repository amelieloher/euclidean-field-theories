module

public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Invariance for the preconditioned Hamiltonian step

The splitting maps for the position and momentum equations are shears of phase
space. Each preserves product Lebesgue measure. Under convergence of the
approximate maps, the pushforward of Lebesgue measure is bounded by Lebesgue
measure. For a finite invariant density this inequality gives equality.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44.Proofs.Link

/-- A position-dependent translation of the momentum coordinate preserves product measure. -/
theorem measurePreserving_kick {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [AddGroup B] [MeasurableAdd₂ B]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν] [ν.IsAddLeftInvariant]
    {g : A → B} (hg : Measurable g) :
    MeasurePreserving (fun p : A × B => (p.1, g p.1 + p.2)) (μ.prod ν) (μ.prod ν) :=
  (MeasurePreserving.id μ).skew_product ((hg.comp measurable_fst).add measurable_snd)
    (Eventually.of_forall fun x => map_add_left_eq_self ν (g x))

/-- A momentum-dependent translation of the position coordinate preserves product measure. -/
theorem measurePreserving_drift {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [AddGroup A] [MeasurableAdd₂ A]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν] [μ.IsAddLeftInvariant]
    {g : B → A} (hg : Measurable g) :
    MeasurePreserving (fun p : A × B => (g p.2 + p.1, p.2)) (μ.prod ν) (μ.prod ν) := by
  exact Measure.measurePreserving_swap.comp
    ((measurePreserving_kick ν μ hg).comp Measure.measurePreserving_swap)

/-- A measurable pointwise limit of measure-preserving maps cannot increase an
outer regular measure. For each open set, use the union of the sets of points
whose approximate images are in the open set for every sufficiently large index. -/
theorem map_le_of_tendsto_measurePreserving {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] (μ : Measure A) [μ.OuterRegular]
    {F : A → A} (hF : Measurable F) {Fₙ : ℕ → A → A}
    (hₙ : ∀ n, MeasurePreserving (Fₙ n) μ μ) (hlim : ∀ x, Tendsto (Fₙ · x) atTop (𝓝 (F x))) :
    μ.map F ≤ μ := by
  have hopen (U : Set A) (hU : IsOpen U) : μ.map F U ≤ μ U := by
    let B (n : ℕ) := ⋂ k : ℕ, ⋂ _ : n ≤ k, Fₙ k ⁻¹' U
    have hm : Monotone B := by
      intro i j hij x hx
      simp only [B, mem_iInter, mem_preimage] at hx ⊢
      exact fun k hjk => hx k (hij.trans hjk)
    rw [Measure.map_apply hF hU.measurableSet]
    calc
      _ ≤ μ (⋃ n, B n) := measure_mono fun x hx => by
        obtain ⟨n, hn⟩ := eventually_atTop.mp ((hlim x).eventually (hU.mem_nhds hx))
        exact mem_iUnion.mpr ⟨n, mem_iInter.mpr fun k => mem_iInter.mpr fun hnk => hn k hnk⟩
      _ = ⨆ n, μ (B n) := hm.measure_iUnion
      _ ≤ μ U := by
        refine iSup_le fun n => ?_
        have hsub : B n ⊆ Fₙ n ⁻¹' U :=
          fun x hx => mem_iInter.mp (mem_iInter.mp hx n) le_rfl
        calc
          _ ≤ μ (Fₙ n ⁻¹' U) := measure_mono hsub
          _ = μ U := by rw [← Measure.map_apply (hₙ n).measurable hU.measurableSet, (hₙ n).map_eq]
  refine Measure.le_iff.mpr fun s _ => ?_
  rw [s.measure_eq_iInf_isOpen μ]
  exact le_iInf fun U => le_iInf fun hsU => le_iInf fun hU =>
    (measure_mono hsU).trans (hopen U hU)

/-- A map that preserves a density pointwise and does not increase its reference
measure preserves the probability measure with that density. -/
theorem measurePreserving_withDensity_of_map_le {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {F : A → A} (hF : Measurable F) (hbase : μ.map F ≤ μ)
    {w : A → ℝ≥0∞} (hw : Measurable w) [IsProbabilityMeasure (μ.withDensity w)]
    (hInv : ∀ x, w (F x) = w x) :
    MeasurePreserving F (μ.withDensity w) (μ.withDensity w) := by
  refine ⟨hF, Measure.eq_of_le_of_isProbabilityMeasure ?_⟩
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.map_apply hF hs, withDensity_apply _ (hF hs), withDensity_apply _ hs]
  let g : A → ℝ≥0∞ := s.indicator w
  have hg : Measurable g := hw.indicator hs
  rw [← lintegral_indicator (hF hs), ← lintegral_indicator hs]
  have hgF (x : A) : (F ⁻¹' s).indicator w x = g (F x) := by
    by_cases h : F x ∈ s
    · simp [g, Set.indicator_of_mem, h, hInv]
    · simp [g, Set.indicator_of_notMem, h]
  simp_rw [hgF]
  rw [← lintegral_map hg hF]
  exact lintegral_mono' hbase le_rfl

end Phi44.Proofs.Link
