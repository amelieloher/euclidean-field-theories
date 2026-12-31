module

public import Phi44Eps.Proofs.Foundations.Reversible.PathLaw.GradientMarkov
public import Phi44Eps.Proofs.Foundations.Reversible.Flow.BrownianL2
import Phi44Eps.Proofs.Foundations.Reversible.Flow.Invariance
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Data.Finset.Sort

/-!
# Reversibility of the stationary gradient diffusion on path space

For the Gibbs-started diffusion `dX = -∇Ψ(X) dt + √2 dB` the law of a segment of the path equals the law
of the reversed segment. The finite-dimensional marginals are controlled by the Markov chain formula and
the symmetry of the transition kernels in `L²(gibbs Ψ)`; the path laws are then identified by projective
uniqueness.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal InnerProductSpace

namespace Phi44Eps.Proofs.Reversible.PathLaw

open Phi44Eps.Proofs.Reversible.Flow Phi44Eps.Proofs.Reversible.Wiener

variable {ι : Type*} [Fintype ι]
variable (Ψ : EuclideanSpace ℝ ι → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
  (hess : ∀ x u : EuclideanSpace ℝ ι, -K * ‖u‖ ^ 2 ≤ ⟪u, Energy.hess Ψ x u⟫_ℝ)

/-- The forward segment from time `s` of length `d`, held at its endpoint thereafter. -/
@[expose] def segFwd {F : Type*} [TopologicalSpace F] (s d : ℝ≥0) (γ : C(ℝ≥0, F)) : C(ℝ≥0, F) :=
  γ.comp ⟨fun u => s + min u d, by fun_prop⟩

/-- The same segment read backward, held at its endpoint thereafter. -/
@[expose] def segBwd {F : Type*} [TopologicalSpace F] (s d : ℝ≥0) (γ : C(ℝ≥0, F)) : C(ℝ≥0, F) :=
  γ.comp ⟨fun u => s + d - min u d, by fun_prop⟩

/-- Reversal of the chain integrals at the finitely many times of a sorted list in `[0, d]`. -/
theorem lintegral_cylinder_reversal (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    (hinv : ∀ t, (gradientBrownianKernel Ψ hΨ K hess t).Invariant ν)
    (hrev : ∀ t, (gradientBrownianKernel Ψ hΨ K hess t).IsReversible ν)
    (s d : ℝ≥0) (ts : List ℝ≥0) (hts : ts.Pairwise (· ≤ ·)) (htd : ∀ t ∈ ts, t ≤ d)
    (f : ℝ≥0 → EuclideanSpace ℝ ι → ℝ≥0∞) (hf : ∀ t, Measurable (f t)) :
    ∫⁻ ω, (ts.map fun t => f t (diffState Ψ hΨ K hess (s + t) ω)).prod
        ∂(ν.prod (wienerMeasure ι)) =
      ∫⁻ ω, (ts.map fun t => f t (diffState Ψ hΨ K hess (s + d - t) ω)).prod
        ∂(ν.prod (wienerMeasure ι)) := by
  let κ := gradientBrownianKernel Ψ hΨ K hess
  let items : List (Item (EuclideanSpace ℝ ι)) := ts.map fun t => (s + t, f t)
  have hitems_m : ∀ p ∈ items, Measurable p.2 := by
    intro p hp
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
    exact hf t
  have hitems_s : items.Pairwise (fun p q => p.1 ≤ q.1) := by
    simp only [items, List.pairwise_map]
    exact hts.imp fun h => add_le_add le_rfl h
  have hitems_d : ∀ p ∈ items, p.1 ≤ 2 * s + d := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    have := htd t ht
    calc s + t ≤ s + d := add_le_add le_rfl this
      _ ≤ (s + s) + d := add_le_add le_add_self le_rfl
      _ = 2 * s + d := by rw [two_mul]
  have hrefl_m : ∀ p ∈ reflect (2 * s + d) items, Measurable p.2 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_reflect.mp hp
    exact hitems_m q hq
  have hL := lintegral_cylinderFn Ψ hΨ K hess ν hinv items.length items rfl hitems_m hitems_s
  have hR := lintegral_cylinderFn Ψ hΨ K hess ν hinv (reflect (2 * s + d) items).length
    (reflect (2 * s + d) items) rfl hrefl_m (pairwise_reflect hitems_s)
  have hrefl := lintegral_itemOps_reflect κ hrev (2 * s + d) items hitems_m hitems_s hitems_d
  have e1 : ∀ ω, cylinderFn Ψ hΨ K hess items ω =
      (ts.map fun t => f t (diffState Ψ hΨ K hess (s + t) ω)).prod := by
    intro ω
    simp [cylinderFn, items, List.map_map, Function.comp_def]
  have e2 : ∀ ω, cylinderFn Ψ hΨ K hess (reflect (2 * s + d) items) ω =
      (ts.map fun t => f t (diffState Ψ hΨ K hess (s + d - t) ω)).prod := by
    intro ω
    have : ∀ t ∈ ts, 2 * s + d - (s + t) = s + d - t := by
      intro t ht
      have htd' := htd t ht
      apply NNReal.eq
      have h1 : s + t ≤ 2 * s + d := by
        calc s + t ≤ s + d := add_le_add le_rfl htd'
          _ ≤ (s + s) + d := add_le_add le_add_self le_rfl
          _ = 2 * s + d := by rw [two_mul]
      have h2 : t ≤ s + d := htd'.trans le_add_self
      rw [NNReal.coe_sub h1, NNReal.coe_sub h2]
      push_cast
      ring
    simp only [cylinderFn, reflect, items, List.map_reverse, List.prod_reverse, List.map_map,
      Function.comp_def]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    rw [this t ht]
  simp_rw [e1] at hL
  simp_rw [e2] at hR
  rw [hL, hrefl, ← hR]

theorem lintegral_finset_reversal (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    (hinv : ∀ t, (gradientBrownianKernel Ψ hΨ K hess t).Invariant ν)
    (hrev : ∀ t, (gradientBrownianKernel Ψ hΨ K hess t).IsReversible ν)
    (s d : ℝ≥0) (J : Finset ℝ≥0) (hJ : ∀ t ∈ J, t ≤ d)
    (f : ℝ≥0 → EuclideanSpace ℝ ι → ℝ≥0∞) (hf : ∀ t, Measurable (f t)) :
    ∫⁻ ω, ∏ t ∈ J, f t (diffState Ψ hΨ K hess (s + t) ω) ∂(ν.prod (wienerMeasure ι)) =
      ∫⁻ ω, ∏ t ∈ J, f t (diffState Ψ hΨ K hess (s + d - t) ω)
        ∂(ν.prod (wienerMeasure ι)) := by
  have h := lintegral_cylinder_reversal Ψ hΨ K hess ν hinv hrev s d (J.sort (· ≤ ·))
    (Finset.pairwise_sort J (· ≤ ·)) (fun t ht => hJ t ((Finset.mem_sort _).mp ht)) f hf
  have hp : ∀ g : ℝ≥0 → ℝ≥0∞, ((J.sort (· ≤ ·)).map g).prod = ∏ t ∈ J, g t := by
    intro g
    rw [← Finset.prod_map_toList J g]
    exact ((Finset.sort_perm_toList J (· ≤ ·)).map g).prod_eq
  simpa only [hp (fun t => f t (diffState Ψ hΨ K hess (s + t) _)),
    hp (fun t => f t (diffState Ψ hΨ K hess (s + d - t) _))] using h

/-- Pointwise indicator of a rectangle as a product. -/
theorem indicator_pi_eq_prod {I : Type*} [Fintype I] {E : Type*} (A : I → Set E) (y : I → E) :
    (Set.pi univ A).indicator (1 : (I → E) → ℝ≥0∞) y = ∏ i, (A i).indicator (1 : E → ℝ≥0∞) (y i) := by
  classical
  by_cases h : ∀ i, y i ∈ A i
  · rw [Set.indicator_of_mem (by simpa using h)]
    refine (Finset.prod_eq_one fun i _ => ?_).symm
    rw [Set.indicator_of_mem (h i)]
    rfl
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [Set.indicator_of_notMem (by simpa using ⟨i, hi⟩)]
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    rw [Set.indicator_of_notMem hi]

/-- The path of the diffusion. -/
@[expose] noncomputable def diffPath (ω : EuclideanSpace ℝ ι × WienerPath ι) :
    C(ℝ≥0, EuclideanSpace ℝ ι) :=
  gradientDiffusionPath Ψ hΨ K hess ω.1 (Real.sqrt 2 • ω.2)

theorem measurable_diffPath : Measurable (diffPath Ψ hΨ K hess (ι := ι)) :=
  ContinuousMap.measurable_iff_eval.2 fun t => measurable_diffState Ψ hΨ K hess t

/-- Grouping the factors of a rectangle by the clipped time. -/
theorem prod_group {E : Type*} (I : Finset ℝ≥0) (d : ℝ≥0) (A : ↥I → Set E) (Y : ℝ≥0 → E) :
    ∏ i : ↥I, (A i).indicator (1 : E → ℝ≥0∞) (Y (min (i : ℝ≥0) d)) =
      ∏ v ∈ (Finset.univ : Finset ↥I).image (fun i : ↥I => min (i : ℝ≥0) d),
        (fun y => ∏ i ∈ (Finset.univ : Finset ↥I).filter (fun i : ↥I => min (i : ℝ≥0) d = v),
          (A i).indicator (1 : E → ℝ≥0∞) y) (Y v) := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset ↥I))
    (g := fun i : ↥I => min (i : ℝ≥0) d)
    (t := (Finset.univ : Finset ↥I).image (fun i : ↥I => min (i : ℝ≥0) d))
    (fun i hi => Finset.mem_image_of_mem _ hi)]
  refine Finset.prod_congr rfl fun v _ => ?_
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

/-- Rectangles have the same mass under the forward and the backward segments. -/
theorem rect_mass_eq (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    (hinv : ∀ t, (gradientBrownianKernel Ψ hΨ K hess t).Invariant ν)
    (hrev : ∀ t, (gradientBrownianKernel Ψ hΨ K hess t).IsReversible ν)
    (s d : ℝ≥0) (I : Finset ℝ≥0) (A : ↥I → Set (EuclideanSpace ℝ ι))
    (hA : ∀ i, MeasurableSet (A i)) :
    ∫⁻ ω, ∏ i : ↥I, (A i).indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞)
        (diffState Ψ hΨ K hess (s + min (i : ℝ≥0) d) ω) ∂(ν.prod (wienerMeasure ι)) =
      ∫⁻ ω, ∏ i : ↥I, (A i).indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞)
        (diffState Ψ hΨ K hess (s + d - min (i : ℝ≥0) d) ω) ∂(ν.prod (wienerMeasure ι)) := by
  classical
  let J := (Finset.univ : Finset ↥I).image (fun i : ↥I => min (i : ℝ≥0) d)
  let f : ℝ≥0 → EuclideanSpace ℝ ι → ℝ≥0∞ := fun v y =>
    ∏ i ∈ (Finset.univ : Finset ↥I).filter (fun i : ↥I => min (i : ℝ≥0) d = v),
      (A i).indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞) y
  have hf : ∀ v, Measurable (f v) := fun v =>
    Finset.measurable_prod _ fun i _ => measurable_one.indicator (hA i)
  have hJ : ∀ t ∈ J, t ≤ d := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact min_le_right _ _
  have h := lintegral_finset_reversal Ψ hΨ K hess ν hinv hrev s d J hJ f hf
  have e1 : ∀ ω, ∏ i : ↥I, (A i).indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞)
        (diffState Ψ hΨ K hess (s + min (i : ℝ≥0) d) ω) =
      ∏ t ∈ J, f t (diffState Ψ hΨ K hess (s + t) ω) := fun ω =>
    prod_group I d A (fun v => diffState Ψ hΨ K hess (s + v) ω)
  have e2 : ∀ ω, ∏ i : ↥I, (A i).indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞)
        (diffState Ψ hΨ K hess (s + d - min (i : ℝ≥0) d) ω) =
      ∏ t ∈ J, f t (diffState Ψ hΨ K hess (s + d - t) ω) := fun ω =>
    prod_group I d A (fun v => diffState Ψ hΨ K hess (s + d - v) ω)
  simp_rw [e1, e2]
  exact h

theorem map_rect_eq (m : Measure (EuclideanSpace ℝ ι × WienerPath ι)) [IsProbabilityMeasure m]
    (I : Finset ℝ≥0) (τ : ↥I → ℝ≥0) (A : ↥I → Set (EuclideanSpace ℝ ι))
    (hA : ∀ i, MeasurableSet (A i)) :
    (m.map (fun ω (i : ↥I) => diffState Ψ hΨ K hess (τ i) ω)) (Set.pi univ A) =
      ∫⁻ ω, ∏ i : ↥I, (A i).indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞)
        (diffState Ψ hΨ K hess (τ i) ω) ∂m := by
  have hΞ : Measurable (fun ω (i : ↥I) => diffState Ψ hΨ K hess (τ i) ω) :=
    measurable_pi_iff.2 fun i => measurable_diffState Ψ hΨ K hess (τ i)
  rw [Measure.map_apply hΞ (MeasurableSet.univ_pi hA), ← lintegral_indicator_one
    (hΞ (MeasurableSet.univ_pi hA))]
  refine lintegral_congr fun ω => ?_
  have := indicator_pi_eq_prod A (fun i => diffState Ψ hΨ K hess (τ i) ω)
  rw [← this]
  rfl

/-- Reversibility of the segment law of the stationary diffusion. -/
theorem diffLaw_segment_reversal (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    (hinv : ∀ t, (gradientBrownianKernel Ψ hΨ K hess t).Invariant ν)
    (hrev : ∀ t, (gradientBrownianKernel Ψ hΨ K hess t).IsReversible ν) (s d : ℝ≥0) :
    ((ν.prod (wienerMeasure ι)).map (diffPath Ψ hΨ K hess)).map (segFwd s d) =
      ((ν.prod (wienerMeasure ι)).map (diffPath Ψ hΨ K hess)).map (segBwd s d) := by
  classical
  let m := ν.prod (wienerMeasure ι)
  have hF : Measurable (segFwd (F := EuclideanSpace ℝ ι) s d) :=
    (ContinuousMap.continuous_precomp
      (⟨fun u => s + min u d, by fun_prop⟩ : C(ℝ≥0, ℝ≥0))).measurable
  have hB : Measurable (segBwd (F := EuclideanSpace ℝ ι) s d) :=
    (ContinuousMap.continuous_precomp
      (⟨fun u => s + d - min u d, by fun_prop⟩ : C(ℝ≥0, ℝ≥0))).measurable
  have hcoe : Measurable (fun γ : WienerPath ι => (γ : ℝ≥0 → EuclideanSpace ℝ ι)) :=
    measurable_pi_iff.2 fun t => (continuous_eval_const t).measurable
  have hD := measurable_diffPath Ψ hΨ K hess (ι := ι)
  apply Wiener.ext_of_map_coe
  refine (IsProjectiveLimit.unique (P := fun I =>
    (((m.map (diffPath Ψ hΨ K hess)).map (segFwd s d)).map
      (fun γ : WienerPath ι => (γ : ℝ≥0 → EuclideanSpace ℝ ι))).map I.restrict)
    (fun I => rfl) ?_)
  intro I
  have e1 : (((m.map (diffPath Ψ hΨ K hess)).map (segFwd s d)).map
      (fun γ : WienerPath ι => (γ : ℝ≥0 → EuclideanSpace ℝ ι))).map I.restrict =
      m.map (fun ω (i : ↥I) => diffState Ψ hΨ K hess (s + min (i : ℝ≥0) d) ω) := by
    rw [Measure.map_map hcoe hF, Measure.map_map (Finset.measurable_restrict I) (hcoe.comp hF),
      Measure.map_map ((Finset.measurable_restrict I).comp (hcoe.comp hF)) hD]
    rfl
  have e2 : (((m.map (diffPath Ψ hΨ K hess)).map (segBwd s d)).map
      (fun γ : WienerPath ι => (γ : ℝ≥0 → EuclideanSpace ℝ ι))).map I.restrict =
      m.map (fun ω (i : ↥I) => diffState Ψ hΨ K hess (s + d - min (i : ℝ≥0) d) ω) := by
    rw [Measure.map_map hcoe hB, Measure.map_map (Finset.measurable_restrict I) (hcoe.comp hB),
      Measure.map_map ((Finset.measurable_restrict I).comp (hcoe.comp hB)) hD]
    rfl
  refine e2.trans (Eq.trans ?_ e1.symm)
  have hΞ1 : Measurable (fun ω (i : ↥I) => diffState Ψ hΨ K hess (s + min (i : ℝ≥0) d) ω) :=
    measurable_pi_iff.2 fun i => measurable_diffState Ψ hΨ K hess _
  have hΞ2 : Measurable (fun ω (i : ↥I) => diffState Ψ hΨ K hess (s + d - min (i : ℝ≥0) d) ω) :=
    measurable_pi_iff.2 fun i => measurable_diffState Ψ hΨ K hess _
  have : IsProbabilityMeasure (m.map (fun ω (i : ↥I) =>
      diffState Ψ hΨ K hess (s + d - min (i : ℝ≥0) d) ω)) :=
    (Measure.isProbabilityMeasure_map_iff hΞ2.aemeasurable).2 inferInstance
  refine MeasureTheory.ext_of_generate_finite
    (Set.pi Set.univ '' Set.pi Set.univ fun _ : ↥I => {s : Set (EuclideanSpace ℝ ι) | MeasurableSet s})
    generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨A, hA, rfl⟩
    have hA' : ∀ i, MeasurableSet (A i) := fun i => hA i (Set.mem_univ i)
    rw [map_rect_eq Ψ hΨ K hess m I _ A hA', map_rect_eq Ψ hΨ K hess m I _ A hA']
    exact (rect_mass_eq Ψ hΨ K hess ν hinv hrev s d I A hA').symm
  · rw [Measure.map_apply hΞ2 MeasurableSet.univ, Measure.map_apply hΞ1 MeasurableSet.univ]
    simp

end Phi44Eps.Proofs.Reversible.PathLaw
