module

public import KPZ.Defs.Heights
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Measurability of the oscillation, periodic heights, laws of heights

* `osc h = sup h - inf h` is measurable on `C(ℝ², ℝ)`: for a continuous `f`, `sSup (range f)` is
  `⨆ n, f (d n)` for a dense sequence `d`, also when `f` is unbounded above (both sides are `0`
  then, as `sSup` of an unbounded set of reals is `0`); then `Measurable.iSup`.
* the set of `l`-periodic heights is closed, hence measurable.
* a finite measure on heights is determined by the laws of `(h (x₁), …, h (x_k))`: the map
  `h ↦ (h (d n))_n` into `ℕ → ℝ` is a continuous injection of a Polish space, hence a measurable
  embedding, and finite measures on `ℕ → ℝ` are determined by their finite-dimensional marginals
  (`MeasureTheory.IsProjectiveLimit.unique`).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace KPZ.Foundations.Tools

theorem sSup_range_eq_iSup (f : Plane → ℝ) (hf : Continuous f) :
    sSup (range f) = ⨆ n, f (denseSeq Plane n) := by
  have hd := denseRange_denseSeq Plane
  by_cases hb : BddAbove (range f)
  · have hb' : BddAbove (range fun n => f (denseSeq Plane n)) :=
      hb.mono (range_comp_subset_range _ _)
    have hle : ∀ x, f x ≤ ⨆ n, f (denseSeq Plane n) := fun x =>
      hd.induction_on x (p := fun x => f x ≤ ⨆ n, f (denseSeq Plane n))
        (isClosed_le hf continuous_const) fun n => le_ciSup hb' n
    exact le_antisymm (csSup_le (range_nonempty f) (by rintro _ ⟨x, rfl⟩; exact hle x))
      (ciSup_le fun n => le_csSup hb ⟨_, rfl⟩)
  · have hb' : ¬ BddAbove (range fun n => f (denseSeq Plane n)) := by
      rintro ⟨C, hC⟩
      refine hb ⟨C, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact hd.induction_on x (p := fun x => f x ≤ C) (isClosed_le hf continuous_const)
        (fun n => hC ⟨n, rfl⟩)
    rw [Real.sSup_of_not_bddAbove hb, Real.iSup_of_not_bddAbove hb']

theorem osc_eq_iSup (h : Height) :
    osc h = (⨆ n, h (denseSeq Plane n)) + ⨆ n, -h (denseSeq Plane n) := by
  have h1 := sSup_range_eq_iSup h h.continuous
  have h2 := sSup_range_eq_iSup (fun x => -h x) h.continuous.neg
  unfold osc
  rw [← h1, ← h2, Real.sInf_def, sub_eq_add_neg]
  rw [← Set.neg_range, neg_neg]

theorem measurable_osc : Measurable fun h : Height => osc h := by
  have : (fun h : Height => osc h) =
      fun h => (⨆ n, h (denseSeq Plane n)) + ⨆ n, -h (denseSeq Plane n) :=
    funext osc_eq_iSup
  rw [this]
  have hev : ∀ n, Measurable fun h : Height => h (denseSeq Plane n) :=
    fun n => (continuous_eval_const _).measurable
  exact (Measurable.iSup hev).add (Measurable.iSup fun n => (hev n).neg)

theorem measurableSet_isPeriodic (l : ℝ≥0∞) : MeasurableSet {h : Height | IsPeriodic l h} := by
  have : {h : Height | IsPeriodic l h} =
      ⋂ a ∈ lattice l, ⋂ x : Plane, {h : Height | h (x + a) = h x} := by
    ext h
    simp [IsPeriodic]
  rw [this]
  refine (isClosed_biInter fun a _ => isClosed_iInter fun x => ?_).measurableSet
  exact isClosed_eq (continuous_eval_const _) (continuous_eval_const _)

private noncomputable def evalSeq (h : Height) : ℕ → ℝ := fun n => h (denseSeq Plane n)

private theorem continuous_evalSeq : Continuous evalSeq :=
  continuous_pi fun _ => continuous_eval_const _

private theorem injective_evalSeq : Function.Injective evalSeq := by
  intro g h hgh
  refine ContinuousMap.ext (congrFun (g.continuous.ext_on (denseRange_denseSeq Plane)
    h.continuous ?_))
  rintro _ ⟨n, rfl⟩
  exact congrFun hgh n

/-- A finite measure on heights is determined by the laws of finitely many evaluations. -/
theorem eq_of_map_eval {μ ν : Measure Height} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (k : ℕ) (x : Fin k → Plane),
      μ.map (fun h : Height => fun i => h (x i)) = ν.map (fun h : Height => fun i => h (x i))) :
    μ = ν := by
  classical
  have hemb : MeasurableEmbedding evalSeq := continuous_evalSeq.measurableEmbedding injective_evalSeq
  suffices hmap : μ.map evalSeq = ν.map evalSeq by
    ext s hs
    have h1 := hemb.map_apply μ (evalSeq '' s)
    have h2 := hemb.map_apply ν (evalSeq '' s)
    rw [hmap, h2, hemb.injective.preimage_image] at h1
    rw [← h1]
  have hproj : ∀ J : Finset ℕ,
      (μ.map evalSeq).map J.restrict = (ν.map evalSeq).map J.restrict := by
    intro J
    have hJ := congrArg (Measure.map (fun v : Fin J.card → ℝ => fun j : J => v (J.equivFin j)))
      (h J.card (fun i => denseSeq Plane (J.equivFin.symm i)))
    have hm : Measurable (fun h : Height => fun i : Fin J.card =>
        h (denseSeq Plane (J.equivFin.symm i))) :=
      measurable_pi_iff.2 fun i => (continuous_eval_const _).measurable
    have hm2 : Measurable (fun v : Fin J.card → ℝ => fun j : J => v (J.equivFin j)) :=
      measurable_pi_iff.2 fun j => measurable_pi_apply _
    rw [Measure.map_map hm2 hm, Measure.map_map hm2 hm] at hJ
    have hr : ((fun v : Fin J.card → ℝ => fun j : J => v (J.equivFin j)) ∘
        fun h : Height => fun i : Fin J.card => h (denseSeq Plane (J.equivFin.symm i))) =
        J.restrict ∘ evalSeq := by
      funext h j
      simp [evalSeq, Finset.restrict]
    rw [hr] at hJ
    have hr1 : Measurable (J.restrict : (ℕ → ℝ) → _) := Finset.measurable_restrict J
    rw [Measure.map_map hr1 hemb.measurable, Measure.map_map hr1 hemb.measurable]
    exact hJ
  exact IsProjectiveLimit.unique (P := fun J => (μ.map evalSeq).map J.restrict) (fun J => rfl)
    (fun J => (hproj J).symm)

end KPZ.Foundations.Tools
