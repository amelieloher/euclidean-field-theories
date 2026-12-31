module

public import KPZ.Statements.Sec11.Limit
public import KPZ.Statements.Sec11.LimitInstances
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-! Measurability of translated limits and weighted heights. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ

public theorem measurable_weightedHeight :
    Measurable (fun f : Height => weightedHeight f) := by
  classical
  let seq := TopologicalSpace.denseSeq Plane
  have hd := TopologicalSpace.denseRange_denseSeq Plane
  have hsup (f : Height) :
      weightedHeight f =
        ⨆ n, ENNReal.ofReal (|f (seq n)| / (1 + ‖seq n‖) ^ (9 / 10 : ℝ)) := by
    apply le_antisymm
    · refine iSup_le fun x => ?_
      let F := fun y : Plane => ENNReal.ofReal (|f y| / (1 + ‖y‖) ^ (9 / 10 : ℝ))
      have hF : Continuous F := by
        apply ENNReal.continuous_ofReal.comp
        apply (f.continuous.abs).div
        · exact (Real.continuous_rpow_const (by norm_num : 0 ≤ (9 / 10 : ℝ))).comp
            (continuous_const.add continuous_norm)
        · intro y
          exact (Real.rpow_pos_of_pos (by positivity) _).ne'
      have hclosed : IsClosed {y : Plane | F y ≤ ⨆ n, F (seq n)} :=
        isClosed_le hF continuous_const
      have hsub : range seq ⊆ {y : Plane | F y ≤ ⨆ n, F (seq n)} := by
        rintro _ ⟨n, rfl⟩
        exact le_iSup (fun n => F (seq n)) n
      exact closure_minimal hsub hclosed (hd x)
    · exact iSup_le fun n => le_iSup (fun x : Plane =>
        ENNReal.ofReal (|f x| / (1 + ‖x‖) ^ (9 / 10 : ℝ))) (seq n)
  simp_rw [hsup]
  apply Measurable.iSup
  intro n
  have heval : Measurable (fun f : Height => f (seq n)) := ContinuousMap.measurable_eval _
  exact ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp heval).div measurable_const)

public theorem measurable_translateLimit (a : ℝ) (b : Plane) :
    Measurable (translateLimit a b) := by
  apply Measurable.prodMk
  · apply ContinuousMap.measurable_iff_eval.2
    intro z
    change Measurable (fun w : Landscape × LimitHeight =>
      w.1 (⟨(z.1.1.1 + a, z.1.1.2 + a), add_lt_add_left z.1.2 a⟩,
        (z.2.1 + b, z.2.2 + b)))
    exact (ContinuousMap.measurable_eval _).comp measurable_fst
  · exact ContinuousMap.measurable_iff_eval.2 fun z =>
      ((ContinuousMap.measurable_eval (z.1 + a, z.2 + b)).comp measurable_snd).sub
        ((ContinuousMap.measurable_eval (a, b)).comp measurable_snd)

public theorem compact_subset_observationBox {E : Set (ℝ × Plane)} (hE : IsCompact E) :
    ∃ k : ℕ, 1 ≤ k ∧ E ⊆ observationBox k := by
  obtain ⟨a, ha⟩ := (hE.image continuous_fst).isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨b, hb⟩ := (hE.image continuous_snd).isBounded.subset_closedBall (0 : Plane)
  let k := max 1 ⌈max a b⌉₊
  have hk : max a b ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨k, le_max_left _ _, ?_⟩
  intro z hz
  have hza := ha (mem_image_of_mem Prod.fst hz)
  have hzb := hb (mem_image_of_mem Prod.snd hz)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hza
  rw [abs_le] at hza
  refine ⟨⟨?_, hza.2.trans ((le_max_left a b).trans hk)⟩, ?_⟩
  · exact (neg_le_neg ((le_max_left a b).trans hk)).trans hza.1
  · exact Metric.closedBall_subset_closedBall ((le_max_right a b).trans hk) hzb

public theorem eq_of_isAttainedMax {α : Type} {f : α → ℝ} {a b : ℝ}
    (ha : IsAttainedMax f a) (hb : IsAttainedMax f b) : a = b := by
  obtain ⟨x, hx⟩ := ha.2
  obtain ⟨y, hy⟩ := hb.2
  exact le_antisymm (hx ▸ hb.1 x) (hy ▸ ha.1 y)

end KPZ
