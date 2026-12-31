module

public import KPZ.Statements.Sec11.Limit
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Measurability of the prelimit height slice in the compact-open space
(Step 2 of the proof of Theorem 11.1). -/

open MeasureTheory TopologicalSpace

namespace KPZ

private theorem measurable_toHeight_of_dense {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → Plane → ℝ} (hf : ∀ n : ℕ, Measurable (fun ω => f ω (denseSeq Plane n))) :
    Measurable (fun ω => toHeight (f ω)) := by
  classical
  let evalSeq : Height → (ℕ → ℝ) := fun h n => h (denseSeq Plane n)
  have hc : Continuous evalSeq := continuous_pi fun _ => continuous_eval_const _
  have hi : Function.Injective evalSeq := by
    intro g h hgh
    refine ContinuousMap.ext (congrFun (g.continuous.ext_on (denseRange_denseSeq Plane)
      h.continuous ?_))
    rintro _ ⟨n, rfl⟩
    exact congrFun hgh n
  have hemb := hc.measurableEmbedding hi
  let reconstruction := Function.extend evalSeq id (fun _ => (0 : Height))
  have hm : Measurable reconstruction :=
    hemb.measurable_extend measurable_id measurable_const
  have he : (fun ω => toHeight (f ω)) =
      reconstruction ∘ (fun ω n => f ω (denseSeq Plane n)) := by
    funext ω
    unfold toHeight
    split
    · rename_i h
      have hh : evalSeq h.choose = fun n => f ω (denseSeq Plane n) :=
        funext h.choose_spec
      change h.choose = reconstruction (fun n => f ω (denseSeq Plane n))
      rw [← hh]
      exact (hi.extend_apply id (fun _ => (0 : Height)) h.choose).symm
    · rename_i h
      have hn : (fun n => f ω (denseSeq Plane n)) ∉ Set.range evalSeq := by
        rintro ⟨g, hg⟩
        exact h ⟨g, congrFun hg⟩
      change 0 = reconstruction (fun n => f ω (denseSeq Plane n))
      exact (Function.extend_apply' id (fun _ => (0 : Height)) _ hn).symm
  rw [he]
  exact hm.comp (measurable_pi_iff.2 hf)

/-- The smoothed and anchored stationary slice is a measurable random continuous map. -/
public theorem fixedTimes_measurable_heightSlice {η : Mollifier} {Cw : ℝ}
    (S : StationaryScale η Cw) (t : ℝ) : Measurable (S.heightSlice t) := by
  have hm (u : ℝ) (x : Plane) :
      Measurable (fun ω => smoothedHeight 1 (S.H u ω) x) :=
    Foundations.maximiserMeasurable.1.comp
      ((measurable_const.prodMk (S.stationary.measurable u)).prodMk measurable_const)
  unfold StationaryScale.heightSlice
  apply measurable_toHeight_of_dense
  intro n
  exact (((hm _ _).sub (hm 0 0)).sub measurable_const).div_const _

end KPZ
