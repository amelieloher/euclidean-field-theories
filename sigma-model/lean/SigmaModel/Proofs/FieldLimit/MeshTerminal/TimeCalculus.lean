module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Time calculus for FieldMeshTerminal (L8186–L8191)

Differentiating a compact-state family of tests, and differentiating the
application of a strongly continuous contraction family at its identity.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace SigmaModel.MeshTerminal

/-- A continuous pointwise derivative on a compact space is the derivative in
the supremum norm. -/
theorem continuousMap_hasDerivAt {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f g : ℝ → C(X, ℝ)) (hg : Continuous g)
    (hf : ∀ t x, HasDerivAt (fun s => f s x) (g t x) t) (t : ℝ) :
    HasDerivAt f (g t) t := by
  have he (s : ℝ) : (∫ u in t..s, g u) = f s - f t := by
    ext x
    have h := (ContinuousMap.evalCLM ℝ x).intervalIntegral_comp_comm
      (hg.intervalIntegrable (μ := volume) t s)
    change (∫ u in t..s, g u x) = (∫ u in t..s, g u) x at h
    rw [← h]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hf u x) (((ContinuousMap.evalCLM ℝ x).continuous.comp hg).intervalIntegrable t s)
  have hd := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable t t)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hh := hd.add_const (f t)
  convert hh using 1
  ext s
  rw [he, sub_add_cancel]

/-- Product rule at the identity of a strongly continuous contraction family.
Only the orbit of the fixed value needs a derivative. -/
theorem contraction_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : ℝ → E →L[ℝ] E) (f : ℝ → E) (t : ℝ) (v w : E)
    (hA : A t = 1) (hbound : ∀ s, ‖A s‖ ≤ 1)
    (hcont : ∀ x, Tendsto (fun s => A s x) (𝓝[Set.Ioi t] t) (𝓝 x))
    (hf : HasDerivAt f v t)
    (hd : HasDerivWithinAt (fun s => A s (f t)) w (Set.Ioi t) t) :
    HasDerivWithinAt (fun s => A s (f s)) (v + w) (Set.Ioi t) t := by
  have ht : t ∉ Set.Ioi t := lt_irrefl t
  rw [hasDerivWithinAt_iff_tendsto_slope' ht] at hd ⊢
  have hv := (hasDerivWithinAt_iff_tendsto_slope' ht).mp
    (hf.hasDerivWithinAt (s := Set.Ioi t))
  have hdiff : Tendsto (fun s => A s (slope f t s) - A s v)
      (𝓝[Set.Ioi t] t) (𝓝 0) := by
    have hz : Tendsto (fun s => ‖slope f t s - v‖) (𝓝[Set.Ioi t] t) (𝓝 0) := by
      simpa using (hv.sub (tendsto_const_nhds (x := v))).norm
    refine squeeze_zero_norm' ?_ hz
    exact Filter.Eventually.of_forall fun s => by
      rw [← map_sub]
      exact ((A s).le_opNorm _).trans
        (by simpa using mul_le_mul_of_nonneg_right (hbound s) (norm_nonneg _))
  have hm := hdiff.add (hcont v)
  simp only [zero_add] at hm
  have hm' : Tendsto (fun s => A s (slope f t s)) (𝓝[Set.Ioi t] t) (𝓝 v) :=
    hm.congr' (.of_forall fun s => sub_add_cancel _ _)
  refine (hm'.add hd).congr' (.of_forall fun s => ?_)
  simp only [slope_def_module, hA, one_apply_eq_self, map_smul, map_sub, ← smul_add]
  congr 1
  abel

end SigmaModel.MeshTerminal
