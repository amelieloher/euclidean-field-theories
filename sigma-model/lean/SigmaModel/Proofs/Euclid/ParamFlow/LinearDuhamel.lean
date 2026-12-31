module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Variation of constants for a bounded continuous linear time-dependent drift.
P2:L2627–2633, with initial time zero. -/

public section

namespace SigmaModel.EuclidParamFlowTools

open Set MeasureTheory Function Filter
open scoped NNReal Topology

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {A : ℝ → E →L[ℝ] E} {G : ℝ → ℝ → E →L[ℝ] E} {K : ℝ≥0}

omit [CompleteSpace E] in
/-- A propagator solving the ordinary linear equation has the cocycle property. -/
theorem propagator_cocycle (hA : ∀ t, ‖A t‖₊ ≤ K)
    (hG0 : ∀ s, G s s = 1)
    (hG : ∀ s t, HasDerivAt (fun r => G r s) (A t * G t s) t) (t s r : ℝ) :
    G t s * G s r = G t r := by
  apply ContinuousLinearMap.ext
  intro x
  have h (s : ℝ) (v : E) (t : ℝ) :
      HasDerivAt (fun r => G r s v) (A t (G t s v)) t := by
    simpa using (hG s t).clm_apply (hasDerivAt_const t v)
  have he := ODE_solution_unique_univ (v := fun t x => A t x)
    (s := fun _ => univ) (K := K) (t₀ := s)
    (fun t => ((A t).lipschitzWith.weaken (hA t)).lipschitzOnWith)
    (fun t => ⟨h s (G s r x) t,mem_univ _⟩) (fun t => ⟨h r x t,mem_univ _⟩)
    (by rw [hG0 s]; rfl)
  exact congrFun he t

/-- A propagator is continuous in its starting time as well. -/
theorem propagator_start_continuous (hA : ∀ t, ‖A t‖₊ ≤ K)
    (hG0 : ∀ s, G s s = 1)
    (hG : ∀ s t, HasDerivAt (fun r => G r s) (A t * G t s) t) (t : ℝ) :
    Continuous (G t) := by
  have hc := propagator_cocycle hA hG0 hG
  let u (s : ℝ) : (E →L[ℝ] E)ˣ :=
    ⟨G s 0,G 0 s,(hc s 0 s).trans (hG0 s),(hc 0 s 0).trans (hG0 0)⟩
  have h : G 0 = fun s => Ring.inverse (G s 0) := by
    funext s
    exact (Ring.inverse_unit (u s)).symm
  have hcont : Continuous (G 0) := by
    rw [h,continuous_iff_continuousAt]
    intro s
    exact (NormedRing.inverse_continuousAt (u s)).comp_of_eq ((hG 0 s).continuousAt) rfl
  have hEq : G t = fun s => G t 0 * G 0 s := funext fun s => (hc t 0 s).symm
  rw [hEq]
  exact continuous_const.mul hcont

/-- Variation of constants, for continuous forcing and an integral solution
starting at zero. -/
theorem linear_duhamel (hA : Continuous A) (hAb : ∀ t, ‖A t‖₊ ≤ K)
    (hG0 : ∀ s, G s s = 1)
    (hG : ∀ s t, HasDerivAt (fun r => G r s) (A t * G t s) t)
    {f v : ℝ → E} (hf : Continuous f) (hv : Continuous v)
    (t : ℝ) (ht : 0 ≤ t)
    (he : ∀ r ∈ Icc 0 t, v r = ∫ s in 0..r, A s (v s) + f s) :
    IntervalIntegrable (fun s => G t s (f s)) volume 0 t ∧
      v t = ∫ s in 0..t, G t s (f s) := by
  have hc := propagator_cocycle hAb hG0 hG
  have hGc := propagator_start_continuous hAb hG0 hG
  have hint : Continuous (fun s => G 0 s (f s)) := (hGc 0).clm_apply hf
  let u : ℝ → E := fun t => G t 0 (∫ s in 0..t, G 0 s (f s))
  have hd (s : ℝ) : HasDerivAt u (A s (u s) + f s) s := by
    have hd' := (hG 0 s).clm_apply (hint.integral_hasStrictDerivAt 0 s).hasDerivAt
    have hh : G s 0 (G 0 s (f s)) = f s := by
      change (G s 0 * G 0 s) (f s) = f s
      rw [hc s 0 s,hG0 s]
      rfl
    simpa [u,hh] using hd'
  have hv' (s : ℝ) (hs : s ∈ Ico 0 t) :
      HasDerivWithinAt v (A s (v s) + f s) (Ici s) s := by
    apply (((hA.clm_apply hv).add hf).integral_hasStrictDerivAt 0 s).hasDerivAt
      |>.hasDerivWithinAt.congr_of_eventuallyEq _ (he s ⟨hs.1,hs.2.le⟩)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.2)] with r hr hr'
    exact he r ⟨hs.1.trans hr,hr'.le⟩
  have hL (s : ℝ) : LipschitzWith K (fun x => A s x + f s) := by
    simpa using ((A s).lipschitzWith.weaken (hAb s)).add (LipschitzWith.const (f s))
  have heq := ODE_solution_unique (v := fun s x => A s x + f s) (K := K) hL
    hv.continuousOn (fun s hs => hv' s hs)
    (continuous_iff_continuousAt.mpr (fun s => (hd s).continuousAt)).continuousOn
    (fun s _ => (hd s).hasDerivWithinAt) (a := 0) (b := t) (by simp [he 0 ⟨le_rfl,ht⟩,u])
    (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)
  refine ⟨((hGc t).clm_apply hf).intervalIntegrable _ _,?_⟩
  rw [heq]
  change G t 0 (∫ s in 0..t, G 0 s (f s)) = _
  rw [← (G t 0).intervalIntegral_comp_comm (hint.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro s _
  change (G t 0 * G 0 s) (f s) = G t s (f s)
  rw [hc]

end

end SigmaModel.EuclidParamFlowTools
