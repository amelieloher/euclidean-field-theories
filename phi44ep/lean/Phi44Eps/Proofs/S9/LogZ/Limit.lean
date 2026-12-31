module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A limit of differentiable functions

Used at `paper/phi44eps.tex`, line 3171 ("So the equations pass to `ℤ³`"). If the functions `F_k` and their derivatives `f_k` converge at every point of an interval, the derivatives are bounded uniformly in `k`,
and their limit `f` is continuous, then the limit of the `F_k` has the derivative `f` in the open interval.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace Phi44Eps.Proofs.LogZ

theorem hasDerivAt_of_bounded_limit {F f : ℕ → ℝ → ℝ} {G φ : ℝ → ℝ} {u v L : ℝ} (hF : ∀ k, ∀ t ∈ Set.Icc u v, HasDerivAt (F k) (f k t) t)
    (hb : ∀ k, ∀ t ∈ Set.Icc u v, |f k t| ≤ L) (hFG : ∀ t ∈ Set.Icc u v, Tendsto (fun k => F k t) atTop (𝓝 (G t)))
    (hfφ : ∀ t ∈ Set.Icc u v, Tendsto (fun k => f k t) atTop (𝓝 (φ t))) (hc : ContinuousOn φ (Set.Icc u v)) {t : ℝ} (ht : t ∈ Set.Ioo u v) :
    HasDerivAt G (φ t) t := by
  have huv : u ≤ v := (ht.1.trans ht.2).le
  have hu : u ∈ Set.Icc u v := ⟨le_rfl, huv⟩
  have hsub {s : ℝ} (hs : s ∈ Set.Icc u v) : Set.uIoc u s ⊆ Set.Icc u v := by
    rw [Set.uIoc_of_le hs.1]
    exact fun r hr => ⟨hr.1.le, hr.2.trans hs.2⟩
  have hsub' {s : ℝ} (hs : s ∈ Set.Icc u v) : Set.uIcc u s ⊆ Set.Icc u v := by
    rw [Set.uIcc_of_le hs.1]
    exact Set.Icc_subset_Icc le_rfl hs.2
  have hmeas (k : ℕ) {s : ℝ} (hs : s ∈ Set.Icc u v) : AEStronglyMeasurable (f k) (volume.restrict (Set.uIoc u s)) := by
    refine (measurable_deriv (F k)).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    exact (hF k r (hsub hs hr)).deriv
  have hint {s : ℝ} (hs : s ∈ Set.Icc u v) : G s = G u + ∫ r in u..s, φ r := by
    have h1 (k : ℕ) : F k s - F k u = ∫ r in u..s, f k r := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => hF k r (hsub' hs hr)) ?_).symm
      refine (intervalIntegrable_const (c := L)).mono_fun (hmeas k hs) ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
      exact (hb k r (hsub hs hr)).trans (le_abs_self L)
    have h2 : Tendsto (fun k => ∫ r in u..s, f k r) atTop (𝓝 (∫ r in u..s, φ r)) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => L) (Eventually.of_forall fun k => hmeas k hs)
        (Eventually.of_forall fun k => ae_of_all _ fun r hr => hb k r (hsub hs hr)) intervalIntegrable_const (ae_of_all _ fun r hr => hfφ r (hsub hs hr))
    have h3 := tendsto_nhds_unique (((hFG s hs).sub (hFG u hu)).congr h1) h2
    linarith
  have hnhds : Set.Icc u v ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have h4 : HasDerivAt (fun s => ∫ r in u..s, φ r) (φ t) t :=
    intervalIntegral.integral_hasDerivAt_right ((hc.mono (hsub' ⟨ht.1.le, ht.2.le⟩)).intervalIntegrable)
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t |>.filter_mono (by rw [nhdsWithin_eq_nhds.2 hnhds])) (hc.continuousAt hnhds)
  exact (h4.const_add (G u)).congr_of_eventuallyEq (eventually_of_mem hnhds fun s hs => hint hs)

end Phi44Eps.Proofs.LogZ
