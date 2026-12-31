module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniform estimates along admissible sequences of stops

The uniformity in depth, stop level and terminal mass in paper line 2995
can be verified along all sequences whose stop levels tend to infinity.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

/-- A sequential criterion for convergence uniformly over the choices
available at each sufficiently large level. -/
public theorem chi_uniform_of_sequences {Z : Type*} (P : ℕ → Z → Prop) (F : ℕ → Z → ℝ) (a : ℝ)
    (h : ∀ (j : ℕ → ℕ) (x : ℕ → Z), Tendsto j atTop atTop → (∀ n, P (j n) (x n)) →
      Tendsto (fun n => F (j n) (x n)) atTop (𝓝 a)) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ x, P j x → |F j x - a| < ε := by
  classical
  intro ε hε
  by_contra! hfail
  rw [Filter.frequently_atTop] at hfail
  choose j hj x hP hx using hfail
  have hjlim : Tendsto j atTop atTop := by
    apply tendsto_atTop.2
    exact fun k => (eventually_ge_atTop k).mono (fun n hn => hn.trans (hj n))
  have hh := Metric.tendsto_nhds.mp (h j x hjlim hP) ε hε
  obtain ⟨n, hn⟩ := hh.exists
  exact (hx n).not_gt (by simpa only [Real.dist_eq] using hn)

/-- If two choices have nearby arguments in a common compact set, their
images under a continuous function become arbitrarily close. -/
public theorem chi_tendsto_sub_zero_of_uniform_continuousOn
    {α : Type*} [PseudoMetricSpace α] {s : Set α} {f : α → ℝ}
    (hf : UniformContinuousOn f s) {a b : ℕ → α}
    (ha : ∀ᶠ n in atTop, a n ∈ s) (hb : ∀ᶠ n in atTop, b n ∈ s)
    (h : Tendsto (fun n => dist (a n) (b n)) atTop (𝓝 0)) :
    Tendsto (fun n => f (a n) - f (b n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hF⟩ := Metric.uniformContinuousOn_iff.mp hf ε hε
  filter_upwards [ha, hb, h.eventually_lt_const hδ] with n han hbn hdist
  simpa only [Real.dist_eq, sub_zero] using (hF (a n) han (b n) hbn hdist)

end Phi44.Proofs
