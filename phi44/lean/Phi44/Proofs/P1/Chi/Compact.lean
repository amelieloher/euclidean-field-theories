module

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Compactness of the stop maps

A common Lipschitz bound and compact range give compactness in the uniform
topology. Taking the countable product gives a common subsequence for the
stop maps and tuned derivatives in the proof of Proposition 1.1 (line 3022).
-/

open Filter
open scoped Topology BoundedContinuousFunction

namespace Phi44.Proofs

/-- Uniform compactness for a sequence with values in a fixed real interval
and a common Lipschitz constant. -/
public theorem chi_isCompact_closure_range {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : ℕ → X →ᵇ ℝ) (a b : ℝ) (K : NNReal)
    (hval : ∀ n x, f n x ∈ Set.Icc a b) (hLip : ∀ n, LipschitzWith K (f n)) :
    IsCompact (closure (Set.range f)) := by
  apply BoundedContinuousFunction.arzela_ascoli (Set.Icc a b) isCompact_Icc
  · rintro _ x ⟨n, rfl⟩
    exact hval n x
  · refine Metric.equicontinuous_of_continuity_modulus (fun t : ℝ => (K : ℝ) * t) ?_ _ ?_
    · simpa only [id_eq, mul_zero] using
        (tendsto_const_nhds (x := (K : ℝ))).mul (tendsto_id (x := 𝓝 (0 : ℝ)))
    · rintro x y ⟨_, n, rfl⟩
      exact (hLip n).dist_le_mul x y

/-- Simultaneous subsequence extraction in countably many compact metrizable
ranges. Each coordinate converges in its own topology. -/
public theorem chi_tendsto_subseq_pi {X : ℕ → Type*} [∀ i, MetricSpace (X i)]
    (f : ∀ i, ℕ → X i) (s : ∀ i, Set (X i)) (hs : ∀ i, IsCompact (s i))
    (hf : ∀ i n, f i n ∈ s i) :
    ∃ (l : ∀ i, X i) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ i, l i ∈ s i ∧ Tendsto (f i ∘ φ) atTop (𝓝 (l i)) := by
  have (i : ℕ) : CompactSpace (s i) := isCompact_iff_compactSpace.mp (hs i)
  let F (n : ℕ) (i : ℕ) : s i := ⟨f i n, hf i n⟩
  obtain ⟨l, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq F
  refine ⟨fun i => (l i).1, φ, hφ, fun i => ⟨(l i).2, ?_⟩⟩
  exact (continuous_subtype_val.tendsto (l i)).comp (tendsto_pi_nhds.mp hlim i)

end Phi44.Proofs
