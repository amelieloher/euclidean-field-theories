module

public import Phi44.Proofs.S12.Metric.NativeInputs
public import Phi44.Proofs.S12.Metric.ReverseInduction

/-!
# Window, regularity and moments on the reversed chain

The top-side equalities keep the same reference mass and the same
common admissible size at every reversed depth.
-/

open Filter MeasureTheory Finset Matrix Real
open scoped ENNReal ContDiff Matrix

namespace Phi44.Proofs

/-- Move a window from its native parameterization at level j to
the equal side of the corresponding reversed depth. -/
public theorem metric_reverse_window (C : ObservationChain)
    (e n d j : ℕ) (he : 0 < e) (hn : e + n ≤ C.M + 1) (hd : d ≤ n)
    (hj : e + (n - d) = j + 1) {K : AdmConstants} {ν t A gj D : ℝ}
    (hH : MetricWindowLevel K C.b j (C.side j) (C.H j) ν t A C.g gj D) :
    MetricWindowLevel K C.b j (chainSide C.b (C.extSide (e + n)) d)
      (transferReverseEnergy C e n he hn d) ν t A C.g gj D := by
  let h := metric_reverse_side C e n d j he hn hd hj
  rw [metric_reverse_energy_level C e n d j he hn hd hj h]
  exact metric_window_transport h hH

/-- Retain the probability law at each reversed depth. -/
public theorem metric_reverse_prob (C : ObservationChain)
    (e n d j : ℕ) (he : 0 < e) (hn : e + n ≤ C.M + 1) (hd : d ≤ n)
    (hj : e + (n - d) = j + 1) (hH : IsProbabilityMeasure (gibbsLaw (C.H j))) :
    IsProbabilityMeasure (gibbsLaw (transferReverseEnergy C e n he hn d)) := by
  let h := metric_reverse_side C e n d j he hn hd hj
  rw [metric_reverse_energy_level C e n d j he hn hd hj h]
  have hm {N N' : ℕ} [NeZero N] [NeZero N'] (p : N = N')
      (V : TorusField N → ℝ) (hv : IsProbabilityMeasure (gibbsLaw V)) :
      IsProbabilityMeasure (gibbsLaw (transportEnergy p V)) := by
    subst N'
    exact hv
  exact hm h _ hH

/-- Moments in the reverse chain are the corresponding native moments. -/
public theorem metric_reverse_moments (C : ObservationChain)
    (e n d j : ℕ) (he : 0 < e) (hn : e + n ≤ C.M + 1) (hd : d ≤ n)
    (hj : e + (n - d) = j + 1) (t E F : ℝ)
    (hM : ∀ u : TorusSite (C.side j),
      (Integrable (fun φ => exp (t * |φ u|)) (gibbsLaw (C.H j)) ∧
        ∫ φ, exp (t * |φ u|) ∂gibbsLaw (C.H j) ≤ E) ∧
      MemLp (fun φ => exp (t * |φ u|)) 2 (gibbsLaw (C.H j)) ∧
        lpNorm (fun φ => exp (t * |φ u|)) 2 (gibbsLaw (C.H j)) ≤ F) :
    let V := transferReverseEnergy C e n he hn d
    ∀ u : TorusSite (chainSide C.b (C.extSide (e + n)) d),
      (Integrable (fun φ => exp (t * |φ u|)) (gibbsLaw V) ∧
        ∫ φ, exp (t * |φ u|) ∂gibbsLaw V ≤ E) ∧
      MemLp (fun φ => exp (t * |φ u|)) 2 (gibbsLaw V) ∧
        lpNorm (fun φ => exp (t * |φ u|)) 2 (gibbsLaw V) ≤ F := by
  dsimp only
  let h := metric_reverse_side C e n d j he hn hd hj
  rw [metric_reverse_energy_level C e n d j he hn hd hj h]
  exact metric_site_moments_transport h _ t E F hM

/-- Conditional coercivity and smoothness transport together when using
the regularity hypothesis of e.transport. -/
public theorem metric_conditional_regular_transport {b N N' : ℕ} [NeZero b] [NeZero N] [NeZero N']
    (h : N = N') {c : ℝ} {V : TorusField (b * N) → ℝ}
    (hV : HasBoundedHigherDerivs V ∧
      ∀ φ : TorusField N, HessianGE c (conditionalPotential b V φ)) :
    HasBoundedHigherDerivs (transportEnergy (congrArg (b * ·) h) V) ∧
      ∀ φ : TorusField N', HessianGE c
        (conditionalPotential b (transportEnergy (congrArg (b * ·) h) V) φ) := by
  subst N'
  exact hV

/-- Pointwise symmetry and positivity pass to the native form. -/
public theorem metric_native_form_positive {N N' : ℕ} [NeZero N] [NeZero N'] (h : N = N')
    (Q : TorusField N' → Matrix (TorusSite N') (TorusSite N') ℝ)
    (hQ : ∀ φ, (Q φ).IsSymm ∧ FormLE 0 (Q φ)) :
    ∀ φ, (metric_native_form h Q φ).IsSymm ∧ FormLE 0 (metric_native_form h Q φ) := by
  subst N'
  exact hQ

end Phi44.Proofs
