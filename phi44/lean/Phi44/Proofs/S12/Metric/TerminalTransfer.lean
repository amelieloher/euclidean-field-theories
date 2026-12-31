module

public import Phi44.Proofs.S12.Metric.Markov
public import Phi44.Proofs.S12.Metric.TerminalComparison

/-!
# Curvature bound for the normalized square at a nonnegative level

Once the transported form at the top has the shift and zero-field
bounds of Step 7, its quadratic form gives the lower integral in
(e.metric). This step keeps the bracket under the root nonnegative.
-/

open Matrix Real Finset
open scoped ENNReal Matrix

namespace Phi44.Proofs

/-- Step 7 at a nonnegative initial level. The same constant multiplies
the curvature contribution and shifts the Hessian. -/
public theorem metric_terminal_transfer (C : ObservationChain) (J : C.LinkFamily)
    (e n : ℕ) (he : 0 < e) (hn : e + n ≤ C.M + 1)
    (Q : ChainForm C.b (C.extSide (e + n)))
    (hQ : IsTransportedForm n (transferReverseEnergy C e n he hn)
      (transferReverseLink C J e n he hn) Q)
    (hInt : ∀ d < n, ∀ φ x y, MeasureTheory.Integrable (fun ψ =>
      (((transferReverseLink C J e n he hn d) φ ψ)ᵀ * Q (d + 1) ψ *
        (transferReverseLink C J e n he hn d) φ ψ) x y)
      (conditionalLaw C.b (transferReverseEnergy C e n he hn (d + 1)) φ))
    {c t L U R S A B g gm : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hL : 0 ≤ L) (hU : 0 ≤ U) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hg : 0 ≤ g) (hg' : g ≤ 1) (hgm : gm ≤ R * g)
    (φ : TorusField (C.extSide (e + n)))
    (H : Matrix (TorusSite (C.extSide (e + n))) (TorusSite (C.extSide (e + n))) ℝ)
    (hfloor : FormLE (c • (-laplacian (C.extSide (e + n)) + t •
      (1 : Matrix (TorusSite (C.extSide (e + n))) (TorusSite (C.extSide (e + n))) ℝ)) -
      (L * gm) • 1) H) (hupper : FormLE H (U • 1))
    (hzero : FormLE (Q 0 0) ((1 + A * g) •
      (1 : Matrix (TorusSite (C.extSide (e + n))) (TorusSite (C.extSide (e + n))) ℝ) +
      B • (-laplacian (C.extSide (e + n)))))
    (hshift : ∀ v : TorusField (C.extSide (e + n)), v ⬝ᵥ ((Q 0 φ - Q 0 0) *ᵥ v) ≤
      S * √(∑ x, v x ^ 2) * √(v ⬝ᵥ (H *ᵥ v) + S * gm * ∑ x, v x ^ 2))
    (v : TorusField (C.extSide (e + n))) :
    let a := max (L * R + 1) (S * R)
    let K := max a (S + A + B * c⁻¹ * √(U + a))
    let nv := ∑ x, v x ^ 2
    let qv := v ⬝ᵥ (H *ᵥ v) + K * g * nv
    0 ≤ qv ∧
      ENNReal.ofReal ((C.extEll e / C.extEll (e + n)) ^ 2) * C.transferSq J e n hn v φ ≤
        ENNReal.ofReal (nv + K * √nv * √qv) := by
  intro a K nv qv
  have hh := metric_terminal_comparison hc ht hL hU hR hS hA hB hg hg' hgm H (Q 0 φ)
    (Q 0 0) hfloor hupper hzero hshift v
  refine ⟨hh.1, ?_⟩
  rw [(transferSq_eq_transportedForm C J e n he hn Q hQ hInt v φ).2]
  exact ENNReal.ofReal_le_ofReal hh.2

end Phi44.Proofs
