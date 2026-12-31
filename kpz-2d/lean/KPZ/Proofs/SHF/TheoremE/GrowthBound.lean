module

public import KPZ.Statements.SHF.Polymer
public import KPZ.Statements.SHF.Transfer
import KPZ.Proofs.SHF.Transfer.Unconditional

/-!
# Theorem E(a), Step 2: `A_{v_k}(T)` is bounded along the sequence of a limit point

Source: `paper-shf/sections/07-polymer.tex:52-56` (Step 2 of the proof of Theorem E(a): the laws
`𝐏̄^{v_k}_T` are tight because `A_{v_k}(T)` stays bounded). Along the strengths `v_k` of a reference
limit point, `A_{v_k}(T)` converges (Proposition 2.4(i), `transfer_partSequence`), so it is bounded.
-/

open MeasureTheory Filter
open scoped Topology

namespace KPZ.SHF.TheoremEProof

/-- **`A_{v_k}(T)` is bounded along the strengths of a reference limit point.** -/
public theorem exists_growthSize_le (η : Mollifier) (v : ℕ → ℝ) (hv : ∀ k, 0 < v k)
    (hv0 : Tendsto v atTop (𝓝 0)) (N : NoiseSequence) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z₀ : Flow Ω} (hflow : IsRandomFlow Z₀)
    (hconv : FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) P Z₀)
    {T : ℝ} (hT : 2 ≤ T) :
    ∃ A : ℝ, ∀ k, twoEndedGrowthSize η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) T ≤ A := by
  obtain ⟨A, hA⟩ :=
    ((transfer_partSequence η v hv hv0 N Ω P Z₀ hflow hconv).1 T hT).2.1.bddAbove_range
  exact ⟨A, fun k => hA ⟨k, rfl⟩⟩

end KPZ.SHF.TheoremEProof
