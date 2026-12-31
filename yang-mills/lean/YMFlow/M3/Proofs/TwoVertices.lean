module

public import YMFlow.M3.Statements.Frames
public import YMFlow.M3.Proofs.TwoVertices.PartIII4

/-!
# l.twovertices (Lemma B.6): two vertices joined by three lines

The proof works in raw coordinates (the configurations of the first vertex at the cell point `0`, the cell point
`y` of the second vertex and its configuration at `0`), not in the line frames; the statement `LineFrame` is not
used. Part (i): `Finish.lean`; the summability: `Finish.lean`, `Conj23.lean`; (ii): `PartII4.lean`;
(ii'): `PartIIR2.lean`; (iii): `PartIII4.lean`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow YMFlow.M3

theorem nonneg_Φ {Ψ : ℝ → ℝ} {Sz : Fin 3 → ℝ → ℝ} {g : ℝ → ℝ} (hg : ∀ R : ℝ, 2 ≤ R → 0 ≤ g R)
    (hΨ : ∀ R, 2 ≤ R → 0 ≤ Ψ R) (hSz : ∀ a R, 2 ≤ R → 0 ≤ Sz a R) :
    ∀ R, 2 ≤ R → 0 ≤ g R * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) := fun R hR => by
  have := hg R hR; have := hΨ R hR; have := hSz 0 R hR; have := hSz 1 R hR; have := hSz 2 R hR
  positivity

/-- **l.twovertices.** -/
theorem proof : ∀ (N : ℕ), (_root_.YMFlow.M3.LineFrame.Stmt N) → _root_.YMFlow.M3.TwoVertices.Stmt N := by
  intro N _ b hb X _ k₁ k₂ V₁ V₂ hV₁ hV₂ L Sz Ψ w C₀ hΨ hL hw hsupp
  have hSz : ∀ a R, 2 ≤ R → 0 ≤ Sz a R := fun a R hR => (hL a).1 R hR
  have h1 : ∀ R : ℝ, 2 ≤ R → (0 : ℝ) ≤ 1 := fun _ _ => zero_le_one
  have h2 : ∀ R : ℝ, 2 ≤ R → 0 ≤ R⁻¹ := fun R hR => inv_nonneg.mpr (by linarith)
  have h3 : ∀ R : ℝ, 2 ≤ R → 0 ≤ R⁻¹ ^ 2 := fun R hR => pow_nonneg (h2 R hR) 2
  refine ⟨summable_T hb X hV₁ hV₂ hΨ hL hw hsupp, fun p hp => summable_cell hb X hV₁ p hp,
    fun p hp => summable_cell hb X hV₂ p hp, ?_, ?_, ?_, ?_⟩
  · exact bound_of (g := fun _ => 1) (nonneg_Φ h1 hΨ hSz)
      (part_i hb X hV₁ hV₂ hΨ hL hw hsupp)
  · intro p w' f hw2 hp _ hf hL' hc
    exact bound_of (g := fun R => R⁻¹) (nonneg_Φ h2 hΨ hSz)
      (part_ii hb X hV₁ hV₂ hΨ hL hw hsupp p w' f hw2 hp hf hL' hc)
  · intro p w' f hw2 hpS hp _ hf hL' hc
    exact bound_of (g := fun R => R⁻¹) (nonneg_Φ h2 hΨ hSz)
      (part_iiR hb X hV₁ hV₂ hΨ hL hw hsupp p w' f hw2 hpS hp hf hL' hc)
  · intro p₁ p₂ w' f hw3 hpS hp₁ hp₂ _ hf hL' hc₁ hc₂
    exact bound_of (g := fun R => R⁻¹ ^ 2) (nonneg_Φ h3 hΨ hSz)
      (part_iii hb X hV₁ hV₂ hΨ hL hw hsupp p₁ p₂ w' f hw3 hpS hp₁ hp₂ hf hL' hc₁ hc₂)

end YMFlow.M3.Proofs.TwoVertices
