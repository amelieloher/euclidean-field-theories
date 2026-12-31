module

public import YMFlow.M2.Proofs.FixedField.S1.Hc2
public import YMFlow.M2.Proofs.FixedField.S1.CritOf

/-!
# l.fixedfield: `𝒢`, `𝓗` depend only on the critical point near `V = 1`; critical families of two radii agree
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Metric

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}

/-- Two critical families, of radii `r₁ ≤ r₂`, agree where both are defined. -/
theorem ustar_eq_of_body {W0 : LocalAction N c Cj} {r₁ r₂ r'₁ r'₂ cH₁ : ℝ}
    {Ustar₁ Ustar₂ : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)}
    (hB : CritField.Body K W0 r₂ r'₂) (hT : CritT K W0 Lc r₁ r'₁ cH₁ Ustar₁) (hr : r₁ ≤ r₂)
    (hT₂ : ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ r'₂) → IsCriticalT K W0 r₂ V (Ustar₂ V))
    (V : Field (Torus Lc) (SU N)) (hV : ∀ f, absSU (V f) ≤ min r'₁ r'₂) : Ustar₁ V = Ustar₂ V := by
  obtain ⟨_, _, -, -, hTB, -⟩ := hB
  obtain ⟨h1, -⟩ := hTB Lc (K.fineSide Lc) rfl
  have hV1 : ∀ f, absSU (V f) ≤ r'₁ := fun f => (hV f).trans (min_le_left _ _)
  have hV2 : ∀ f, absSU (V f) ≤ r'₂ := fun f => (hV f).trans (min_le_right _ _)
  obtain ⟨hL, ⟨htree, hbd⟩, hst⟩ := hT.crit V hV1
  exact (h1 V hV2).1.unique ⟨hL, ⟨htree, fun e he => (hbd e he).trans hr⟩, hst⟩ (hT₂ V hV2)

theorem Gc_Hc_eventuallyEq (hN : 0 < N) {ρ : ℝ} (hρ : 0 < ρ)
    {Ustar₁ Ustar₂ : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)}
    (h : ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ ρ) → Ustar₁ V = Ustar₂ V) :
    Gc K W Ustar₁ =ᶠ[𝓝 0] Gc K W Ustar₂ ∧ Hc K W Ustar₁ =ᶠ[𝓝 0] Hc K W Ustar₂ := by
  have hev : ∀ᶠ A in 𝓝 (0 : Field (Torus Lc) (Lie N)), Ustar₁ (expField A) = Ustar₂ (expField A) :=
    (eventually_small hN hρ).mono fun A hA => h _ (by simpa [Vs] using hA)
  refine ⟨hev.mono fun A hA => ?_, hev.mono fun A hA => ?_⟩
  · simp only [Gc, hA]
  · have hF : (fun a => Fa K W Ustar₁ (A, a)) = fun a => Fa K W Ustar₂ (A, a) := by
      funext a; simp only [Fa, hA]
    have hM : Mm K W Ustar₁ A = Mm K W Ustar₂ A := by
      ext i j; simp only [Mm, hF]
    simp only [Hc, Wc, hA, hM]

end YMFlow.M2.Proofs.FixedField.S1
