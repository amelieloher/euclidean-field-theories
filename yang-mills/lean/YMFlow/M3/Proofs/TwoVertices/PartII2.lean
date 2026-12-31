module

public import YMFlow.M3.Proofs.TwoVertices.PartII
public import YMFlow.Lib.Misc.Misc06

/-!
# l.twovertices, helper: part (ii), the estimates at a pair

`|T - S₀| ≤ KΨS₁S₂S₃L³R⁴R⁻¹(1+D)^Pe^{-aD}` at the small pairs in the shell, and
`|S₀| ≤ KΨS₁S₂S₃L³R⁴(1+D)^Pe^{-aD}` whenever `d₂` is small and `y` in the shell (`L = (1 + log R)^C`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow YMFlow.M3

variable {N : ℕ} {b : ℕ}

/-- The lead functions of (ii) with the first label at the cell point `0`. -/
def gII (b : ℕ) (X : Lie N) {k₂ : ℕ}
    (f : Fin 3 → Option Dir → ℝ → Fin 3 → TwoVertices.STyp → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) (R : ℝ)
    (c₂ : Fin (k₂ + 3) → JSlot N) : Fin 3 → Fin 3 → Option Dir → LieIdx N → ℝ := fun a j o α =>
  lineModel X (Lib.Misc.kU 0 ((jointSiteSites b).pos (c₂ (sl a)).1)) (fun i γ => f a o R (f3 i) (sType b (c₂ (sl a)).1) γ
    (c₂ (sl a)).2 (-(jointSiteSites b).pos (c₂ (sl a)).1)) j α

/-- **The comparison summand of (ii).** -/
def S0II (b : ℕ) (X : Lie N) {k₁ k₂ : ℕ} (V₁ : ℝ → (Fin (k₁ + 3) → JSlot N) → Fin 3 → ℝ)
    (V₂ : ℝ → (Fin (k₂ + 3) → JSlot N) → Fin 3 → ℝ)
    (w : ℝ → (Fin (k₁ + 3) → JSlot N) → (Fin (k₂ + 3) → JSlot N) → ℝ)
    (f : Fin 3 → Option Dir → ℝ → Fin 3 → TwoVertices.STyp → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) (R : ℝ)
    (q : QI N b k₁ k₂) : ℝ :=
  w R q.1.1 (cB q) * coefProd ![v0 (V₁ R q.1.1), V₂ R (cB q), lineFac b (gII b X f R (cB q)) q.1.1 0 0,
    lineFac b (gII b X f R (cB q)) q.1.1 1 1, lineFac b (gII b X f R (cB q)) q.1.1 2 2] 2

/-- A lead of (ii) at the cell point `0`. -/
theorem leadII_le (X : Lie N) {f : Option Dir → ℝ → Fin 3 → TwoVertices.STyp → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ}
    {R Mu : ℝ} (hb : 1 ≤ b) (hR : 2 ≤ R)
    (hf : ∀ (o : Option Dir) (s' : JSite) (γ β : LieIdx N) (j : ℕ), j ≤ 2 →
      AnnB (f o R (f3 j) (sType b s') γ β) R (Mu * (R ^ 2) ^ j))
    (sl₁ sl₂ : JSlot N) {Y : Dir → ℝ} (hY1 : R / 2 ≤ enorm4 Y) (hY2 : enorm4 Y ≤ 3 * R)
    (hm' : enorm4 ((jointSiteSites b).pos sl₂.1 - Y) ≤ R / 16) (j : Fin 3) :
    |sLen b sl₁.1 * lineModel X (Lib.Misc.kU 0 ((jointSiteSites b).pos sl₂.1))
        (fun i γ => f (sDir sl₁.1) R (f3 i) (sType b sl₂.1) γ sl₂.2 (-(jointSiteSites b).pos sl₂.1)) j sl₁.2| ≤
      (KLm X * 37 ^ 2 * 6 * Mu) * (R ^ 2) ^ (j : ℕ) := by
  rw [← lineModel_const_mul]
  have h := lineVal X (c := sLen b sl₁.1) (P := 0) (Q := (jointSiteSites b).pos sl₂.1) hR hY1 hY2
    (by rw [Lib.Misc.enorm4_zero]; linarith) hm' (by rw [abs_of_nonneg (sLen_nonneg _)]; exact sLen_le_one hb _)
    (f := fun i γ z => f (sDir sl₁.1) R (f3 i) (sType b sl₂.1) γ sl₂.2 z)
    (fun i hi γ => hf (sDir sl₁.1) sl₂.1 γ sl₂.2 i hi) j (by omega) sl₁.2
  simpa only [zero_sub] using h

end YMFlow.M3.Proofs.TwoVertices
