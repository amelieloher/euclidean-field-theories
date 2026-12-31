module

public import YMFlow.M1.Proofs.PolyZero.Row

/-!
# PolyZero, helper: Statement 6.13 gives `RowGood`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.PolyZero

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The bound `F_e = C (log α)^{(2D+8)d} e^{-ν r_e}` of Statement 6.13. -/
def feBound (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (𝒴 : Finset (Pt (Torus (F.side (m + 1)))))
    (C : ℝ) (d : ℕ) (D ν : ℝ) (e : Link (Torus (F.side m))) : ℝ :=
  C * Real.log (F.βs m) ^ ((2 * D + 8) * d) *
    Real.exp (-(ν * fineDist (F.side_succ hm1) 𝒴 e))

theorem fe_apply (hFe : Fe.Stmt N ε K) (d : ℕ) :
    ∃ Cg : ℝ, ∀ D : ℝ, 6 ≤ D → ∃ C : ℝ, ∀ ν : ℝ, 0 < ν →
      ∀ (c₁ : ℝ) (χ₀ : ℝ → ℝ) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
        (S : EventSetting F m hm1 c₁ χ₀ D) (𝒴 : Finset (Pt (Torus (F.side (m + 1)))))
        (f : MvPolynomial (LocalVar K.b (F.side (m + 1)) (F.side m) N) ℝ),
        AdmissibleCentres S.o S.RY (F.βs m) 𝒴 → f.totalDegree ≤ d →
        IsLocalAt (F.side_succ hm1) f 𝒴 ν →
        RowGood F m hm1 D (localEval f) (feBound F m hm1 𝒴 C d D ν) ∧
        ∀ (B : Field (Torus (F.side (m + 1))) (Lie N)) (r : ℝ), 0 ≤ r → (∀ f', ‖B f'‖ ≤ r) →
          |F.ZExp m hm1 (localEval f) B| ≤ Cg * (1 + r) ^ d := by
  obtain ⟨Cg, hCg⟩ := hFe d
  refine ⟨Cg, fun D hD => ?_⟩
  obtain ⟨C, hC⟩ := hCg D hD
  refine ⟨C, fun ν hν c₁ χ₀ F m hm1 S 𝒴 f hadm hdeg hloc => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hC ν hν c₁ χ₀ F m hm1 S 𝒴 f hadm hdeg hloc
  refine ⟨⟨h1, fun e he => (h2 e he).2.1, fun e he => (h2 e he).2.2.1,
    fun e he A B hA0 hA hB => (h2 e he).2.2.2 A B hA0 hA hB⟩, h3⟩

end YMFlow.M1.PolyZero
