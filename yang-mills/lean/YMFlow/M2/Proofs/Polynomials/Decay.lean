module

public import YMFlow.M2.Statements.OneStep
public import YMFlow.M1.Statements.Gauss

/-!
# Polynomials, helper: the kernels `Γ^Λ`, `J^Λ` of the data, uniformly in the data

From M1 Statement 4.9 (vi) for the class of the kernels `D²W_0(1)` with the bounds `c`, `C_j`, `CW` (the fact
`ClassFact`, the lemma `exists_class` of the HSEquation proof, requested for the library): one rate `c₀ > 0` and one
constant `C₀ ≥ 1` with `|Γ^Λ(e,e')| ≤ C₀ e^{-c₀|e-e'|}` and `|J^Λ(e,f)| ≤ C₀ e^{-c₀|e-bf|}` for every `W_0` with these
bounds and every pair of tori of a flow.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M2.Proofs.Polynomials

variable {N : ℕ} {ε : ℝ}

/-- The kernels of local terms with the bounds `c`, `C_j`, `C₂` lie in one class of M1 Statement 4.9 (the statement of
`YMFlow.M2.Proofs.HSEquation.LR.exists_class`). -/
def ClassFact (N : ℕ) : Prop :=
  ∀ {c : ℝ}, 0 < c → ∀ (Cj : ℕ → ℝ) (C₂ : ℝ), ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
    ∀ W : LocalTerms N c Cj, SecondDerivBounds W C₂ → InClass η (c / 2) W.kernel

/-- **The uniform decay of `Γ^Λ` and `J^Λ`.** -/
theorem exists_decay (hCl : ClassFact N) {K : Construction N ε} (hFl : Fluctuation.Stmt N ε K) {c : ℝ}
    (hc : 0 < c) (Cj : ℕ → ℝ) (CW : ℝ) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 1 ≤ C₀ ∧ ∀ W0 : LocalAction N c Cj, SecondDerivBounds W0.toLocalTerms CW →
      ∀ (F : Flow K) (m : ℕ), F.Def (m + 1) →
        (∀ e e', |torusGamma K W0 (F.side (m + 1)) (F.side m) e e'| ≤
          C₀ * Real.exp (-(c₀ * (pdist e.1 e'.1 : ℝ)))) ∧
        (∀ e f, |jmapT K.params (F.side (m + 1)) (F.side m) W0.kernel e f| ≤
          C₀ * Real.exp (-(c₀ * (pdist e.1 (M2.coarsePosT K.b (F.side m) f.1) : ℝ)))) := by
  obtain ⟨η, hη, hη1, hcl⟩ := hCl hc Cj CW
  obtain ⟨cF, CF, hcF, hB⟩ := hFl η (c / 2) hη hη1 (half_pos hc)
  refine ⟨cF, max CF 1, hcF, le_max_right _ _, fun W0 hW0 F m hm1 => ?_⟩
  have h6 := (hB W0.kernel (hcl W0.toLocalTerms hW0)).2.2.2.2.2 (F.side (m + 1)) (F.side m)
    (F.side_succ hm1)
  refine ⟨fun e e' => ?_, fun e f => ?_⟩
  · exact (h6.2.2.2.2.2.2.2.2.1 e e').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · exact (h6.2.2.2.2.2.2.2.2.2.1 e f).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

end YMFlow.M2.Proofs.Polynomials
