module

public import SigmaModel.Proofs.Step.NominalFold.FamilyBounds
public import SigmaModel.Statements.Step.ContractAssembly

/-! Polynomial budget at the nominal strength (L2082–L2095). -/

public section

namespace SigmaModel.NominalFold

theorem growth_budget {X : StepData} (h : X.IsNormal) {m m' : ℕ} {K K' : ℝ}
    (hm : m ≤ m') (hK : 1 ≤ K) (hKK : K ≤ K') :
    K * X.eps ^ 2 * X.big ^ m ≤ K' * X.eps ^ 2 * X.big ^ m' := by
  exact mul_le_mul (mul_le_mul_of_nonneg_right hKK (sq_nonneg _))
    (pow_le_pow_right₀ h.big hm) (pow_nonneg (zero_le_one.trans h.big) _)
    (mul_nonneg (zero_le_one.trans (hK.trans hKK)) (sq_nonneg _))

theorem nominal_poly_uniform (hN : NominalTerms.Stmt)
    (hI : StepIncrementBound.Stmt) (hS : LargeStep.Stmt)
    (n : ℕ) (Cl : StepClass) (s : ℝ) (hn : 3 ≤ n) (hCl : Cl.IsValid) (hs : 0 ≤ s) :
    Uniformly n Cl fun m K X => ∀ (𝕜 : Type) [RCLike 𝕜] (e v : Amb n) (hf : IsFrame e v),
      let R := X.restoration (⟨0, 0, 0⟩ : BulkPart 𝕜 n) hf
      let P := R.polyRaw ((X.b : 𝕜) + (X.increment n : 𝕜))
      P.IsLocal Periods.plane 8 X.u' ∧
        P.NormLe Periods.plane 8 X.M' X.u' s (K * X.eps ^ 2 * X.big ^ m) := by
  have hn₂ : 2 ≤ n := by omega
  have hN' : Uniformly n Cl fun m K X =>
      ∀ (𝕜 : Type) [RCLike 𝕜] (e v : Amb n) (hf : IsFrame e v) (B : 𝕜),
        ‖B - (X.b : 𝕜)‖ ≤ X.b / 4 →
        let R := X.restoration (⟨0, 0, 0⟩ : BulkPart 𝕜 n) hf
        (R.polyRaw B).IsLocal Periods.plane 8 X.u' ∧
          (R.polyRaw B).NormLe Periods.plane 8 X.M' X.u' s (K * X.eps ^ 2 * X.big ^ m) :=
    Uniformly.mono hn₂ (hN n Cl s hn hCl hs) fun _ _ _ _ _ h 𝕜 _ e v hf B hB =>
      ⟨(h 𝕜 e v hf B hB).1, (h 𝕜 e v hf B hB).2.1⟩
  have hBoth := Uniformly.and hn₂ (nominalStrengthDomain hI hS n Cl hn hCl) hN'
    (fun _ _ _ _ _ _ _ _ _ h => h) (by
      intro m m' K K' X hx hm hk hkk h 𝕜 _ e v hf B hB
      obtain ⟨hl, hb⟩ := h 𝕜 e v hf B hB
      exact ⟨hl, hb.mono_budget (growth_budget hx hm hk hkk)⟩)
  refine Uniformly.mono hn₂ hBoth ?_
  intro m K X _ _ h 𝕜 _ e v hf
  apply h.2 𝕜 e v hf
  simpa only [add_sub_cancel_left, RCLike.norm_ofReal] using h.1


end SigmaModel.NominalFold
