module

public import SigmaModel.Statements.FormCalc.TwoLabels
public import SigmaModel.Proofs.Cost.ExteriorTwo.DualEnergy
import Mathlib.Tactic.Positivity

/-! The finite telescope for the separated product inverse (L4842–L4858). -/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace SigmaModel.CostExteriorTwo

open FormCalc

variable {𝕜 : Type} [RCLike 𝕜] {ι κ₁ κ₂ : Type}
variable [Fintype ι] [Fintype κ₁] [Fintype κ₂] {n : ℕ}

/-- The scalar bound supplied by the finite telescope for two rotations. -/
@[expose] noncomputable def tensorBudget {ν₁ : Measure (Config κ₁ n)} {ν₂ : Measure (Config κ₂ n)}
    (φ₁ : FormSp 𝕜 ν₁ 1) (φ₂ : FormSp 𝕜 ν₂ 1) (v L : ℝ) (N : ℕ) : ℝ :=
  2 * (1 + L) * ∑ m ∈ Finset.range (N + 1), (L ^ m)⁻¹ *
    Real.sqrt (minCost (fun _ => v / L ^ m) φ₁ * minCost (fun _ => v / L ^ m) φ₂) +
      (L ^ N)⁻¹ * (‖φ₁‖ * ‖φ₂‖)

theorem tensorBudget_nonneg {ν₁ : Measure (Config κ₁ n)} {ν₂ : Measure (Config κ₂ n)}
    (φ₁ : FormSp 𝕜 ν₁ 1) (φ₂ : FormSp 𝕜 ν₂ 1) (v L : ℝ) (hL : 1 ≤ L) (N : ℕ) :
    0 ≤ tensorBudget φ₁ φ₂ v L N := by
  unfold tensorBudget
  positivity

/-- Squared duality for the separated inverse, in the extended Hodge energy. -/
theorem tensor_energy_bound (hTwo : TwoRotations.Stmt)
    (s₁ : κ₁ → ι) (s₂ : κ₂ → ι) (hs₁ : Function.Injective s₁)
    (hs₂ : Function.Injective s₂) (hc : IsCompl (Set.range s₁) (Set.range s₂))
    (U₁ : (κ₁ → Amb n) → ℝ) (U₂ : (κ₂ → Amb n) → ℝ)
    (hU₁ : ContDiff ℝ (↑(⊤ : ℕ∞)) U₁) (hU₂ : ContDiff ℝ (↑(⊤ : ℕ∞)) U₂)
    (φ₁ : FormSp 𝕜 (expLaw U₁) 1) (φ₂ : FormSp 𝕜 (expLaw U₂) 1)
    (W₁ : Config κ₁ n → Idx κ₁ n 1 → 𝕜) (W₂ : Config κ₂ n → Idx κ₂ n 1 → 𝕜)
    (hW₁ : IsClass φ₁ W₁) (hW₂ : IsClass φ₂ W₂)
    (v L : ℝ) (hv : 0 < v) (hL : 1 ≤ L) (N : ℕ) :
    let ν := expLaw fun u : ι → Amb n => U₁ (u ∘ s₁) + U₂ (u ∘ s₂)
    let F := cls ν fun q => wedgeArr (extendOne s₁ (W₁ (q ∘ s₁)))
      (extendOne s₂ (W₂ (q ∘ s₂)))
    ∀ P : FormSp 𝕜 ν 2, hodgeEnergy (fun _ => v) P ≠ ⊤ →
      (∀ᵐ q ∂ν, ∀ I : Idx ι n 2, ((I 0).1 ∈ Set.range s₁ ↔ (I 1).1 ∈ Set.range s₁) →
        (P : Config ι n → Arr 𝕜 ι n 2) q I = 0) →
      ENNReal.ofReal (‖⟪F, P⟫_𝕜‖ ^ 2) ≤
        ENNReal.ofReal (tensorBudget φ₁ φ₂ v L N ^ 2) * hodgeEnergy (fun _ => v) P := by
  intro ν F P hP hsplit
  apply le_mul_hodgeEnergy _ P hP (sq_nonneg _)
  intro T hT hTP
  have ht := (hTwo 𝕜 ι κ₁ κ₂ n s₁ s₂ hs₁ hs₂ hc U₁ U₂ hU₁ hU₂
    φ₁ φ₂ W₁ W₂ hW₁ hW₂ v hv T hT (by rw [hTP]; exact hsplit) L N hL).2
  rw [hTP] at ht
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq (by rw [mul_pow]; rfl)

end SigmaModel.CostExteriorTwo
