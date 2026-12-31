module

public import SigmaModel.Proofs.Tools.GramNorm.Formal
public import SigmaModel.Proofs.Step.FormalBounds.VectorNorm
import Mathlib.Tactic.FieldSimp

/-!
Absolute coefficient sums and weighted bounds for formal scalar products and kernel actions
(L1904–L1933, L1962). Use arbitrary truncation order with explicit component majorants, or
`FormalBoundsEstimates.VectorNormLe` for order seven and a single vector budget.
The corresponding vector arithmetic is already in VectorNorm.lean of FormalBounds.
-/

public section

namespace SigmaModel.Tools

open FormalBoundsEstimates

variable {X X' : Type} {ω : Leg X X' → ℝ} {d : ℕ}

/-- Kernel action on one component has an absolute sum and its usual row budget. -/
theorem formalNormLe_kerVec {ι κ : Type*} {U : ι → FormalVec X X'} {b : ι → ℝ}
    (hω : ∀ a, 0 < ω a) (A : κ → ι → ℝ) (k : κ) (a : Leg X X')
    (hU : ∀ i, ∀ j ≤ d, (PowerSeries.coeff j (U i a)).NormLe ω (b i))
    (hs : Summable fun i => |A k i| * b i) :
    Formal.SummableThrough d (fun i => A k i • U i a) ∧
      ∀ j ≤ d, (PowerSeries.coeff j (kerVec A U k a)).NormLe ω (∑' i, |A k i| * b i) :=
  formalNormLe_formalSum hω (fun i => formalNormLe_smul (hU i) (A k i)) hs

/-- An order-seven vector budget bounds each component by the budget divided by its leg weight. -/
theorem vectorNormLe_component {U : FormalVec X X'} {N : ℝ} (hω : ∀ a, 0 < ω a)
    (hU : VectorNormLe U ω N) (a : Leg X X') :
    ∀ j ≤ 7, (PowerSeries.coeff j (U a)).NormLe ω (N / ω a) := by
  obtain ⟨b, hb, hs, hN, hu⟩ := hU
  intro j hj
  exact normLe_mono (hu a j hj) (div_le_div_of_nonneg_right
    ((hs.le_tsum a (fun x _ => hb x)).trans hN) (hω a).le)

/-- Summable kernel row budgets on order-seven vectors give all required absolute sums. -/
theorem hasKernelSums_of_vectorNormLe {ι κ : Type*} {U : ι → FormalVec X X'} {N : ι → ℝ}
    (hω : ∀ a, 0 < ω a) (A : κ → ι → ℝ) (hU : ∀ i, VectorNormLe (U i) ω (N i))
    (hs : ∀ k, Summable fun i => |A k i| * N i) : FormalVec.HasKernelSums A U := by
  intro k a
  have ht : Summable (fun i => |A k i| * (N i / ω a)) := by
    simpa only [mul_div_assoc] using (hs k).div_const (ω a)
  exact (formalNormLe_kerVec hω A k a (fun i => vectorNormLe_component hω (hU i) a) ht).1

end SigmaModel.Tools
