module

public import SigmaModel.Proofs.Cost.FixedRotation.Core
public import SigmaModel.Proofs.Cost.Copied.Pairing

/-! Turning the lifted one-label estimate into a slow norm bound, L4923–L4926. -/

public section

open MeasureTheory
open scoped ENNReal
namespace SigmaModel.CostFixedRotation

open FormCalc Bg.MixedNorm CostCopied CostLiftOne CostTraceLow

variable {n J L : ℕ} [NeZero L] {t : ℕ → ℕ} [∀ i, NeZero (t i)] {φ : ℝ → ℝ}
local notation "X" => rectChain t t
local notation "G" => Site (t 0) (t 0)
local notation "Ξ" => TorusChain.LocHistory (rectChain t t) J n
local notation "g" => fun _ => ordinaryGrid φ L

theorem label_slow (hDual : NormDual.Stmt) (D : ℕ → LiftStepData n L)
    (b B Ag : ℕ → ℝ) (β r m q C Csupp : ℝ) (j i : ℕ) (hi : i ≤ J) (a : G)
    (hn : 3 ≤ n) (hβ : 0 < β) (hr : 0 < r) (hm : 1 < m) (hC : 0 ≤ C)
    (hreg : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i)
    (hs : ∀ l < i, LiftSmoothKernel ((D l).kernel X l))
    (hOne : OneLabelsAt (J := J) (t := t) ⟨g,b,β,D,0,1⟩ B j i a r m q C Csupp)
    [IsProbabilityMeasure ((X).locHistoryLaw (n := n) g b β J)]
    (F : FutureArray X n J i)
    (hS : let w := ⌈Csupp*(L : ℝ)^i*(1+Real.log (B i))^18⌉₊
      (X).pinDescendants g i F.sites ⊆
        (square (a+((w : ZMod (t 0)),(w : ZMod (t 0)))) (L^j-2*w) : Set G)) :
    slowNorm β r (square a (L^j)) (2*m) ((X).pinHatOne D g b i F.coeff)
      (torusLaw β (t 0) (t 0) n) ≤
        ENNReal.ofReal (C*(L : ℝ)^i*Real.sqrt (B i/β)*
          squareNorm ((X).locHistoryLaw g b β J) q (fun α ω => F.coeff ω α)) := by
  let W := (X).pinHatOne D g b i F.coeff
  let μ := (X).locHistoryLaw (n := n) g b β J
  have hW : ∀ I, Measurable (fun η => W η I) ∧ ∃ C, ∀ η, ‖W η I‖ ≤ C := by
    rw [show W = hatArray X g b (liftedForm D F) from liftHatOne_eq D g b F]
    exact hatArray_component X g b Ag (by omega) β hreg _ (liftedForm_continuous D hi hs F)
  apply slowNorm_of_label hDual (by omega) hβ hr hm _ W hW _ (by
    have : 0 ≤ squareNorm μ q (fun α ω => F.coeff ω α) := Real.sqrt_nonneg _
    positivity)
  intro v hv V dV hV hdV hGraph hNorm
  unfold OneLabelsAt at hOne
  exact hOne v hv (fun α ω => F.coeff ω α)
    (fun α => ⟨future_eval F.coeff F.future α,F.memLp μ q α⟩)
    (fun α ω hne x hx => hS (by
      change owner (φ := φ) (L := L) i x ∈ F.sites
      change owner (φ := φ) (L := L) i x ∈ ({α.1} : Set _) at hx
      rw [Set.mem_singleton_iff.mp hx]
      exact ⟨ω,α.2,by simpa using hne⟩))
    V dV hV hdV hGraph hNorm

end SigmaModel.CostFixedRotation
