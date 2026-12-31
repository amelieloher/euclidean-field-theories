module

public import Phi44.Proofs.S12.Average.ChainScore
public import Phi44.Proofs.S12.Average.ConditionedRows
import Phi44.Proofs.S1314.Cubic.ChainContraction
import Phi44.Proofs.S12.OneForm.L2Calculus
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm

/-!
# Unweighted propagated gradient estimates

The posterior score bound of paper lines 4254–4256 applies to the
successive predictions. Their second moments are bounded by the initial
second moment by the marginal identity.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Average

/-- Each propagated gradient is bounded in ordinary row norm by the
initial observable's scalar norm. -/
public theorem propagated_score_le (hBL : BrascampLieb.Stmt) (hW : SpinPotential.Regular.Stmt)
    (hCons : ChainConsistency.Stmt) (hDom : ChainDomination.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (hb : Odd b) (hm : -1 ≤ mass)
    {c : ℝ} (hc : 0 < c) :
    let Ch := depthChain b Q M mass g
    (∀ j (hj : j < M), HasBoundedHigherDerivs (Ch.stepEnergy j hj) ∧
      ∀ s, HessianGE (c * ((b : ℝ) ^ 2)⁻¹) (conditionalPotential b (Ch.stepEnergy j hj) s)) →
    ∀ (F : TorusField (Ch.extSide 0) → ℂ) (G : ∀ e, rowSpace Ch e), MemLp F 2 (Ch.extLaw 0) →
    (∀ n (hn : n ≤ M),
      let f := predictedRow Ch F (n + 1) (Nat.succ_le_succ (show n ≤ Ch.M from hn))
      IsWeakGrad (Ch.extLaw (n + 1)) f (G (n + 1)).1 ∧
        ∀ s y, partialAt f y s = (G (n + 1)).1 s y) →
    ∀ n ≤ M, cubicFieldNorm (Ch.extLaw (n + 1)) (G (n + 1)).1 ≤
      Real.sqrt (max (64 ^ 2 / 63 : ℝ) c⁻¹) * cubicNorm (Ch.extLaw 0) F := by
  intro Ch hC F G hF hG n hn
  let f := predictedRow Ch F n (show n ≤ Ch.M + 1 from hn.trans (Nat.le_succ M))
  have hf : MemLp f 2 (Ch.extLaw n) ∧ sqNorm (Ch.extLaw n) f ≤ sqNorm (Ch.extLaw 0) F := by
    cases n with
    | zero => exact ⟨hF, le_rfl⟩
    | succ k => exact cubic_spinsTo_contraction hCons b Q M mass g hg k (by omega) F hF
  have he := predictedRow_succ Ch F n (show n ≤ Ch.M from hn)
  have hh := hG n hn
  dsimp only at hh
  rw [he] at hh
  have h := chain_score_step hBL hW hCons hDom b Q M mass g hg hb hm hc hC n hn f hf.1
    (G (n + 1)).1 hh.1 (fun s y => (hh.2 s y).symm)
  have ha : 0 ≤ max (64 ^ 2 / 63 : ℝ) c⁻¹ := le_max_of_le_left (by positivity)
  have hnF : (sqNorm (Ch.extLaw n) f).toReal ≤ (sqNorm (Ch.extLaw 0) F).toReal :=
    ENNReal.toReal_mono (TwoGrad.scalar_sqNorm_ne_top hF) hf.2
  change _ ≤ _ * ∫ z, ‖f z‖ ^ 2 ∂Ch.extLaw n at h
  rw [← OneForm.sqNormReal hf.1] at h
  have hs : cubicFieldNorm (Ch.extLaw (n + 1)) (G (n + 1)).1 ^ 2 =
      ∑ y, ∫ s, ‖(G (n + 1)).1 s y‖ ^ 2 ∂Ch.extLaw (n + 1) := by
    rw [cubic_fieldNorm_sq_sum (G (n + 1)).2]
    exact Finset.sum_congr rfl fun y _ => (Real.sq_sqrt ENNReal.toReal_nonneg).trans
      (OneForm.sqNormReal ((G (n + 1)).2 y))
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  change cubicFieldNorm (Ch.extLaw (n + 1)) (G (n + 1)).1 ^ 2 ≤ _
  rw [hs, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt ENNReal.toReal_nonneg]
  exact h.trans (mul_le_mul_of_nonneg_left hnF ha)

end Phi44.Proofs.Average
