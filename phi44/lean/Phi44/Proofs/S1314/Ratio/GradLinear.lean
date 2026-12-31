module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S12.Step.GradientDifference
import Phi44.Proofs.S12.Step.PredictionLinear
import Phi44.Proofs.S1314.Cubic.ChainContraction

/-!
# Linearity of the gradients in the tested equations

Line 5262 uses the gradient difference on a normalized increment.
Linearity uses integrability under the posterior laws and differentiability
of the conditional means.
-/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Ratio

open S12Step

private theorem spinsTo_scaled_sub (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hDom : ChainDomination.Stmt) {b Q M : ℕ} [NeZero b] [NeZero Q]
    {mass g : ℝ} (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    ∀ (F U : TorusField (C.side 0) → ℂ) (c d : ℂ),
      MemLp F 2 (C.extLaw 0) → MemLp U 2 (C.extLaw 0) →
      C.spinsTo j hj (fun φ => c * F φ - d * U φ) =
        fun ψ => c * C.spinsTo j hj F ψ - d * C.spinsTo j hj U ψ := by
  intro C F U c d hF hU
  have he := spinsTo_sub hD hCons hDom hg j hj (fun φ => c * F φ) (fun φ => d * U φ)
    (hF.const_mul c) (hU.const_mul d)
  change C.spinsTo j hj (fun φ => c * F φ - d * U φ) =
    C.spinsTo j hj (fun φ => c * F φ) - C.spinsTo j hj (fun φ => d * U φ) at he
  rw [cubic_spinsTo_const_mul C j hj F c, cubic_spinsTo_const_mul C j hj U d] at he
  exact he

/-- The two gradients are linear on the normalized difference at line 5342. -/
public theorem gradDifference_scaled_sub (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hDom : ChainDomination.Stmt) {b Q M : ℕ} [NeZero b] [NeZero Q]
    {mass g : ℝ} (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    ∀ (α : ℝ) (F U : TorusField (C.side 0) → ℂ)
      (G V : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ) (c d : ℂ),
      IsWeakGrad (C.extLaw 0) F G → IsWeakGrad (C.extLaw 0) U V →
      Differentiable ℝ (C.spinsTo j hj F) → Differentiable ℝ (C.spinsTo j hj U) →
      C.gradDifference j hj α (fun φ => c * F φ - d * U φ) (fun φ x => c * G φ x - d * V φ x) =
        fun ψ y => c * C.gradDifference j hj α F G ψ y - d * C.gradDifference j hj α U V ψ y := by
  intro C α F U G V c d hF hU hDF hDU
  have he := spinsTo_scaled_sub hD hCons hDom hg j hj F U c d hF.1 hU.1
  funext ψ y
  let G' (φ : TorusField (C.side 0)) := ∑ x, (C.spinBlockSum j hj y x : ℂ) * G φ x
  let V' (φ : TorusField (C.side 0)) := ∑ x, (C.spinBlockSum j hj y x : ℂ) * V φ x
  have hB : (fun φ => ∑ x, (C.spinBlockSum j hj y x : ℂ) * (c * G φ x - d * V φ x)) =
      fun φ => c * G' φ - d * V' φ := by
    funext φ
    simp only [G', V', mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  have hlin := spinsTo_scaled_sub hD hCons hDom hg j hj G' V' c d
    (memLp_finsetSum _ fun x _ => (hF.2.1 x).const_mul _)
    (memLp_finsetSum _ fun x _ => (hU.2.1 x).const_mul _)
  have heGrad : classicalGrad (C.spinsTo j hj (fun φ => c * F φ - d * U φ)) ψ y =
      c * classicalGrad (C.spinsTo j hj F) ψ y - d * classicalGrad (C.spinsTo j hj U) ψ y := by
    rw [he]
    change fderiv ℝ (c • C.spinsTo j hj F - d • C.spinsTo j hj U) ψ (Pi.single y 1) = _
    rw [fderiv_sub ((hDF ψ).const_smul c) ((hDU ψ).const_smul d), fderiv_const_smul (hDF ψ) c,
      fderiv_const_smul (hDU ψ) d]
    rfl
  unfold ObservationChain.gradDifference
  simp only [ObservationChain.spinsToField]
  rw [hB, hlin, heGrad]
  ring

/-- The rows of the gradient difference are square integrable. -/
public theorem gradDifference_rows (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    ∀ (α : ℝ) (F : TorusField (C.side 0) → ℂ)
      (G : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ),
      (∀ i, MemLp (fun φ => G φ i) 2 (C.extLaw 0)) →
      (∀ y, MemLp (fun ψ => classicalGrad (C.spinsTo j hj F) ψ y) 2 (C.extLaw (j + 1))) →
      ∀ y, MemLp (fun ψ => C.gradDifference j hj α F G ψ y) 2 (C.extLaw (j + 1)) := by
  intro C α F G hG hGrad y
  have hB := (spinsTo_memLp hD hCons hg j hj
    (fun φ => ∑ x, (C.spinBlockSum j hj y x : ℂ) * G φ x)
    (memLp_finsetSum _ fun i _ => (hG i).const_mul _)).1
  exact ((hGrad y).const_mul _).sub (hB.const_mul _)

end Phi44.Proofs.Ratio
