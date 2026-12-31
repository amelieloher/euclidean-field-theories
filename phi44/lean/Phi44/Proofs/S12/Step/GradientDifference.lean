module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S12.Step.PredictionLinear
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional

/-! Linearity and the square-integrable rows of the two gradients in
(e.difference), needed to use (T1) on the recent response. -/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.S12Step

open TwoGrad

theorem spinsTo_memLp (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    ∀ F : TorusField (C.side 0) → ℂ, MemLp F 2 (C.extLaw 0) →
      MemLp (C.spinsTo j hj F) 2 (C.extLaw (j + 1)) ∧
        sqNorm (C.extLaw (j + 1)) (C.spinsTo j hj F) ≤ sqNorm (C.extLaw 0) F := by
  intro C F hF
  have aux {e n : ℕ} (a : e = n) (U : TorusField (C.extSide e) → ℂ) (B : ℝ≥0∞)
      (h : MemLp U 2 (C.extLaw e) ∧ sqNorm (C.extLaw e) U ≤ B) :
      MemLp (fun ψ => U (castField (congrArg C.extSide a.symm) ψ)) 2 (C.extLaw n) ∧
        sqNorm (C.extLaw n) (fun ψ => U (castField (congrArg C.extSide a.symm) ψ)) ≤ B := by
    subst n
    exact h
  exact aux (Nat.zero_add (j + 1)) _ _ (condExpUp_memLp hD hCons b Q M mass g hg 0 (j + 1) (by omega) F hF)

theorem gradDifference_memLp (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    ∀ (F : TorusField (C.side 0) → ℂ) (G : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ),
      (∀ i, MemLp (fun φ => G φ i) 2 (C.extLaw 0)) →
      (∀ y, MemLp (fun ψ => classicalGrad (C.spinsTo j hj F) ψ y) 2 (C.extLaw (j + 1))) →
      ∀ y, MemLp (fun ψ => C.gradDifference j hj 1 F G ψ y) 2 (C.extLaw (j + 1)) := by
  intro C F G hG hGrad y
  have hB := (spinsTo_memLp hD hCons hg j hj
    (fun φ => ∑ x, (C.spinBlockSum j hj y x : ℂ) * G φ x)
    (memLp_finsetSum _ fun i _ => (hG i).const_mul _)).1
  exact ((hGrad y).const_mul _).sub (hB.const_mul _)

theorem gradDifference_sub (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hDom : ChainDomination.Stmt) {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ}
    (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    ∀ (F U : TorusField (C.side 0) → ℂ)
      (G V : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ),
      IsWeakGrad (C.extLaw 0) F G → IsWeakGrad (C.extLaw 0) U V →
      Differentiable ℝ (C.spinsTo j hj F) → Differentiable ℝ (C.spinsTo j hj U) →
      C.gradDifference j hj 1 (F - U) (fun φ x => G φ x - V φ x) =
        fun ψ y => C.gradDifference j hj 1 F G ψ y - C.gradDifference j hj 1 U V ψ y := by
  intro C F U G V hF hU hDF hDU
  have he : C.spinsTo j hj (F - U) = C.spinsTo j hj F - C.spinsTo j hj U :=
    spinsTo_sub hD hCons hDom hg j hj F U hF.1 hU.1
  funext ψ y
  let G' (φ : TorusField (C.side 0)) := ∑ x, (C.spinBlockSum j hj y x : ℂ) * G φ x
  let V' (φ : TorusField (C.side 0)) := ∑ x, (C.spinBlockSum j hj y x : ℂ) * V φ x
  have hB : (fun φ => ∑ x, (C.spinBlockSum j hj y x : ℂ) * (G φ x - V φ x)) = G' - V' := by
    funext φ
    simp only [G', V', mul_sub, Finset.sum_sub_distrib, Pi.sub_apply]
  have hlin : C.spinsTo j hj (G' - V') = C.spinsTo j hj G' - C.spinsTo j hj V' :=
    spinsTo_sub hD hCons hDom hg j hj G' V'
      (memLp_finsetSum _ fun x _ => (hF.2.1 x).const_mul _)
      (memLp_finsetSum _ fun x _ => (hU.2.1 x).const_mul _)
  have heGrad : classicalGrad (C.spinsTo j hj (F - U)) ψ y =
      classicalGrad (C.spinsTo j hj F) ψ y - classicalGrad (C.spinsTo j hj U) ψ y := by
    rw [he, classicalGrad, partialAt, fderiv_sub (hDF ψ) (hDU ψ), _root_.sub_apply]
    rfl
  change _ - (1 : ℝ) * C.spinsTo j hj _ ψ = _
  unfold ObservationChain.gradDifference
  simp only [ObservationChain.spinsToField] at *
  rw [hB, hlin, heGrad]
  simp only [Pi.sub_apply, Complex.ofReal_one, one_mul]
  ring

end Phi44.Proofs.S12Step
