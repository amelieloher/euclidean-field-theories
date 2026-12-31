module

public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.S12.TransferOfGradients
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.BackwardNorm
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# The gradient of an intermediate conditional mean

Integrating the unweighted case of (T2) and using (e.chain)
gives the norm bound for the gradient at level `i` in Step 1.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.TwoGrad

/-- The (L²) bound for the differentiated reverse conditional expectation
used at line 5256, with the classical gradient as its weak representative. -/
public theorem conditional_grad_bound (hT : TransferOfGradients.Stmt)
    (hChain : ConditionalChainRule.Stmt) (hCons : ChainConsistency.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g →
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M →
      let Ch := depthChain D.b D.Q M (T.lam M) g
      ∀ J : Ch.LinkFamily, Ch.IsLinkFamily J →
      ∀ (e d : ℕ) (h : e + (d + 1) ≤ M + 1) (F : TorusField (Ch.extSide e) → ℂ)
        (GF : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ),
        IsWeakGrad (Ch.extLaw e) F GF →
        let G := classicalGrad (Ch.condExpUp e (d + 1) h F)
        IsWeakGrad (Ch.extLaw (e + (d + 1))) (Ch.condExpUp e (d + 1) h F) G ∧
        sqNormField (Ch.extLaw (e + (d + 1))) G ≤
          ENNReal.ofReal (C * (Ch.extEll e / Ch.extEll (e + (d + 1)))⁻¹ ^ 2) *
            sqNormField (Ch.extLaw e) GF := by
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and hT hChain)
  intro D hD
  obtain ⟨⟨c, hc, C, hC, hT⟩, hChain⟩ := hD
  refine ⟨C, hC, ?_⟩
  filter_upwards [hT, hChain] with g hTg hCg
  intro hg T M hM
  dsimp only
  intro J hJ e d h F GF hGF
  let Ch := depthChain D.b D.Q M (T.lam M) g
  let G := classicalGrad (Ch.condExpUp e (d + 1) h F)
  let A (ψ : TorusField (Ch.extSide e)) (_ : Unit) (u : TorusSite (Ch.extSide e)) := GF ψ u
  obtain ⟨_, hw, he⟩ := hCg T M hM J hJ e d h F GF hGF
  have heq : G = fun ψ y => Ch.linkUp J e (d + 1) h A ψ () y := funext fun ψ => funext (he ψ)
  change IsWeakGrad (Ch.extLaw (e + (d + 1))) (Ch.condExpUp e (d + 1) h F) G ∧ _
  refine ⟨(congrArg (IsWeakGrad (Ch.extLaw (e + (d + 1))) (Ch.condExpUp e (d + 1) h F))
    heq).mpr hw, ?_⟩
  have hwgt (_x : Unit) (y y' : TorusSite (levelSide D.Q D.b M 0)) :
      |Real.log (1 : ℝ) - Real.log 1| ≤ c * torusDist y y' / Ch.extEll (e + (d + 1)) := by
    simp only [sub_self, abs_zero]
    apply div_nonneg
    · exact mul_nonneg hc.le (by unfold torusDist; positivity)
    · rw [show e + (d + 1) = e + d + 1 from rfl, ObservationChain.extEll]
      positivity
  have ht := (hTg T M hM J hJ e d h).2.1 Unit (fun _ _ => 1)
    (fun _ _ => zero_lt_one) hwgt
    A (fun _ u => hGF.2.1 u)
  have ht' (ψ : TorusField (Ch.extSide (e + (d + 1)))) :
      (∑ y, ‖G ψ y‖ₑ ^ 2) ≤
        ENNReal.ofReal (C * (Ch.extEll e / Ch.extEll (e + (d + 1)))⁻¹ ^ 2) *
          Ch.condSqUp e (d + 1) h (fun x => ∑ y, ‖GF x y‖ₑ ^ 2) ψ := by
    simpa only [ObservationChain.weightAt, Complex.ofReal_one, one_mul, Fintype.sum_unique,
      A, heq] using ht ψ
  have hnorm (y : TorusSite (Ch.extSide e)) :
      AEMeasurable (fun x => ‖GF x y‖ₑ ^ 2) (Ch.extLaw e) :=
    ((hGF.2.1 y).aestronglyMeasurable.aemeasurable.enorm).pow_const _
  have hmeas : AEMeasurable (fun x => ∑ y, ‖GF x y‖ₑ ^ 2) (Ch.extLaw e) := by
    fun_prop
  obtain ⟨hm, hInt⟩ := lintegral_condSqUp hCons D.b D.Q M (T.lam M) g hg e (d + 1) h _ hmeas
  change (∫⁻ ψ, ∑ y, ‖G ψ y‖ₑ ^ 2 ∂Ch.extLaw (e + (d + 1))) ≤ _
  refine (lintegral_mono ht').trans ?_
  rw [lintegral_const_mul'' _ hm, hInt]
  rfl

end Phi44.Proofs.TwoGrad
