module

public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.S12.TransferOfGradients
public import Phi44.Statements.S1314.Source
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.FieldPairing
import Phi44.Proofs.S1314.TwoGrad.GradientBound
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.TwoGrad.TransferPairing
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Passing the first gradient through level i

Step 1 of Lemma 14.4, lines 5252–5256. The test gradient and its
generator are supplied with the bounds of Lemma 12.8.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.TwoGrad

private theorem transport_cond_grad (C : ObservationChain) {e e' : ℕ} (he : e = e')
    (f : TorusField (C.extSide e) → ℂ)
    (h : IsWeakGrad (C.extLaw e) f (classicalGrad f)) :
    let f' (φ : TorusField (C.extSide e')) := f (castField (congrArg C.extSide he.symm) φ)
    IsWeakGrad (C.extLaw e') f' (classicalGrad f') ∧
      sqNormField (C.extLaw e') (classicalGrad f') = sqNormField (C.extLaw e) (classicalGrad f) := by
  subst e'
  exact ⟨h, rfl⟩

/-- Step 1, including the scale factor acquired from (T1). -/
public theorem transfer_through_level (hT : TransferOfGradients.Stmt)
    (hC : ConditionalChainRule.Stmt) (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hSpins : SpinsToDomain.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g →
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M →
      let Ch := depthChain D.b D.Q M (T.lam M) g
      ∀ J : Ch.LinkFamily, Ch.IsLinkFamily J →
      ∀ (i d : ℕ) (hj : i + 1 + d ≤ M)
        (F : TorusField (D.side M) → ℂ) (GF : TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsWeakGrad (T.gibbs M) F GF →
        let j := i + 1 + d
        let μ := T.law M j
        let Fi := Ch.spinsTo i (by change i ≤ M; omega) F
        let Gi := classicalGrad Fi
        let G₁ := Ch.condExpUpField (i + 1) (d + 1) (by change i + 1 + (d + 1) ≤ M + 1; omega)
          (fun ψ y => ∑ x, (Ch.blockSum (i + 1) (d + 1) (by change i + 1 + (d + 1) ≤ M + 1; omega) y x : ℂ) * Gi ψ x)
        let G₂ := Ch.spinsToField j hj
          (fun ψ y => ∑ x, (Ch.spinBlockSum j hj y x : ℂ) * GF ψ x)
        ∀ (f h : TorusField (D.levSide M j) → ℂ)
          (v : TorusField (D.levSide M j) → TorusSite (D.levSide M j) → ℂ),
          IsWeakGenerator μ f v h →
          ∀ (α σ K : ℝ), 0 ≤ σ → 0 ≤ K → 0 ≤ T.coup M i →
            Real.sqrt σ * Real.sqrt (sqNormField μ v).toReal ≤ K → Real.sqrt (sqNorm μ h).toReal ≤ K →
            Real.sqrt σ * ‖l2InnerField μ v (Ch.gradDifference j hj α F GF) -
              l2InnerField μ v (fun ψ y => ((D.ell i)⁻¹ : ℂ) * G₁ ψ y - (α : ℂ) * G₂ ψ y)‖ ≤
                C * K * (T.coup M i + σ) ^ (1 / 4 : ℝ) *
                  Real.sqrt (sqNormField (T.gibbs M) GF).toReal := by
  refine MobilityAux.tunedEventually_mono ?_
    (MobilityAux.tunedEventually_and hT (conditional_grad_bound hT hC hCons))
  intro D hData
  obtain ⟨⟨_, _, A, hA, hT⟩, B, hB, hGrad⟩ := hData
  refine ⟨A * Real.sqrt B, by positivity, ?_⟩
  filter_upwards [hT, hGrad] with g hTg hGradg
  intro hg T M hM
  dsimp only
  intro J hJ i d hj F GF hGF f h v hgen α σ K hσ hK hgi hv hh
  let Ch := depthChain D.b D.Q M (T.lam M) g
  let j := i + 1 + d
  let μ := T.law M j
  let Fi := Ch.spinsTo i (by change i ≤ M; omega) F
  let Gi := classicalGrad Fi
  let G₁ : TorusField (D.levSide M j) → TorusSite (D.levSide M j) → ℂ :=
    Ch.condExpUpField (i + 1) (d + 1) (by change i + 1 + (d + 1) ≤ M + 1; omega)
      (fun ψ y => ∑ x, (Ch.blockSum (i + 1) (d + 1) (by change i + 1 + (d + 1) ≤ M + 1; omega) y x : ℂ) * Gi ψ x)
  let G₂ := Ch.spinsToField j hj
    (fun ψ y => ∑ x, (Ch.spinBlockSum j hj y x : ℂ) * GF ψ x)
  have hGF' : IsWeakGrad (Ch.extLaw 0) F GF := hGF
  have hT₂ := hGradg hg T M hM J hJ 0 i (by omega) F GF hGF'
  obtain ⟨hGi, hGeq⟩ := transport_cond_grad Ch (Nat.zero_add (i + 1))
    (Ch.condExpUp 0 (i + 1) (by change 0 + (i + 1) ≤ M + 1; omega) F) hT₂.1
  change IsWeakGrad (Ch.extLaw (i + 1)) Fi Gi at hGi
  change sqNormField (Ch.extLaw (i + 1)) Gi = _ at hGeq
  have hℓ : 0 < D.ell i := pow_pos (by exact_mod_cast D.b_pos) _
  have hGiBd : Real.sqrt (sqNormField (Ch.extLaw (i + 1)) Gi).toReal ≤
      Real.sqrt B * D.ell i * Real.sqrt (sqNormField (T.gibbs M) GF).toReal := by
    rw [hGeq]
    have h := hT₂.2
    change sqNormField (Ch.extLaw (0 + (i + 1))) (classicalGrad (Ch.condExpUp 0 (i + 1) _ F)) ≤
      ENNReal.ofReal (B * (Ch.extEll 0 / Ch.extEll (0 + (i + 1)))⁻¹ ^ 2) *
        sqNormField (T.gibbs M) GF at h
    have he : (Ch.extEll 0 / Ch.extEll (0 + (i + 1)))⁻¹ = D.ell i := by
      rw [Nat.zero_add]
      change (1 / (D.b : ℝ) ^ i)⁻¹ = _
      rw [one_div, inv_inv]
      rfl
    rw [he] at h
    have hReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (sqNormField_ne_top hGF.2.1)) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hB.le (sq_nonneg _))] at hReal
    have hh := Real.sqrt_le_sqrt hReal
    rw [Real.sqrt_mul (mul_nonneg hB.le (sq_nonneg _)), Real.sqrt_mul hB.le, Real.sqrt_sq hℓ.le] at hh
    exact hh
  have hG₁ (y : TorusSite (D.levSide M j)) : MemLp (fun ψ => G₁ ψ y) 2 μ := by
    apply (condExpUp_memLp hD hCons D.b D.Q M (T.lam M) g hg (i + 1) (d + 1) (by omega) _ ?_).1
    exact memLp_finsetSum _ fun x _ => (hGi.2.1 x).const_mul _
  have hG₂ (y : TorusSite (D.levSide M j)) : MemLp (fun ψ => G₂ ψ y) 2 μ :=
    (hSpins D.b D.Q M (T.lam M) g hg _
      (memLp_finsetSum _ fun x _ => (hGF.2.1 x).const_mul _) j hj).1
  have hGj := (hGradg hg T M hM J hJ (i + 1) d (by omega) Fi Gi hGi).1
  let E : TorusField (D.levSide M j) → TorusSite (D.levSide M j) → ℂ := fun ψ y =>
    (↑(D.ell i / D.ell j) : ℂ) * classicalGrad (Ch.condExpUp (i + 1) (d + 1) (by change i + 1 + (d + 1) ≤ M + 1; omega) Fi) ψ y - G₁ ψ y
  have hE (y : TorusSite (D.levSide M j)) : MemLp (fun ψ => E ψ y) 2 μ :=
    ((hGj.2.1 y).const_mul _).sub (hG₁ y)
  have ht := (hTg T M hM J hJ (i + 1) d (by omega)).1 Fi Gi hGi f v h hgen
  have ht' : ‖l2InnerField μ v E‖ ≤
      A * (T.coup M i * (sqNormField μ v).toReal + (sqNorm μ h).toReal) ^ (1 / 4 : ℝ) *
        (sqNormField μ v).toReal ^ (1 / 4 : ℝ) *
        (Real.sqrt B * D.ell i * Real.sqrt (sqNormField (T.gibbs M) GF).toReal) :=
    ht.trans (mul_le_mul_of_nonneg_left hGiBd (by positivity))
  exact transfer_pairing_error Ch i d hj α F GF Gi v μ σ (T.coup M i) _ _ K A
    (Real.sqrt B) _ hσ hgi ENNReal.toReal_nonneg ENNReal.toReal_nonneg hK hA.le
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hv hh hgen.1.2.1 hE
    (fun y => ((hG₁ y).const_mul _).sub ((hG₂ y).const_mul _)) ht'

end Phi44.Proofs.TwoGrad
