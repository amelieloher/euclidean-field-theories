module

public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.S1314.Source
public import Phi44.Statements.S12.TransferOfGradients
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.FieldPairing
import Phi44.Proofs.S1314.TwoGrad.GradientBound
import Phi44.Proofs.S1314.TwoGrad.TransferNorms
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Norms of the intermediate gradient and the two transferred rows

The ambient torus at level zero and the extended spin level
have the same field law. Keeping the casts in this lemma
lets the transfer estimates use fields on their native tori.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.TwoGrad

private theorem native_grad_transport (C : ObservationChain) {e n : ℕ} (h : e = n)
    (F : TorusField (C.extSide e) → ℂ) (hF : IsWeakGrad (C.extLaw e) F (classicalGrad F)) :
    let V (φ : TorusField (C.extSide n)) := F (castField (congrArg C.extSide h.symm) φ)
    IsWeakGrad (C.extLaw n) V (classicalGrad V) ∧
      sqNormField (C.extLaw n) (classicalGrad V) = sqNormField (C.extLaw e) (classicalGrad F) := by
  subst n
  exact ⟨hF, rfl⟩

/-- The differentiated spin conditional expectation has the
unweighted (T2) norm estimate at any level. -/
public theorem spin_conditioned_gradient (hT : TransferOfGradients.Stmt)
    (hChain : ConditionalChainRule.Stmt) (hCons : ChainConsistency.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g →
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M →
      let Ch := depthChain D.b D.Q M (T.lam M) g
      ∀ J : Ch.LinkFamily, Ch.IsLinkFamily J →
      ∀ (i : ℕ) (hi : i ≤ M)
        (F : TorusField (D.side M) → ℂ) (GF : TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsWeakGrad (T.gibbs M) F GF →
        let Fi := Ch.spinsTo i hi F
        let Gi := classicalGrad Fi
        IsWeakGrad (T.law M i) Fi Gi ∧
          Real.sqrt (sqNormField (T.law M i) Gi).toReal ≤
            C * D.ell i * Real.sqrt (sqNormField (T.gibbs M) GF).toReal := by
  refine MobilityAux.tunedEventually_mono ?_ (conditional_grad_bound hT hChain hCons)
  intro D hD
  obtain ⟨C,hC,h⟩ := hD
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  filter_upwards [h] with g h
  intro hg T M hM Ch J hJ i hi F GF hGF Fi Gi
  have hh := h hg T M hM J hJ 0 i (by omega) F GF hGF
  obtain ⟨hGi,hEq⟩ := native_grad_transport Ch (Nat.zero_add (i + 1))
    (Ch.condExpUp 0 (i + 1) (by change 0 + (i + 1) ≤ M + 1; omega) F) hh.1
  change IsWeakGrad (T.law M i) Fi Gi at hGi
  change sqNormField (T.law M i) Gi = _ at hEq
  have hℓ : 0 < D.ell i := pow_pos (by exact_mod_cast D.b_pos) _
  have h := hh.2
  change sqNormField (Ch.extLaw (0 + (i + 1))) (classicalGrad (Ch.condExpUp 0 (i + 1) _ F)) ≤
    ENNReal.ofReal (C * (Ch.extEll 0 / Ch.extEll (0 + (i + 1)))⁻¹ ^ 2) *
      sqNormField (T.gibbs M) GF at h
  have he : (Ch.extEll 0 / Ch.extEll (0 + (i + 1)))⁻¹ = D.ell i := by
    rw [Nat.zero_add]
    change (1 / (D.b : ℝ) ^ i)⁻¹ = _
    rw [one_div, inv_inv]
    rfl
  rw [← hEq, he] at h
  have hReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (sqNormField_ne_top hGF.2.1)) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC.le (sq_nonneg _))] at hReal
  have hN := Real.sqrt_le_sqrt hReal
  rw [Real.sqrt_mul (mul_nonneg hC.le (sq_nonneg _)), Real.sqrt_mul hC.le, Real.sqrt_sq hℓ.le] at hN
  exact ⟨hGi,hN⟩

/-- The rows in (5175) belong to the level-(j) (L²) space
and their norms are controlled by the input gradients. -/
public theorem transferred_rows_l2 (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hSpins : SpinsToDomain.Stmt) (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (hg : 0 < g) (hb : Odd b) (i d : ℕ) (hj : i + 1 + d ≤ M) :
    let Ch := depthChain b Q M mass g
    let j := i + 1 + d
    let μ := Ch.extLaw (j + 1)
    let hi := show i + 1 + (d + 1) ≤ Ch.M + 1 by change i + 1 + (d + 1) ≤ M + 1; omega
    1 < Ch.side j →
    ∀ (U : TorusField (Ch.side 0) → TorusSite (Ch.side 0) → ℂ)
      (V : TorusField (Ch.side i) → TorusSite (Ch.side i) → ℂ),
      (∀ x, MemLp (fun φ => U φ x) 2 (Ch.extLaw 0)) →
      (∀ x, MemLp (fun φ => V φ x) 2 (Ch.extLaw (i + 1))) →
      let G₁ := Ch.condExpUpField (i + 1) (d + 1) hi
        (fun ψ y => ∑ x, (Ch.blockSum (i + 1) (d + 1) hi y x : ℂ) * V ψ x)
      let G₂ := Ch.spinsToField j hj
        (fun ψ y => ∑ x, (Ch.spinBlockSum j hj y x : ℂ) * U ψ x)
      (∀ y, MemLp (fun φ => G₁ φ y) 2 μ) ∧ (∀ y, MemLp (fun φ => G₂ φ y) 2 μ) ∧
        Real.sqrt (sqNormField μ G₁).toReal ≤ Real.sqrt (sqNormField (Ch.extLaw (i + 1)) V).toReal ∧
        Real.sqrt (sqNormField μ G₂).toReal ≤ Real.sqrt (sqNormField (Ch.extLaw 0) U).toReal := by
  intro Ch j μ hi hN U V hU hV G₁ G₂
  have h := transfer_input_norms hD hCons b Q M mass g hg hb i d hj hN U V hU hV
  refine ⟨?_,?_,Real.sqrt_le_sqrt h.1,Real.sqrt_le_sqrt h.2⟩
  · intro y
    exact (condExpUp_memLp hD hCons b Q M mass g hg (i+1) (d+1) hi _
      (memLp_finsetSum _ fun x _ => (hV x).const_mul _)).1
  · intro y
    exact (hSpins b Q M mass g hg _ (memLp_finsetSum _ fun x _ => (hU x).const_mul _) j hj).1

end Phi44.Proofs.TwoGrad
