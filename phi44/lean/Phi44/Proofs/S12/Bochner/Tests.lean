module

public import Phi44.Proofs.S12.OneForm.L2Calculus
public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S12.OneForm.Cutoff
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination

/-! Compactly supported tests for the weighted weak gradient and generator. -/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology ComplexConjugate

public section

namespace Phi44.Proofs.Bochner

open OneForm

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem partial_mul {p q : (X → ℝ) → ℝ}
    (hp : Differentiable ℝ p) (hq : Differentiable ℝ q) (i : X) (z : X → ℝ) :
    partialAt (fun y => p y * q y) i z =
      partialAt p i z * q z + p z * partialAt q i z := by
  unfold partialAt
  change (fderiv ℝ (p * q) z) _ = _
  rw [((hp z).hasFDerivAt.mul (hq z).hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem partial_ofReal {p : (X → ℝ) → ℝ} (hp : Differentiable ℝ p) (i : X) (z : X → ℝ) :
    partialAt (fun y => (p y : ℂ)) i z = ((partialAt p i z : ℝ) : ℂ) :=
  congrArg (fun D : (X → ℝ) →L[ℝ] ℂ => D (Pi.single i 1))
    (Complex.ofRealCLM.hasFDerivAt.comp z (hp z).hasFDerivAt).fderiv

theorem partial_exp {p : (X → ℝ) → ℝ} (hp : Differentiable ℝ p) (i : X) (z : X → ℝ) :
    partialAt (fun y => Real.exp (p y)) i z = Real.exp (p z) * partialAt p i z := by
  unfold partialAt
  rw [((hp z).hasFDerivAt.exp).fderiv]
  rfl

theorem smoothWeakGrad {μ : Measure (X → ℝ)} [IsFiniteMeasure μ]
    {a : (X → ℝ) → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    IsWeakGrad μ a (classicalGrad a) := by
  refine ⟨ha.continuous.memLp_of_hasCompactSupport hc,
    fun i => (smoothPartial ha i).continuous.memLp_of_hasCompactSupport (compactPartial hc i), ?_⟩
  intro ψ hψ hψc i
  have hcψ : HasCompactSupport (fun z => (ψ z : ℂ)) := hψc.comp_left Complex.ofReal_zero
  have hsψ : ContDiff ℝ ∞ (fun z => (ψ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hψ
  have hdψ := (smoothPartial hsψ i).continuous
  have h1 := (ha.continuous.mul hdψ).integrable_of_hasCompactSupport (μ := volume) hc.mul_right
  have h2 := ((smoothPartial ha i).continuous.mul hsψ.continuous).integrable_of_hasCompactSupport
    (μ := volume) hcψ.mul_left
  have h3 := (ha.continuous.mul hsψ.continuous).integrable_of_hasCompactSupport (μ := volume) hc.mul_right
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h2 h1 h3
    (fun z _ => ha.differentiable (by simp) z) (fun z _ => hsψ.differentiable (by simp) z)
    (v := Pi.single i 1)
  change (∫ z, a z * partialAt (fun y => (ψ y : ℂ)) i z) =
    -(∫ z, partialAt a i z * (ψ z : ℂ)) at he
  change Integrable (fun z => a z * partialAt (fun y => (ψ y : ℂ)) i z) volume at h1
  simp_rw [partial_ofReal (hψ.differentiable (by simp)) i] at h1 he
  exact ⟨h1, h2, he⟩

omit [DecidableEq X] in
theorem locallyIntegrableGibbs {H : (X → ℝ) → ℝ} (hH : Continuous H) (hd : HasGibbsDensity H)
    {a : (X → ℝ) → ℂ} (ha : MemLp a 2 (gibbsLaw H)) : LocallyIntegrable a volume := by
  refine locallyIntegrable_iff.mpr fun K hK => ?_
  have hi := ha.indicator hK.measurableSet
  have hc : HasCompactSupport (K.indicator a) :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal support_indicator_subset hK.isClosed)
  have hl := (gibbsMemLpCompact hH hd hi hc).locallyIntegrable (by norm_num)
  exact (integrableOn_congr_fun (fun _ hz => indicator_of_mem hz a) hK.measurableSet).mp
    (hl.integrableOn_isCompact hK)

omit [DecidableEq X] in
theorem testIntegrable {a : (X → ℝ) → ℂ} (ha : LocallyIntegrable a volume)
    {p : (X → ℝ) → ℝ} (hp : Continuous p) (hc : HasCompactSupport p) :
    Integrable (fun z => p z • a z) volume :=
  ha.integrable_smul_left_of_hasCompactSupport hp hc

omit [DecidableEq X] in
theorem testChangeMeasure {H p : (X → ℝ) → ℝ}
    (a : (X → ℝ) → ℂ) :
    (∫ z, (Real.exp (H z) * p z) • a z ∂gibbsLaw H) =
      (∫ z, Real.exp (-H z))⁻¹ • ∫ z, p z • a z := by
  simp only [gibbsLaw, integral_tilted, div_eq_inv_mul, mul_smul]
  rw [integral_smul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change Real.exp (-H z) • Real.exp (H z) • (p z • a z) = p z • a z
  rw [← mul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

theorem weakGrad_unique {H : (X → ℝ) → ℝ} (hH : Continuous H) (hd : HasGibbsDensity H)
    {a : (X → ℝ) → ℂ} {A B : (X → ℝ) → X → ℂ}
    (hA : IsWeakGrad (gibbsLaw H) a A) (hB : IsWeakGrad (gibbsLaw H) a B) (i : X) :
    (fun z => A z i) =ᵐ[gibbsLaw H] fun z => B z i := by
  apply (tilted_absolutelyContinuous (μ := (volume : Measure (X → ℝ))) (fun z => -H z)).ae_le
  apply ae_eq_of_integral_contDiff_smul_eq
    (locallyIntegrableGibbs hH hd (hA.2.1 i)) (locallyIntegrableGibbs hH hd (hB.2.1 i))
  intro ψ hψ hψc
  simp only [Complex.real_smul, mul_comm ((ψ _ : ℝ) : ℂ)]
  exact neg_injective ((hA.2.2 ψ hψ hψc i).2.2.symm.trans (hB.2.2 ψ hψ hψc i).2.2)

end Phi44.Proofs.Bochner
