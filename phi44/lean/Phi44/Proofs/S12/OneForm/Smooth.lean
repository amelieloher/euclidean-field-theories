module

public import Phi44.Defs.S12.WeakCalculus
public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S7b.HsBl.Scalar
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The two integrations by parts in (e.oneform), paper lines 4151–4155. -/

public section

open MeasureTheory
open scoped ContDiff ComplexConjugate

namespace Phi44.Proofs.OneForm

variable {X : Type*} [Fintype X] [DecidableEq X]

@[expose] noncomputable def adjoint (H : (X → ℝ) → ℝ) (i : X) (a : (X → ℝ) → ℂ) (z : X → ℝ) :
    ℂ :=
  -partialAt a i z + (sitePartial i H z : ℂ) * a z

theorem smoothPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : (X → ℝ) → E} (ha : ContDiff ℝ ∞ a) (i : X) :
    ContDiff ℝ ∞ (partialAt a i) :=
  (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

omit [Fintype X] in
theorem compactPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : (X → ℝ) → E} (ha : HasCompactSupport a) (i : X) :
    HasCompactSupport (partialAt a i) :=
  ha.fderiv_apply (𝕜 := ℝ) _

private theorem smoothAdjoint {H : (X → ℝ) → ℝ} {a : (X → ℝ) → ℂ}
    (hH : ContDiff ℝ ∞ H) (ha : ContDiff ℝ ∞ a) (i : X) :
    ContDiff ℝ ∞ (adjoint H i a) := by
  have hd : ContDiff ℝ ∞ (sitePartial i H) := smoothPartial hH i
  exact (smoothPartial ha i).neg.add ((Complex.ofRealCLM.contDiff.comp hd).mul ha)

private theorem partialMul {a b : (X → ℝ) → ℂ}
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (i : X) (z : X → ℝ) :
    partialAt (fun y => a y * b y) i z =
      partialAt a i z * b z + a z * partialAt b i z := by
  unfold partialAt
  change fderiv ℝ (a * b) z (Pi.single i 1) = _
  rw [((ha z).hasFDerivAt.mul (hb z).hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem partialConj {a : (X → ℝ) → ℂ} (ha : Differentiable ℝ a) (i : X)
    (z : X → ℝ) : partialAt (fun y => conj (a y)) i z = conj (partialAt a i z) :=
  congrArg (fun T : (X → ℝ) →L[ℝ] ℂ => T (Pi.single i 1))
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
      (ha z).hasFDerivAt).fderiv

private theorem partialNegAdd {a b : (X → ℝ) → ℂ}
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (i : X) (z : X → ℝ) :
    partialAt (fun y => -a y + b y) i z = -partialAt a i z + partialAt b i z := by
  unfold partialAt
  change fderiv ℝ (-a + b) z (Pi.single i 1) = _
  rw [((ha z).hasFDerivAt.neg.add (hb z).hasFDerivAt).fderiv]
  rfl

private theorem partialOfReal {a : (X → ℝ) → ℝ} (ha : Differentiable ℝ a) (i : X)
    (z : X → ℝ) : partialAt (fun y => (a y : ℂ)) i z = (sitePartial i a z : ℂ) :=
  congrArg (fun T : (X → ℝ) →L[ℝ] ℂ => T (Pi.single i 1))
    (Complex.ofRealCLM.hasFDerivAt.comp z (ha z).hasFDerivAt).fderiv

private theorem partialComm {a : (X → ℝ) → ℂ} (ha : ContDiff ℝ ∞ a) (i j : X)
    (z : X → ℝ) : partialAt (partialAt a i) j z = partialAt (partialAt a j) i z := by
  have hd := (ha.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z
  change fderiv ℝ (fun y => fderiv ℝ a y (Pi.single i 1)) z (Pi.single j 1) =
    fderiv ℝ (fun y => fderiv ℝ a y (Pi.single j 1)) z (Pi.single i 1)
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using ha.contDiffAt.isSymmSndFDerivAt (by simp) (Pi.single j 1) (Pi.single i 1)

private theorem partialAdjoint {H : (X → ℝ) → ℝ} {a : (X → ℝ) → ℂ}
    (hH : ContDiff ℝ ∞ H) (ha : ContDiff ℝ ∞ a) (i j : X) (z : X → ℝ) :
    partialAt (adjoint H i a) j z =
      adjoint H i (partialAt a j) z + (sitePartial j (sitePartial i H) z : ℂ) * a z := by
  have hd : ContDiff ℝ ∞ (sitePartial i H) := smoothPartial hH i
  have hdc : ContDiff ℝ ∞ (fun z => (sitePartial i H z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hd
  change partialAt (fun y => -partialAt a i y + (sitePartial i H y : ℂ) * a y) j z = _
  rw [partialNegAdd ((smoothPartial ha i).differentiable (by simp))
    ((hdc.mul ha).differentiable (by simp)),
    partialMul (hdc.differentiable (by simp)) (ha.differentiable (by simp)),
    partialOfReal (hd.differentiable (by simp)), partialComm ha i j]
  unfold adjoint
  ring

private theorem adjointIBP' {H : (X → ℝ) → ℝ} {a b : (X → ℝ) → ℂ}
    (hH : ContDiff ℝ ∞ H) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hbc : HasCompactSupport b) (i : X) :
    (∫ z, a z * adjoint H i b z ∂gibbsLaw H) =
      ∫ z, partialAt a i z * b z ∂gibbsLaw H := by
  let ρ := fun z => Real.exp (-H z)
  let c : (X → ℝ) → ℂ := fun z => (ρ z : ℂ) * b z
  have hρ : ContDiff ℝ ∞ ρ := hH.neg.exp
  have hρc : ContDiff ℝ ∞ (fun z => (ρ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hρ
  have hc : ContDiff ℝ ∞ c := hρc.mul hb
  have hcc : HasCompactSupport c := hbc.mul_left
  have hi := ((smoothPartial ha i).continuous.mul hc.continuous).integrable_of_hasCompactSupport (μ := volume)
    hcc.mul_left
  have hi' := (ha.continuous.mul (smoothPartial hc i).continuous).integrable_of_hasCompactSupport (μ := volume)
    (compactPartial hcc i).mul_left
  have hab := (ha.continuous.mul hc.continuous).integrable_of_hasCompactSupport (μ := volume) hcc.mul_left
  have hibp : (∫ z, a z * partialAt c i z) = -(∫ z, partialAt a i z * c z) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi hi' hab
      (fun z _ => ha.differentiable (by simp) z) (fun z _ => hc.differentiable (by simp) z)
  have he (z : X → ℝ) : partialAt c i z = -(ρ z : ℂ) * adjoint H i b z := by
    have hr := ((hH.differentiable (by simp) z).hasFDerivAt.neg.exp).fderiv
    change partialAt (fun z => (ρ z : ℂ) * b z) i z = _
    rw [partialMul (hρc.differentiable (by simp)) (hb.differentiable (by simp)),
      partialOfReal (hρ.differentiable (by simp))]
    unfold sitePartial
    rw [show fderiv ℝ ρ z = _ from hr]
    simp only [adjoint, sitePartial, smul_apply,
      neg_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg, ρ, Pi.neg_apply]
    ring
  simp_rw [he, neg_mul, mul_neg, integral_neg] at hibp
  simp only [gibbsLaw, integral_tilted, div_eq_inv_mul, mul_smul]
  rw [integral_smul, integral_smul]
  congr 1
  calc
    _ = ∫ z, a z * ((ρ z : ℂ) * adjoint H i b z) :=
      integral_congr_ae (ae_of_all _ fun z => by rw [Complex.real_smul]; ring)
    _ = _ := by
      rw [neg_injective hibp]
      apply integral_congr_ae (ae_of_all _ fun z => ?_)
      change partialAt a i z * c z = ρ z • (partialAt a i z * b z)
      rw [Complex.real_smul]
      dsimp [c]
      ring

private theorem adjointIBP {H : (X → ℝ) → ℝ} {a b : (X → ℝ) → ℂ}
    (hH : ContDiff ℝ ∞ H) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hbc : HasCompactSupport b) (i : X) :
    (∫ z, conj (a z) * adjoint H i b z ∂gibbsLaw H) =
      ∫ z, conj (partialAt a i z) * b z ∂gibbsLaw H := by
  have hca : ContDiff ℝ ∞ (fun z => conj (a z)) := Complex.conjCLE.contDiff.comp ha
  simpa only [partialConj (ha.differentiable (by simp))] using adjointIBP' hH hca hb hbc i

theorem adjointPair {H : (X → ℝ) → ℝ} {a b : (X → ℝ) → ℂ}
    (hH : ContDiff ℝ ∞ H) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hac : HasCompactSupport a) (hbc : HasCompactSupport b) [IsFiniteMeasure (gibbsLaw H)]
    (i j : X) :
    (∫ z, conj (adjoint H i a z) * adjoint H j b z ∂gibbsLaw H) =
      (∫ z, conj (partialAt a j z) * partialAt b i z ∂gibbsLaw H) +
        ∫ z, conj (a z) * (sitePartial j (sitePartial i H) z : ℂ) * b z ∂gibbsLaw H := by
  let μ := gibbsLaw H
  have : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (gibbsLaw H))
  have ha' := smoothPartial ha j
  have hc : ContDiff ℝ ∞ (sitePartial j (sitePartial i H)) :=
    smoothPartial (smoothPartial hH i) j
  have hi₁ : Integrable (fun z => conj (adjoint H i (partialAt a j) z) * b z) μ :=
    ((Complex.continuous_conj.comp (smoothAdjoint hH ha' i).continuous).mul
      hb.continuous).integrable_of_hasCompactSupport hbc.mul_left
  have hi₂ : Integrable (fun z => conj (↑(sitePartial j (sitePartial i H) z) * a z) * b z) μ :=
    ((Complex.continuous_conj.comp ((Complex.continuous_ofReal.comp hc.continuous).mul
      ha.continuous)).mul hb.continuous).integrable_of_hasCompactSupport hbc.mul_left
  have hcross : (∫ z, conj (adjoint H i (partialAt a j) z) * b z ∂μ) =
      ∫ z, conj (partialAt a j z) * partialAt b i z ∂μ := by
    have h := congrArg (fun c : ℂ => conj c)
      (adjointIBP hH hb ha' (compactPartial hac j) i)
    simp only [← integral_conj, map_mul, starRingEnd_self_apply] at h
    simpa only [mul_comm] using h
  rw [adjointIBP hH (smoothAdjoint hH ha i) hb hbc j]
  simp_rw [partialAdjoint hH ha i j, map_add, add_mul]
  rw [integral_add hi₁ hi₂, hcross]
  congr 1
  apply integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [map_mul, Complex.conj_ofReal, mul_comm (↑(sitePartial j (sitePartial i H) z) : ℂ)]

end Phi44.Proofs.OneForm
