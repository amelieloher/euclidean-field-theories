module

public import Phi44.Proofs.S12.Exist.Sobolev
import Phi44.Proofs.S12.OneForm.WeightedApproximation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The mean of a weak gradient is its pairing with the Gibbs score, as used
for the wave in paper line 4105. -/

public section

open MeasureTheory Filter
open scoped ENNReal ContDiff Topology ComplexConjugate InnerProductSpace

namespace Phi44.Proofs.S12Exist

open OneForm

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private theorem integral_weight {H : (X → ℝ) → ℝ} (a : (X → ℝ) → ℂ) :
    (∫ x, a x ∂gibbsLaw H) = (∫ x, Real.exp (-H x))⁻¹ • ∫ x, Real.exp (-H x) • a x := by
  rw [gibbsLaw, integral_tilted, ← integral_smul]
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  rw [div_eq_inv_mul, smul_smul]

private theorem cutoff_test {H : (X → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H)
    {f : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ}
    (hf : IsWeakGrad (gibbsLaw H) f G) (i : X) (n : ℕ) :
    (∫ x, partialAt (cutoff n) i x • f x -
      (sitePartial i H x : ℂ) * (cutoff n x • f x) ∂gibbsLaw H) =
      -∫ x, cutoff n x • G x i ∂gibbsLaw H := by
  let ψ := fun x => cutoff n x * Real.exp (-H x)
  have hψ : ContDiff ℝ ∞ ψ := (cutoffSmooth n).mul (hH.neg.exp)
  have hψc : HasCompactSupport ψ := (cutoffCompact n).mul_right
  have hp (x : X → ℝ) : partialAt ψ i x =
      Real.exp (-H x) * (partialAt (cutoff n) i x - sitePartial i H x * cutoff n x) := by
    have hc := ((cutoffSmooth (X := X) n).differentiable (by simp) x).hasFDerivAt
    have hd := ((hH.differentiable (by simp) x).hasFDerivAt.neg).exp
    unfold partialAt sitePartial
    rw [show fderiv ℝ ψ x = _ from (hc.mul hd).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, neg_apply, Pi.neg_apply]
    ring
  have he := (hf.2.2 ψ hψ hψc i).2.2
  simp_rw [integral_weight]
  rw [← smul_neg]
  congr 1
  convert he using 1
  · apply integral_congr_ae (ae_of_all _ fun x => ?_)
    rw [hp]
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  · congr 1
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ψ, Complex.real_smul, Complex.ofReal_mul]
    ring

/-- Integration by parts with the constant vector in a site direction. -/
theorem meanGradient_eq_score {H : (X → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H)
    (hd : HasGibbsDensity H) {f : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ}
    (hf : IsWeakGrad (gibbsLaw H) f G) (i : X)
    (hi : MemLp (sitePartial i H) 2 (gibbsLaw H)) :
    meanField (gibbsLaw H) G i = l2Inner (gibbsLaw H) (fun x => (sitePartial i H x : ℂ)) f := by
  let μ := gibbsLaw H
  let : IsProbabilityMeasure μ := hd.isProbabilityMeasure
  let F (x : X → ℝ) : ℂ := sitePartial i H x
  have hF : MemLp F 2 μ := Complex.ofRealCLM.comp_memLp' hi
  have hFc (x : X → ℝ) : conj (F x) = F x := Complex.conj_ofReal _
  let a (n : ℕ) x := cutoff n x • f x
  let b (n : ℕ) x := cutoff n x • G x i
  let d (n : ℕ) x := partialAt (cutoff n) i x • f x
  have ha (n : ℕ) : MemLp (a n) 2 μ :=
    compactMultiplierMemLp hf.1 (cutoffSmooth n).continuous (cutoffCompact n)
  have hb (n : ℕ) : MemLp (b n) 2 μ :=
    compactMultiplierMemLp (hf.2.1 i) (cutoffSmooth n).continuous (cutoffCompact n)
  have hD (n : ℕ) : MemLp (d n) 2 μ :=
    compactMultiplierMemLp hf.1 (smoothPartial (cutoffSmooth n) i).continuous
      (compactPartial (cutoffCompact n) i)
  have h1 : MemLp (fun _ : X → ℝ => (1 : ℂ)) 2 μ := memLp_const _
  have htA := tendstoIntegralInner (fun _ => hF) ha hF hf.1 tendsto_const_nhds (cutoffL2 hf.1)
  have htB := tendstoIntegralInner (fun _ => h1) hb h1 (hf.2.1 i) tendsto_const_nhds (cutoffL2 (hf.2.1 i))
  have htD := tendstoIntegralInner (fun _ => h1) hD h1 (MemLp.zero (p := 2) (μ := μ))
    tendsto_const_nhds (by simpa only [MemLp.toLp_zero] using cutoffDerivativeL2 hf.1 i)
  simp only [map_one, one_mul] at htB htD
  simp only [Pi.zero_apply, integral_zero] at htD
  have e (n : ℕ) : (∫ x, b n x ∂μ) =
      (∫ x, conj (F x) * a n x ∂μ) - ∫ x, d n x ∂μ := by
    have hn := cutoff_test hH hf i n
    change (∫ x, d n x - F x * a n x ∂μ) = -∫ x, b n x ∂μ at hn
    have hm : Integrable (fun x => F x * a n x) μ := by
      simpa only [hFc] using integrableL2Inner hF (ha n)
    rw [integral_sub ((hD n).integrable (by norm_num)) hm] at hn
    rw [show (fun x => conj (F x) * a n x) = fun x => F x * a n x by
      funext x; rw [hFc]]
    simpa only [neg_sub, neg_neg] using (congrArg Neg.neg hn).symm
  have ht := (htA.sub htD).congr (fun n => (e n).symm)
  rw [sub_zero] at ht
  exact tendsto_nhds_unique htB ht

end Phi44.Proofs.S12Exist
