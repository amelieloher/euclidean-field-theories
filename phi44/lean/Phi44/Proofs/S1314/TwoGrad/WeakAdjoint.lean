module

public import Phi44.Defs.S12.WeakCalculus
public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S12.OneForm.Smooth
import Phi44.Proofs.S12.OneForm.L2Calculus
import Phi44.Proofs.S1314.TwoGrad.SmoothTest
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Weighted integration by parts for weak columns

The divergence term in Step 6 is the weighted adjoint of the
weak gradient. Testing the distributional identity against the
smooth test multiplied by the Gibbs density gives this formula.
-/

open Filter MeasureTheory
open scoped ContDiff ComplexConjugate Topology InnerProductSpace

namespace Phi44.Proofs.TwoGrad

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Integration by parts against a real smooth test of compact support. -/
public theorem weak_adjoint_real_test {H : (X → ℝ) → ℝ}
    (hH : ContDiff ℝ ∞ H) (hD : HasGibbsDensity H)
    {u : (X → ℝ) → ℂ} {U : (X → ℝ) → X → ℂ} (hu : IsWeakGrad (gibbsLaw H) u U)
    (i : X) (hdu : MemLp (fun φ => (sitePartial i H φ : ℂ) * u φ) 2 (gibbsLaw H))
    (f : (X → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    (∫ x, u x * ((partialAt f i x : ℝ) : ℂ) ∂gibbsLaw H) =
      ∫ x, (-U x i + (sitePartial i H x : ℂ) * u x) * (f x : ℂ) ∂gibbsLaw H := by
  let μ := gibbsLaw H
  let ρ (x : X → ℝ) := Real.exp (-H x)
  let Z := ∫ x, ρ x
  let p (x : X → ℝ) := ρ x * f x
  have hρ : ContDiff ℝ ∞ ρ := Real.contDiff_exp.comp (show ContDiff ℝ ∞ (-H) from hH.neg)
  have hp : ContDiff ℝ ∞ p := hρ.mul hf
  have hpc : HasCompactSupport p := hfc.mul_left
  have hf' := OneForm.smoothPartial hf i
  have hfc' := OneForm.compactPartial hfc i
  let a (x : X → ℝ) := u x * ((partialAt f i x : ℝ) : ℂ)
  let b (x : X → ℝ) := (sitePartial i H x : ℂ) * u x * (f x : ℂ)
  let c (x : X → ℝ) := U x i * (f x : ℂ)
  have hμ : IsProbabilityMeasure μ := hD.isProbabilityMeasure
  have hfi : MemLp (fun x => (f x : ℂ)) 2 μ :=
    (Complex.continuous_ofReal.comp hf.continuous).memLp_of_hasCompactSupport
      (hfc.comp_left Complex.ofReal_zero)
  have hfdi : MemLp (fun x => ((partialAt f i x : ℝ) : ℂ)) 2 μ :=
    (Complex.continuous_ofReal.comp hf'.continuous).memLp_of_hasCompactSupport
      (hfc'.comp_left Complex.ofReal_zero)
  have hai : Integrable a μ := hu.1.integrable_mul hfdi
  have hbi : Integrable b μ := hdu.integrable_mul hfi
  have hci : Integrable c μ := (hu.2.1 i).integrable_mul hfi
  have haρ : Integrable (fun x => ρ x • a x) volume := (integrable_tilted_iff hD.1 a).mp hai
  have hbρ : Integrable (fun x => ρ x • b x) volume := (integrable_tilted_iff hD.1 b).mp hbi
  have hform := (hu.2.2 p hp hpc i).2.2
  have hder (x : X → ℝ) : partialAt p i x = ρ x * partialAt f i x - ρ x * sitePartial i H x * f x := by
    have hr := ((hH.differentiable (by simp) x).hasFDerivAt.neg.exp)
    have h := (hr.mul ((hf.differentiable (by simp) x).hasFDerivAt)).fderiv
    unfold partialAt p
    rw [show fderiv ℝ p x = _ from h]
    simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, smul_eq_mul, Pi.neg_apply, sitePartial, ρ]
    ring
  have hA (x : X → ℝ) : u x * ((partialAt p i x : ℝ) : ℂ) = ρ x • a x - ρ x • b x := by
    simp only [hder, a, b, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  have hB (x : X → ℝ) : U x i * (p x : ℂ) = ρ x • c x := by
    simp only [p, c, Complex.real_smul, Complex.ofReal_mul]
    ring
  simp_rw [hA, hB] at hform
  rw [integral_sub haρ hbρ] at hform
  have hscale (d : (X → ℝ) → ℂ) : (∫ x, d x ∂μ) = Z⁻¹ • ∫ x, ρ x • d x := by
    unfold μ gibbsLaw
    rw [integral_tilted, ← integral_smul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change (ρ x / Z) • d x = Z⁻¹ • (ρ x • d x)
      rw [smul_smul, div_eq_mul_inv, mul_comm Z⁻¹]
  have hcomp (x : X → ℝ) :
      (-U x i + (sitePartial i H x : ℂ) * u x) * (f x : ℂ) = b x - c x := by
    simp only [b, c]; ring
  simp_rw [hcomp]
  change (∫ x, a x ∂μ) = _
  rw [integral_sub hbi hci, hscale a, hscale b, hscale c, ← smul_sub]
  congr 1
  linear_combination hform

private theorem weighted_adjoint_complex_test {H : (X → ℝ) → ℝ}
    (hH : ContDiff ℝ ∞ H) (hD : HasGibbsDensity H)
    {u : (X → ℝ) → ℂ} {U : (X → ℝ) → X → ℂ} (hu : IsWeakGrad (gibbsLaw H) u U)
    (i : X) (hdu : MemLp (fun φ => (sitePartial i H φ : ℂ) * u φ) 2 (gibbsLaw H))
    (f : (X → ℝ) → ℂ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    (∫ x, u x * partialAt f i x ∂gibbsLaw H) =
      ∫ x, (-U x i + (sitePartial i H x : ℂ) * u x) * f x ∂gibbsLaw H := by
  let μ := gibbsLaw H
  let a := Complex.reCLM ∘ f
  let b := Complex.imCLM ∘ f
  have ha : ContDiff ℝ ∞ a := Complex.reCLM.contDiff.comp hf
  have hb : ContDiff ℝ ∞ b := Complex.imCLM.contDiff.comp hf
  have hac : HasCompactSupport a := hfc.comp_left (map_zero Complex.reCLM)
  have hbc : HasCompactSupport b := hfc.comp_left (map_zero Complex.imCLM)
  have hμ : IsProbabilityMeasure μ := hD.isProbabilityMeasure
  have h₁ := weak_adjoint_real_test hH hD hu i hdu a ha hac
  have h₂ := weak_adjoint_real_test hH hD hu i hdu b hb hbc
  let D (x : X → ℝ) := -U x i + (sitePartial i H x : ℂ) * u x
  have hD' : MemLp D 2 μ := (hu.2.1 i).neg.add hdu
  have hL (f : (X → ℝ) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
      MemLp (fun x => (f x : ℂ)) 2 μ :=
    (Complex.continuous_ofReal.comp hf).memLp_of_hasCompactSupport
      (hfc.comp_left Complex.ofReal_zero)
  have hsplit (x : X → ℝ) : f x = (a x : ℂ) + Complex.I * (b x : ℂ) := by
    exact (Complex.re_add_im (f x)).symm.trans (by simp [a, b, mul_comm])
  have hsplit' (x : X → ℝ) : partialAt f i x =
      ((partialAt a i x : ℝ) : ℂ) + Complex.I * ((partialAt b i x : ℝ) : ℂ) := by
    have hh := (hf.differentiable (by simp) x).hasFDerivAt
    have hea : partialAt a i x = (partialAt f i x).re :=
      congrArg (fun e : (X → ℝ) →L[ℝ] ℝ => e (Pi.single i 1)) ((Complex.reCLM.hasFDerivAt.comp x hh).fderiv)
    have heb : partialAt b i x = (partialAt f i x).im :=
      congrArg (fun e : (X → ℝ) →L[ℝ] ℝ => e (Pi.single i 1)) ((Complex.imCLM.hasFDerivAt.comp x hh).fderiv)
    rw [hea, heb, mul_comm Complex.I]
    exact (Complex.re_add_im _).symm
  have he (c r s : ℂ) : c * (r + Complex.I * s) = c * r + Complex.I * (c * s) := by ring
  change (∫ x, u x * partialAt f i x ∂μ) = ∫ x, D x * f x ∂μ
  simp_rw [hsplit', hsplit, he]
  have hi₁ : Integrable (fun x => u x * ((partialAt a i x : ℝ) : ℂ)) μ :=
    hu.1.integrable_mul (hL _ (OneForm.smoothPartial ha i).continuous (OneForm.compactPartial hac i))
  have hi₂ : Integrable (fun x => u x * ((partialAt b i x : ℝ) : ℂ)) μ :=
    hu.1.integrable_mul (hL _ (OneForm.smoothPartial hb i).continuous (OneForm.compactPartial hbc i))
  have hi₃ : Integrable (fun x => D x * (a x : ℂ)) μ := hD'.integrable_mul (hL _ ha.continuous hac)
  have hi₄ : Integrable (fun x => D x * (b x : ℂ)) μ := hD'.integrable_mul (hL _ hb.continuous hbc)
  change (∫ x, u x * ((partialAt a i x : ℝ) : ℂ) ∂μ) = ∫ x, D x * (a x : ℂ) ∂μ at h₁
  change (∫ x, u x * ((partialAt b i x : ℝ) : ℂ) ∂μ) = ∫ x, D x * (b x : ℂ) ∂μ at h₂
  rw [integral_add hi₁ (hi₂.const_mul Complex.I), integral_add hi₃ (hi₄.const_mul Complex.I),
    integral_const_mul, integral_const_mul, h₁, h₂]

omit [Fintype X] [DecidableEq X] in
private theorem integral_star_pairing {μ : Measure (X → ℝ)} {f g : (X → ℝ) → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) = ⟪(hf.star).toLp (star f), hg.toLp g⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.star.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy, RCLike.inner_apply']
  simp

/-- The weighted distributional adjoint agrees with the L² adjoint on
the entire scalar form domain. -/
public theorem weak_adjoint {H : (X → ℝ) → ℝ}
    (hH : ContDiff ℝ ∞ H) (hD : HasGibbsDensity H)
    {u : (X → ℝ) → ℂ} {U : (X → ℝ) → X → ℂ} (hu : IsWeakGrad (gibbsLaw H) u U)
    (i : X) (hdu : MemLp (fun φ => (sitePartial i H φ : ℂ) * u φ) 2 (gibbsLaw H))
    {f : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ} (hf : IsWeakGrad (gibbsLaw H) f G) :
    (∫ x, u x * G x i ∂gibbsLaw H) =
      ∫ x, (-U x i + (sitePartial i H x : ℂ) * u x) * f x ∂gibbsLaw H := by
  let μ := gibbsLaw H
  let D (x : X → ℝ) := -U x i + (sitePartial i H x : ℂ) * u x
  have hD' : MemLp D 2 μ := (hu.2.1 i).neg.add hdu
  have happrox (n : ℕ) := weakGrad_smooth_test hH.continuous hD hf
    (ε := ((n : ℝ) + 1)⁻¹) (by positivity)
  choose q hqs hqc hq hQ hqL hQL using happrox
  have hzero : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n => by linarith : ∀ n : ℕ, (n : ℝ) ≤ n + 1)
      tendsto_natCast_atTop_atTop)
  have hclose (P : ℕ → Lp ℂ 2 μ) (p : Lp ℂ 2 μ)
      (hp : ∀ n : ℕ, dist (P n) p < ((n : ℝ) + 1)⁻¹) :
      Tendsto P atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hp n).le) hzero
  have hslow := hclose _ _ hqL
  have hfast := hclose _ _ (fun n => hQL n i)
  have hleft := (tendsto_const_nhds (x := hu.1.star.toLp (star u))).inner (𝕜 := ℂ) hfast
  have hright := (tendsto_const_nhds (x := hD'.star.toLp (star D))).inner (𝕜 := ℂ) hslow
  have he (n : ℕ) : ⟪hu.1.star.toLp (star u), (hQ n i).toLp _⟫_ℂ =
      ⟪hD'.star.toLp (star D), (hq n).toLp (q n)⟫_ℂ := by
    rw [← integral_star_pairing hu.1 (hQ n i), ← integral_star_pairing hD' (hq n)]
    exact weighted_adjoint_complex_test hH hD hu i hdu (q n) (hqs n) (hqc n)
  change (∫ x, u x * G x i ∂μ) = ∫ x, D x * f x ∂μ
  rw [integral_star_pairing hu.1 (hf.2.1 i), integral_star_pairing hD' hf.1]
  exact tendsto_nhds_unique hleft (hright.congr fun n => (he n).symm)

end Phi44.Proofs.TwoGrad
