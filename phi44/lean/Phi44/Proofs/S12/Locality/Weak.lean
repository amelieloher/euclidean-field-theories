module

public import Phi44.Statements.S12.Integration
import Phi44.Proofs.S12.OneForm.Cutoff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.LinearCombination

/-!
# Weak derivatives in (e.offbond)

Distributional derivatives commute, and the generator is the negative
weighted divergence of the gradient. The weighted adjoint and
weak-gradient uniqueness are adapted from the corresponding TwoGrad proofs.
-/

open Filter MeasureTheory
open scoped ContDiff ComplexConjugate ENNReal

namespace Phi44.Proofs

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Integration by parts against a real smooth test of compact support. -/
public theorem locality_weak_adjoint_real_test {H : (X → ℝ) → ℝ}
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

omit [DecidableEq X] in
public theorem locality_locallyIntegrable {H : (X → ℝ) → ℝ} (hH : Continuous H)
    (hD : HasGibbsDensity H) {f : (X → ℝ) → ℂ} (hf : MemLp f 2 (gibbsLaw H)) :
    LocallyIntegrable f volume := by
  refine locallyIntegrable_iff.mpr fun K hK => ?_
  have hi : MemLp (K.indicator f) 2 (gibbsLaw H) := hf.indicator hK.measurableSet
  have hc : HasCompactSupport (K.indicator f) := HasCompactSupport.intro hK (by
    intro x hx
    exact Set.indicator_of_notMem hx _)
  have hL := OneForm.gibbsMemLpCompact hH hD hi hc
  have hmeasure : IsFiniteMeasure ((volume : Measure (X → ℝ)).restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have hLp := hL.restrict K
  have hI := hLp.integrable (by norm_num)
  exact hI.congr ((ae_restrict_mem hK.measurableSet).mono fun x hx => Set.indicator_of_mem hx _)

/-- Two weak gradients of the same function agree almost everywhere in
each component. -/
public theorem locality_weakGrad_unique {H : (X → ℝ) → ℝ} (hH : Continuous H)
    (hD : HasGibbsDensity H) {f : (X → ℝ) → ℂ} {G U : (X → ℝ) → X → ℂ}
    (hG : IsWeakGrad (gibbsLaw H) f G) (hU : IsWeakGrad (gibbsLaw H) f U) (x : X) :
    (fun φ => G φ x) =ᵐ[gibbsLaw H] fun φ => U φ x := by
  have vG := locality_locallyIntegrable hH hD (hG.2.1 x)
  have vU := locality_locallyIntegrable hH hD (hU.2.1 x)
  have he : (fun φ => G φ x) =ᵐ[(volume : Measure (X → ℝ))] fun φ => U φ x := by
    apply ae_eq_of_integral_contDiff_smul_eq vG vU
    intro ψ hs hc
    have e₁ := (hG.2.2 ψ hs hc x).2.2
    have e₂ := (hU.2.2 ψ hs hc x).2.2
    have he := neg_injective (e₁.symm.trans e₂)
    simpa only [Complex.real_smul, mul_comm] using he
  have hμ : gibbsLaw H ≪ (volume : Measure (X → ℝ)) := tilted_absolutelyContinuous _ _
  exact hμ.ae_le he

/-- Multiplication by a scalar in the site indices preserves the weak gradient. -/
public theorem locality_weakGrad_mul {μ : Measure (X → ℝ)}
    {f : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ} (h : IsWeakGrad μ f G) (c : ℂ) :
    IsWeakGrad μ (fun φ => c * f φ) (fun φ i => c * G φ i) := by
  refine ⟨h.1.const_mul c, fun i => (h.2.1 i).const_mul c, ?_⟩
  intro ψ hs hc i
  obtain ⟨h₁, h₂, he⟩ := h.2.2 ψ hs hc i
  simp_rw [mul_assoc]
  refine ⟨h₁.const_mul c, h₂.const_mul c, ?_⟩
  rw [integral_const_mul, integral_const_mul, he, mul_neg]

/-- Distributional second partial derivatives agree after transposing the indices. -/
public theorem locality_weak_hessian_symm {H : (X → ℝ) → ℝ} (hH : Continuous H)
    (hd : HasGibbsDensity H) {f : (X → ℝ) → ℂ} {v : (X → ℝ) → X → ℂ}
    {U : (X → ℝ) → X → X → ℂ}
    (hf : IsWeakGrad (gibbsLaw H) f v)
    (hU : ∀ i, IsWeakGrad (gibbsLaw H) (fun φ => v φ i) (fun φ j => U φ i j))
    (i j : X) : (fun φ => U φ i j) =ᵐ[gibbsLaw H] fun φ => U φ j i := by
  apply (tilted_absolutelyContinuous _ _).ae_le
  apply ae_eq_of_integral_contDiff_smul_eq
    (locality_locallyIntegrable hH hd ((hU i).2.1 j))
    (locality_locallyIntegrable hH hd ((hU j).2.1 i))
  intro ψ hs hc
  have he : partialAt (partialAt ψ i) j = partialAt (partialAt ψ j) i := by
    funext φ
    have hdf := (hs.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero φ
    change fderiv ℝ (fun y => fderiv ℝ ψ y (Pi.single i 1)) φ (Pi.single j 1) =
      fderiv ℝ (fun y => fderiv ℝ ψ y (Pi.single j 1)) φ (Pi.single i 1)
    rw [fderiv_clm_apply hdf (differentiableAt_const _), fderiv_clm_apply hdf (differentiableAt_const _)]
    simpa using hs.contDiffAt.isSymmSndFDerivAt (by simp) (Pi.single j 1) (Pi.single i 1)
  have hi := ((hU i).2.2 ψ hs hc j).2.2
  have hj := ((hU j).2.2 ψ hs hc i).2.2
  have h₁ := (hf.2.2 _ (OneForm.smoothPartial hs j) (OneForm.compactPartial hc j) i).2.2
  have h₂ := (hf.2.2 _ (OneForm.smoothPartial hs i) (OneForm.compactPartial hc i) j).2.2
  rw [he] at h₂
  have h := h₁.symm.trans h₂
  have hh := neg_injective (hi.symm.trans ((neg_injective h).trans hj))
  simpa only [Complex.real_smul, mul_comm] using hh

/-- The generator and the negative weak divergence agree almost everywhere. -/
public theorem locality_weak_divergence {H : (X → ℝ) → ℝ}
    (hH : ContDiff ℝ ∞ H) (hd : HasGibbsDensity H)
    {f h : (X → ℝ) → ℂ} {v : (X → ℝ) → X → ℂ} {U : (X → ℝ) → X → X → ℂ}
    (hf : IsWeakGenerator (gibbsLaw H) f v h)
    (hU : ∀ i, IsWeakGrad (gibbsLaw H) (fun φ => v φ i) (fun φ j => U φ i j))
    (hDrift : ∀ i, MemLp (fun φ => (sitePartial i H φ : ℂ) * v φ i) 2 (gibbsLaw H)) :
    (fun φ => ∑ i, (-U φ i i + (sitePartial i H φ : ℂ) * v φ i)) =ᵐ[gibbsLaw H] fun φ => -h φ := by
  let μ := gibbsLaw H
  let : IsProbabilityMeasure μ := hd.isProbabilityMeasure
  let D i (φ : X → ℝ) := -U φ i i + (sitePartial i H φ : ℂ) * v φ i
  let q (φ : X → ℝ) := ∑ i, D i φ
  let ρ (φ : X → ℝ) := Real.exp (-H φ)
  have hD (i : X) : MemLp (D i) 2 μ := ((hU i).2.1 i).neg.add (hDrift i)
  have hq : MemLp q 2 μ := memLp_finsetSum _ fun i _ => hD i
  have hweight {a : (X → ℝ) → ℂ} (ha : MemLp a 2 μ) :
      Integrable (fun φ => (ρ φ : ℂ) * a φ) volume := by
    exact (integrable_tilted_iff hd.1 a).mp (ha.integrable (by norm_num))
  have he : (fun φ => (ρ φ : ℂ) * q φ) =ᵐ[(volume : Measure (X → ℝ))]
      fun φ => (ρ φ : ℂ) * (-h φ) := by
    apply ae_eq_of_integral_contDiff_smul_eq (hweight hq).locallyIntegrable (hweight hf.2.1.neg).locallyIntegrable
    intro ψ hs hc
    let j (φ : X → ℝ) := (ψ φ : ℂ)
    have hjs : ContDiff ℝ ∞ j := Complex.ofRealCLM.contDiff.comp hs
    have hjc : HasCompactSupport j := hc.comp_left Complex.ofReal_zero
    have hj : MemLp j 2 μ := hjs.continuous.memLp_of_hasCompactSupport hjc
    have hgrad (i : X) : MemLp (fun φ => ((partialAt ψ i φ : ℝ) : ℂ)) 2 μ :=
      (Complex.continuous_ofReal.comp (OneForm.smoothPartial hs i).continuous).memLp_of_hasCompactSupport
        ((OneForm.compactPartial hc i).comp_left Complex.ofReal_zero)
    have htest (i : X) (φ : X → ℝ) : partialAt j i φ = ((partialAt ψ i φ : ℝ) : ℂ) :=
      congrArg (fun T : (X → ℝ) →L[ℝ] ℂ => T (Pi.single i 1))
        (Complex.ofRealCLM.hasFDerivAt.comp φ (hs.differentiable (by simp) φ).hasFDerivAt).fderiv
    have hjweak : IsWeakGrad μ j (classicalGrad j) := by
      refine ⟨hj, fun i => by simpa only [classicalGrad, htest] using hgrad i, ?_⟩
      intro χ hχ hχc i
      let k (φ : X → ℝ) := (χ φ : ℂ)
      have hk : ContDiff ℝ ∞ k := Complex.ofRealCLM.contDiff.comp hχ
      have hkc : HasCompactSupport k := hχc.comp_left Complex.ofReal_zero
      have hkd (φ : X → ℝ) : partialAt k i φ = ((partialAt χ i φ : ℝ) : ℂ) :=
        congrArg (fun T : (X → ℝ) →L[ℝ] ℂ => T (Pi.single i 1))
          (Complex.ofRealCLM.hasFDerivAt.comp φ (hχ.differentiable (by simp) φ).hasFDerivAt).fderiv
      have h₁ : Integrable (fun φ => partialAt j i φ * k φ) volume :=
        ((OneForm.smoothPartial hjs i).continuous.mul hk.continuous).integrable_of_hasCompactSupport hkc.mul_left
      have h₂ : Integrable (fun φ => j φ * partialAt k i φ) volume :=
        (hjs.continuous.mul (OneForm.smoothPartial hk i).continuous).integrable_of_hasCompactSupport
          (OneForm.compactPartial hkc i).mul_left
      have h₀ : Integrable (fun φ => j φ * k φ) volume :=
        (hjs.continuous.mul hk.continuous).integrable_of_hasCompactSupport hkc.mul_left
      have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂ h₀
        (fun φ _ => hjs.differentiable (by simp) φ) (fun φ _ => hk.differentiable (by simp) φ)
      change (∫ φ, j φ * partialAt k i φ) = _ at hIBP
      simp only [hkd] at h₂ hIBP
      exact ⟨h₂, h₁, hIBP⟩
    have hw := hf.2.2 _ _ hjweak
    change l2InnerField μ (classicalGrad j) v = -l2Inner μ j h at hw
    simp only [l2InnerField, l2Inner, classicalGrad, htest, Complex.conj_ofReal, j] at hw
    simp_rw [mul_comm ((partialAt ψ _ _ : ℝ) : ℂ), mul_comm (↑(ψ _)) (h _)] at hw
    have hi (i : X) : Integrable (fun φ => v φ i * ((partialAt ψ i φ : ℝ) : ℂ)) μ :=
      (hU i).1.integrable_mul (hgrad i)
    rw [integral_finsetSum _ (fun i _ => hi i)] at hw
    have hAdj (i : X) :
        (∫ φ, v φ i * ((partialAt ψ i φ : ℝ) : ℂ) ∂μ) = ∫ φ, D i φ * (ψ φ : ℂ) ∂μ :=
      locality_weak_adjoint_real_test hH hd (hU i) i (hDrift i) ψ hs hc
    rw [Finset.sum_congr rfl (fun i _ => hAdj i)] at hw
    have hDi (i : X) : Integrable (fun φ => D i φ * (ψ φ : ℂ)) μ := (hD i).integrable_mul hj
    rw [← integral_finsetSum _ (fun i _ => hDi i)] at hw
    simp_rw [← Finset.sum_mul, ← integral_neg, ← neg_mul] at hw
    have htilt (a : (X → ℝ) → ℂ) :
        (∫ φ, a φ ∂μ) = (((∫ φ, ρ φ)⁻¹ : ℝ) : ℂ) * ∫ φ, (ρ φ : ℂ) * a φ := by
      simp only [μ, gibbsLaw, integral_tilted, div_eq_inv_mul, mul_smul, Complex.real_smul, integral_const_mul, ρ]
    rw [htilt, htilt] at hw
    have hcancel := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hd.2.ne')) hw
    simp only [Complex.real_smul]
    calc
      _ = ∫ φ, (ρ φ : ℂ) * (q φ * (ψ φ : ℂ)) :=
        integral_congr_ae (ae_of_all _ fun _ => by ring)
      _ = ∫ φ, (ρ φ : ℂ) * (-h φ * (ψ φ : ℂ)) := hcancel
      _ = _ := integral_congr_ae (ae_of_all _ fun φ => by change _ = (ψ φ : ℂ) * ((ρ φ : ℂ) * -h φ); ring)
  apply (tilted_absolutelyContinuous _ _).ae_le
  exact he.mono fun φ hφ => mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hφ

end Phi44.Proofs
