module

public import Phi44.Statements.S12.SecondDerivativeLocality
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Proofs.S12.Locality.Differentiate
public import Phi44.Defs.S1314.Corrector
import Phi44.Proofs.S12.Locality.Hessian
import Phi44.Proofs.S12.Locality.Response
import Phi44.Proofs.S12.Locality.FieldCutoffs
import Phi44.Proofs.S12.OneForm.Smooth
import Phi44.Proofs.S12.OneForm.Quartic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.LinearCombination

/-!
# Response Hessian and the differentiated equation

Lemma 12.5, line 4191. Each component of the response gradient satisfies
a scalar equation with the diagonal Hessian in its potential. The other
Hessian entries are constant. The field cutoff estimate then applies to
each component and again after the second differentiation.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff

namespace Phi44.Proofs

open OneForm (smoothPartial compactPartial)
open Locality

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (ι → ℝ)}

private theorem locality_real_partial_cast {f : (ι → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (i : ι) (φ : ι → ℝ) :
    partialAt (fun z => (f z : ℂ)) i φ = ((partialAt f i φ : ℝ) : ℂ) :=
  congrArg (fun D : (ι → ℝ) →L[ℝ] ℂ => D (Pi.single i 1))
    (Complex.ofRealCLM.hasFDerivAt.comp φ (hf φ).hasFDerivAt).fderiv

/-- Smooth functions with square-integrable value and gradient are in
the weak form domain. Only the test needs compact support. -/
public theorem locality_weakGrad_of_smooth {f : (ι → ℝ) → ℂ}
    (hs : ContDiff ℝ ∞ f) (hf : MemLp f 2 μ)
    (hG : ∀ i, MemLp (fun φ => partialAt f i φ) 2 μ) :
    IsWeakGrad μ f (classicalGrad f) := by
  refine ⟨hf, hG, ?_⟩
  intro ψ hψ hψc i
  let ψ' (z : ι → ℝ) := (ψ z : ℂ)
  have hψ' : ContDiff ℝ ∞ ψ' := Complex.ofRealCLM.contDiff.comp hψ
  have hcψ' : HasCompactSupport ψ' := hψc.comp_left Complex.ofReal_zero
  have hi : Integrable (fun z => partialAt f i z * ψ' z) volume :=
    ((OneForm.smoothPartial hs i).continuous.mul hψ'.continuous).integrable_of_hasCompactSupport hcψ'.mul_left
  have hi' : Integrable (fun z => f z * partialAt ψ' i z) volume :=
    (hs.continuous.mul (OneForm.smoothPartial hψ' i).continuous).integrable_of_hasCompactSupport
      (OneForm.compactPartial hcψ' i).mul_left
  have hi₀ : Integrable (fun z => f z * ψ' z) volume :=
    (hs.continuous.mul hψ'.continuous).integrable_of_hasCompactSupport hcψ'.mul_left
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi hi' hi₀
    (fun z _ => hs.differentiable (by simp) z)
    (fun z _ => hψ'.differentiable (by simp) z)
  have hcast (φ : ι → ℝ) : partialAt ψ' i φ = ((partialAt ψ i φ : ℝ) : ℂ) :=
    locality_real_partial_cast (hψ.differentiable (by simp)) i φ
  simp_rw [hcast] at hi'
  refine ⟨hi', hi, ?_⟩
  change (∫ z, f z * partialAt ψ' i z) = -(∫ z, partialAt f i z * ψ' z) at he
  change (∫ z, f z * ((partialAt ψ i z : ℝ) : ℂ)) =
    -(∫ z, partialAt f i z * ψ' z)
  simpa only [hcast] using he

/-- Under a law equivalent to volume, the weak-gradient relation is
independent of its almost-everywhere representatives. -/
public theorem locality_weakGrad_congr_ae (hμ : (volume : Measure (ι → ℝ)) ≪ μ)
    {f f' : (ι → ℝ) → ℂ} {G G' : (ι → ℝ) → ι → ℂ} (h : IsWeakGrad μ f G)
    (hf : f =ᵐ[μ] f') (hG : ∀ i, (fun φ => G φ i) =ᵐ[μ] fun φ => G' φ i) :
    IsWeakGrad μ f' G' := by
  refine ⟨h.1.ae_eq hf, fun i => (h.2.1 i).ae_eq (hG i), ?_⟩
  intro ψ hs hc i
  obtain ⟨hi, hj, he⟩ := h.2.2 ψ hs hc i
  have hfv : f =ᵐ[(volume : Measure (ι → ℝ))] f' := hμ.ae_le hf
  have hGv : (fun φ => G φ i) =ᵐ[(volume : Measure (ι → ℝ))] fun φ => G' φ i := hμ.ae_le (hG i)
  have ei := hfv.mono fun φ hφ =>
    congrArg (fun a : ℂ => a * ((partialAt ψ i φ : ℝ) : ℂ)) hφ
  have ej := hGv.mono fun φ hφ => congrArg (fun a : ℂ => a * (ψ φ : ℂ)) hφ
  refine ⟨hi.congr ei, hj.congr ej, ?_⟩
  rw [← integral_congr_ae ei, ← integral_congr_ae ej]
  exact he

end

variable {L : ℕ} [NeZero L]

private theorem locality_wave_deriv (k j : TorusSite L) (φ : TorusField L) :
    partialAt (wave k) j φ = waveCoeff k j := by
  let coord (i : TorusSite L) : TorusField L →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
  let A : TorusField L →L[ℝ] ℂ := ∑ i, waveCoeff k i • coord i
  have hA : (A : TorusField L → ℂ) = wave k := by
    funext φ
    simp [A, coord, wave]
  rw [← hA]
  unfold partialAt
  rw [A.fderiv]
  simp [A, coord, Pi.single_apply, apply_ite Complex.ofReal]

private theorem locality_partial_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Type*} (S : Finset I) {a : I → TorusField L → E}
    (ha : ∀ i ∈ S, ContDiff ℝ ∞ (a i)) (j : TorusSite L) (φ : TorusField L) :
    partialAt (fun ψ => ∑ i ∈ S, a i ψ) j φ = ∑ i ∈ S, partialAt (a i) j φ := by
  change fderiv ℝ (fun ψ => ∑ i ∈ S, a i ψ) φ (Pi.single j 1) = _
  rw [fderiv_fun_sum (fun i hi => (ha i hi).differentiable (by simp) φ), _root_.sum_apply]
  rfl

private theorem locality_first_equation (mass g s : ℝ) (A : ℂ) (k : TorusSite L)
    {F : TorusField L → ℂ} (hF : ContDiff ℝ ∞ F)
    (he : ∀ φ, localityGenerator (gibbsEnergy L mass g) F φ = (s : ℂ) * F φ - A * wave k φ)
    (j : TorusSite L) (φ : TorusField L) :
    localityGenerator (gibbsEnergy L mass g) (partialAt F j) φ =
      (s : ℂ) * partialAt F j φ - A * waveCoeff k j +
        ∑ i, (gibbsHessian L mass g φ i j : ℂ) * partialAt F i φ := by
  have hX : ContDiff ℝ ∞ (wave k) := by
    unfold wave
    exact ContDiff.sum fun _ _ =>
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ _))
  have hd := congrArg (fun f => partialAt f j φ) (funext he)
  rw [locality_partial_generator (OneForm.smoothGibbsEnergy mass g) hF] at hd
  simp_rw [locality_hessian_partial] at hd
  have he' : partialAt (fun φ => (s : ℂ) * F φ - A * wave k φ) j φ =
      (s : ℂ) * partialAt F j φ - A * waveCoeff k j := by
    change fderiv ℝ ((fun φ => (s : ℂ) * F φ) - fun φ => A * wave k φ) φ (Pi.single j 1) = _
    rw [((((hF.differentiable (by simp) φ).hasFDerivAt).const_mul (s : ℂ)).sub
      (((hX.differentiable (by simp) φ).hasFDerivAt).const_mul A)).fderiv]
    simp only [sub_apply, smul_apply, smul_eq_mul]
    change (s : ℂ) * partialAt F j φ - A * partialAt (wave k) j φ = _
    rw [locality_wave_deriv]
  rw [he'] at hd
  linear_combination hd

private theorem locality_smooth_hessian (mass g : ℝ) (i j : TorusSite L) :
    ContDiff ℝ ∞ (fun φ => gibbsHessian L mass g φ i j) := by
  simp_rw [← locality_hessian_partial]
  exact smoothPartial (smoothPartial (OneForm.smoothGibbsEnergy mass g) i) j

private theorem locality_second_equation (mass g s : ℝ) (A : ℂ) (k : TorusSite L)
    {F : TorusField L → ℂ} (hF : ContDiff ℝ ∞ F)
    (he : ∀ φ, localityGenerator (gibbsEnergy L mass g) F φ = (s : ℂ) * F φ - A * wave k φ)
    (j u : TorusSite L) (φ : TorusField L) :
    localityGenerator (gibbsEnergy L mass g) (partialAt (partialAt F j) u) φ =
      (s : ℂ) * partialAt (partialAt F j) u φ +
        (∑ i, (gibbsHessian L mass g φ i j : ℂ) * partialAt (partialAt F i) u φ) +
        (∑ i, (gibbsHessian L mass g φ i u : ℂ) * partialAt (partialAt F j) i φ) +
        (if j = u then ((6 * g * φ j : ℝ) : ℂ) * partialAt F j φ else 0) := by
  let a i (ψ : TorusField L) := ((gibbsHessian L mass g ψ i j : ℝ) : ℂ)
  let b i := partialAt F i
  let T (ψ : TorusField L) := ∑ i, a i ψ * b i ψ
  let C (ψ : TorusField L) := (s : ℂ) * b j ψ - A * waveCoeff k j
  have hb (i : TorusSite L) : ContDiff ℝ ∞ (b i) := smoothPartial hF i
  have ha (i : TorusSite L) : ContDiff ℝ ∞ (a i) :=
    Complex.ofRealCLM.contDiff.comp (locality_smooth_hessian mass g i j)
  have hT : ContDiff ℝ ∞ T := ContDiff.sum fun i _ => (ha i).mul (hb i)
  have hC : ContDiff ℝ ∞ C := (contDiff_const.mul (hb j)).sub contDiff_const
  have hd := congrArg (fun f => partialAt f u φ) (funext (locality_first_equation mass g s A k hF he j))
  rw [locality_partial_generator (OneForm.smoothGibbsEnergy mass g) (hb j)] at hd
  simp_rw [locality_hessian_partial] at hd
  have hadd : partialAt (C + T) u φ =
      (s : ℂ) * partialAt (b j) u φ + partialAt T u φ := by
    change fderiv ℝ (C + T) φ (Pi.single u 1) = _
    rw [fderiv_add (hC.differentiable (by simp) φ) (hT.differentiable (by simp) φ)]
    have hCd : fderiv ℝ C φ = (s : ℂ) • fderiv ℝ (b j) φ := by
      exact (((hb j).differentiable (by simp) φ).hasFDerivAt.const_mul (s : ℂ) |>.sub_const _).fderiv
    rw [hCd]
    rfl
  change _ = partialAt (C + T) u φ at hd
  rw [hadd] at hd
  have hTd : partialAt T u φ =
      (∑ i, a i φ * partialAt (b i) u φ) +
        (if j = u then ((6 * g * φ j : ℝ) : ℂ) * b j φ else 0) := by
    have term (i : TorusSite L) : partialAt (fun ψ => a i ψ * b i ψ) u φ =
        a i φ * partialAt (b i) u φ +
          if i = j ∧ j = u then ((6 * g * φ i : ℝ) : ℂ) * b i φ else 0 := by
      have ha' : partialAt (a i) u φ =
          ((partialAt (fun ψ => gibbsHessian L mass g ψ i j) u φ : ℝ) : ℂ) :=
        congrArg (fun T : TorusField L →L[ℝ] ℂ => T (Pi.single u 1))
          (Complex.ofRealCLM.hasFDerivAt.comp φ
            ((locality_smooth_hessian mass g i j).differentiable (by simp) φ).hasFDerivAt).fderiv
      change fderiv ℝ (a i * b i) φ (Pi.single u 1) = _
      rw [(((ha i).differentiable (by simp) φ).hasFDerivAt.mul
        ((hb i).differentiable (by simp) φ).hasFDerivAt).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      change a i φ * partialAt (b i) u φ + b i φ * partialAt (a i) u φ = _
      rw [ha', locality_hessian_derivative]
      split_ifs
      · ring
      · simp
    have ht : partialAt T u φ = ∑ i, partialAt (fun ψ => a i ψ * b i ψ) u φ :=
      locality_partial_sum Finset.univ (fun i _ => (ha i).mul (hb i)) u φ
    rw [ht]
    simp_rw [term, Finset.sum_add_distrib]
    by_cases h : j = u <;> simp [h]
  rw [hTd] at hd
  dsimp only [a, b] at hd
  linear_combination hd

private noncomputable def offDiagonalHessian (j : TorusSite L)
    (w : TorusField L → TorusSite L → ℂ) (φ : TorusField L) : ℂ :=
  ∑ i ∈ Finset.univ.erase j, ((-laplacian L i j : ℝ) : ℂ) * w φ i

private theorem locality_split_hessian (mass g : ℝ) (j : TorusSite L)
    (w : TorusField L → TorusSite L → ℂ) (φ : TorusField L) :
    (∑ i, (gibbsHessian L mass g φ i j : ℂ) * w φ i) =
      offDiagonalHessian j w φ + (gibbsHessian L mass g φ j j : ℂ) * w φ j := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [locality_hessian_offDiag mass g φ (Finset.ne_of_mem_erase hi)]

private theorem locality_memLp_offDiagonal {μ : Measure (TorusField L)}
    (j : TorusSite L) {w : TorusField L → TorusSite L → ℂ}
    (hw : ∀ i, MemLp (fun φ => w φ i) 2 μ) : MemLp (offDiagonalHessian j w) 2 μ := by
  exact memLp_finsetSum _ fun i _ => (hw i).const_mul _

private theorem locality_weighted_site {μ : Measure (TorusField L)} {f : TorusField L → ℂ}
    (hf : MemLp f 2 μ) (i : TorusSite L) {g : ℝ} (hg : 0 < g) {W : TorusField L → ℝ}
    (hW : Integrable (fun φ => W φ * ‖f φ‖ ^ 2) μ) (hV : ∀ φ, 3 * g * φ i ^ 2 ≤ W φ) :
    MemLp (fun φ => (φ i : ℂ) * f φ) 2 μ := by
  have hm : AEStronglyMeasurable (fun φ : TorusField L => (φ i : ℂ) * f φ) μ :=
    (Complex.continuous_ofReal.comp (continuous_apply i)).aestronglyMeasurable.mul hf.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  refine (hW.const_mul (3 * g)⁻¹).mono' (hm.norm.pow 2) (ae_of_all _ fun φ => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have h := mul_le_mul_of_nonneg_right (hV φ) (sq_nonneg (‖f φ‖))
  have hpos : 0 < 3 * g := by positivity
  exact (le_inv_mul_iff₀ hpos).mpr (by simpa only [mul_assoc] using h)

/-- The first and second differentiated responses belong to the scalar form
domain, and the Hessian equation holds pointwise on the representative. -/
public theorem locality_response_form_domain (hFlow : FlowDomain.Stmt) (mass g : ℝ) (hg : 0 < g)
    (k : TorusSite L) {Z : TorusField L → ℂ} {G : TorusField L → TorusSite L → ℂ} {R A : ℝ}
    (hZ : IsResponse (torusGibbs L mass g) (wave k) (waveCoeff k) R A Z G) :
    ∃ U : TorusField L → TorusSite L → TorusSite L → ℂ,
      (∀ j, IsWeakGrad (torusGibbs L mass g) (fun φ => G φ j) (fun φ u => U φ j u)) ∧
      (∀ j u, ContDiff ℝ ∞ (fun φ => U φ j u)) ∧
      (∀ j u, IsWeakGrad (torusGibbs L mass g) (fun φ => U φ j u)
        (classicalGrad (fun φ => U φ j u))) ∧
      ∀ j u, j ≠ u → ∀ φ, localityGenerator (gibbsEnergy L mass g) (fun ψ => U ψ j u) φ =
        ((((R ^ 2)⁻¹ : ℝ) : ℂ) * U φ j u) +
        (∑ i, (gibbsHessian L mass g φ i j : ℂ) * U φ i u) +
        (∑ i, (gibbsHessian L mass g φ i u : ℂ) * U φ j i) := by
  let H := gibbsEnergy L mass g
  let μ := gibbsLaw H
  let s : ℝ := (R ^ 2)⁻¹
  have hd : HasGibbsDensity H := locality_density hFlow mass g hg
  let : IsProbabilityMeasure μ := hd.isProbabilityMeasure
  have hH := OneForm.smoothGibbsEnergy (L := L) mass g
  obtain ⟨F, hF, _, hG, hEq⟩ := locality_smooth_response hFlow mass g hg k hZ
  let b j := partialAt F j
  let U φ j u := partialAt (b j) u φ
  have hb (j : TorusSite L) : ContDiff ℝ ∞ (b j) := smoothPartial hF j
  have hU (j u : TorusSite L) : ContDiff ℝ ∞ (fun φ => U φ j u) := smoothPartial (hb j) u
  have hLb (j : TorusSite L) : MemLp (b j) 2 μ := (hZ.2.1.2.1 j).ae_eq (hG j)
  let V j φ := gibbsHessian L mass g φ j j
  have hV (j : TorusSite L) : Continuous (V j) := (locality_smooth_hessian mass g j j).continuous
  let c (j : TorusSite L) := -laplacian L j j + mass
  have hc (j : TorusSite L) (φ : TorusField L) : V j φ = c j + 3 * g * φ j ^ 2 :=
    locality_hessian_diag mass g φ j
  have hEq₁ (j : TorusSite L) (φ : TorusField L) :=
    locality_first_equation mass g s A k hF hEq j φ
  have hSecond (j : TorusSite L) :
      (∀ u, MemLp (fun φ => U φ j u) 2 μ) ∧
        MemLp (fun φ => (φ j : ℂ) * b j φ) 2 μ := by
    let B φ i := b i φ
    let z φ := (A : ℂ) * waveCoeff k j - offDiagonalHessian j B φ
    have hz : MemLp z 2 μ := (memLp_const _).sub (locality_memLp_offDiagonal j hLb)
    have hV' : Continuous (fun φ => s + V j φ) := continuous_const.add (hV j)
    let K := |s + c j|
    have hK (φ : TorusField L) : 3 * g * φ j ^ 2 ≤ (s + V j φ) + K := by
      rw [hc]
      dsimp [K]
      linarith only [neg_le_abs (s + c j)]
    have hVK (φ : TorusField L) : 0 ≤ s + V j φ + K :=
      (show 0 ≤ 3 * g * φ j ^ 2 by positivity).trans (hK φ)
    have he (φ : TorusField L) : -localityGenerator H (b j) φ + ((s + V j φ : ℝ) : ℂ) * b j φ = z φ := by
      have hh := hEq₁ j φ
      rw [locality_split_hessian mass g j B φ] at hh
      unfold z V
      push_cast
      linear_combination -hh
    obtain ⟨hgrad, hweighted⟩ :=
      locality_scalar_form_domain hd hH hV' (hb j) (hLb j) hz (abs_nonneg _) hVK he
    exact ⟨hgrad, locality_weighted_site (hLb j) j hg hweighted hK⟩
  have hEq₂ (j u : TorusSite L) (φ : TorusField L) :=
    locality_second_equation mass g s A k hF hEq j u φ
  have hThird (j u i : TorusSite L) : MemLp (partialAt (fun φ => U φ j u) i) 2 μ := by
    let B₁ φ i := U φ i u
    let B₂ φ i := U φ j i
    let q (φ : TorusField L) := if j = u then ((6 * g * φ j : ℝ) : ℂ) * b j φ else 0
    have hq : MemLp q 2 μ := by
      by_cases h : j = u
      · have hq' := (hSecond j).2.const_mul ((6 * g : ℝ) : ℂ)
        simpa only [q, h, ite_true, Complex.ofReal_mul, mul_assoc] using hq'
      · simpa only [q, h, ite_false] using (memLp_const (μ := μ) (p := 2) (0 : ℂ))
    let z φ := -(offDiagonalHessian j B₁ φ + offDiagonalHessian u B₂ φ + q φ)
    have hz : MemLp z 2 μ := ((locality_memLp_offDiagonal j (fun i => (hSecond i).1 u)).add
      (locality_memLp_offDiagonal u (hSecond j).1) |>.add hq).neg
    have hV' : Continuous (fun φ => s + V j φ + V u φ) := (continuous_const.add (hV j)).add (hV u)
    let K := |s + c j + c u|
    have hVK (φ : TorusField L) : 0 ≤ s + V j φ + V u φ + K := by
      rw [hc, hc]
      dsimp [K]
      linarith only [neg_le_abs (s + c j + c u), show 0 ≤ 3 * g * φ j ^ 2 by positivity,
        show 0 ≤ 3 * g * φ u ^ 2 by positivity]
    have he (φ : TorusField L) :
        -localityGenerator H (fun ψ => U ψ j u) φ +
          ((s + V j φ + V u φ : ℝ) : ℂ) * U φ j u = z φ := by
      have hh := hEq₂ j u φ
      change _ = _ + (∑ i, (gibbsHessian L mass g φ i j : ℂ) * B₁ φ i) +
        (∑ i, (gibbsHessian L mass g φ i u : ℂ) * B₂ φ i) + q φ at hh
      rw [locality_split_hessian, locality_split_hessian] at hh
      unfold z V B₁ B₂
      dsimp only [B₁, B₂] at hh
      push_cast
      linear_combination -hh
    exact (locality_scalar_form_domain hd hH hV' (hU j u) ((hSecond j).1 u) hz
      (abs_nonneg _) hVK he).1 i
  have hvol : (volume : Measure (TorusField L)) ≪ μ := absolutelyContinuous_tilted hd.1
  refine ⟨U, ?_, hU, fun j u => locality_weakGrad_of_smooth (hU j u) ((hSecond j).1 u) (hThird j u), ?_⟩
  · intro j
    exact locality_weakGrad_congr_ae hvol
      (locality_weakGrad_of_smooth (hb j) (hLb j) (hSecond j).1) (hG j).symm fun _ => EventuallyEq.rfl
  · intro j u hju φ
    simpa only [hju, ite_false, add_zero, U, b] using hEq₂ j u φ

end Phi44.Proofs
