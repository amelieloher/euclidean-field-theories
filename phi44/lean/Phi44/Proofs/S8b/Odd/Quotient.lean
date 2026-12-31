module

public import Phi44.Proofs.S8b.Odd.Sector
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S8b.Exports.PredictionForwardWave
import Phi44.Proofs.S8b.Exports.ProjectionBounds
import Phi44.Proofs.S1314.TwoGrad.Posterior
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S1314.TwoGrad.BackwardNorm
import Phi44.Proofs.S12.OneForm.L2Calculus
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The quotient estimate (e.quotient) of Lemma 8.20, in terms of the
integrated one-step posterior variance. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix

namespace Phi44.Proofs.Odd

open TwoGrad

private theorem round_trip_loss (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    let μ := C.extLaw e
    let ν := C.extLaw (e + d)
    ∀ f : TorusField (C.extSide e) → ℂ, MemLp f 2 μ →
      let P := C.condExpUp e d he f
      let AP := C.condExpDown e d he P
      (sqNorm μ (fun x => f x - AP x)).toReal ≤ (sqNorm μ f).toReal - (sqNorm ν P).toReal := by
  intro C μ ν f hf P AP
  obtain ⟨hP, _⟩ := condExpUp_memLp hD hCons b Q M mass g hg e d he f hf
  obtain ⟨hAP, hcontract⟩ := condExpDown_memLp hD hCons b Q M mass g hg e d he P hP
  have hc : ‖hAP.toLp AP‖ ^ 2 ≤ ‖hP.toLp P‖ ^ 2 := by
    rw [← scalar_sqNorm_eq hAP, ← scalar_sqNorm_eq hP]
    exact ENNReal.toReal_mono (scalar_sqNorm_ne_top hP) hcontract
  have hpair : ⟪hf.toLp f, hAP.toLp AP⟫_ℂ = ⟪hP.toLp P, hP.toLp P⟫_ℂ := by
    rw [← scalar_pairing_eq hf hAP, ← scalar_pairing_eq hP hP]
    exact chain_pairing hD hCons b Q M mass g hg e d he f P hf hP
  change (sqNorm μ (f - AP)).toReal ≤ (sqNorm μ f).toReal - (sqNorm ν P).toReal
  rw [scalar_sqNorm_eq (hf.sub hAP), scalar_sqNorm_eq hf, scalar_sqNorm_eq hP,
    MemLp.toLp_sub hf hAP, norm_sub_sq (𝕜 := ℂ), hpair, inner_self_eq_norm_sq_to_K]
  have hRe : RCLike.re ((((‖hP.toLp P‖ : ℝ) : ℂ)) ^ 2) = ‖hP.toLp P‖ ^ 2 :=
    by rw [← Complex.ofReal_pow]; exact Complex.ofReal_re _
  change ‖hf.toLp f‖ ^ 2 - 2 * RCLike.re (((‖hP.toLp P‖ : ℝ) : ℂ) ^ 2) +
    ‖hAP.toLp AP‖ ^ 2 ≤ ‖hf.toLp f‖ ^ 2 - ‖hP.toLp P‖ ^ 2
  rw [hRe]
  linarith only [hc]

private theorem posterior_variance_loss (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    let μ := C.extLaw e
    let ν := C.extLaw (e + d)
    ∀ f : TorusField (C.extSide e) → ℂ, MemLp f 2 μ →
      (∫⁻ y, C.condVarUp e d he f y ∂ν).toReal =
        (sqNorm μ f).toReal - (sqNorm ν (C.condExpUp e d he f)).toReal := by
  intro C μ ν f hf
  let K := C.stepLawUp e d he
  let P := C.condExpUp e d he f
  obtain ⟨hm, hp, hb⟩ := backwardLaw_marginal hD hCons b Q M mass g hg e d he
  have hh : ν.bind K = μ := hb
  let k : Kernel (TorusField (C.extSide (e + d))) (TorusField (C.extSide e)) := ⟨K, hm⟩
  have _hk : IsMarkovKernel k := ⟨hp⟩
  have hν : IsProbabilityMeasure ν := by
    obtain ⟨hspin, _, hlevel, _⟩ := hD b Q M mass g hg
    have H (n : ℕ) (hn : n ≤ M + 1) : IsProbabilityMeasure (C.extLaw n) := by
      cases n with
      | zero => exact hspin.isProbabilityMeasure
      | succ n => exact (hlevel n (by omega)).isProbabilityMeasure
    exact H (e + d) he
  let A (x : TorusField (C.extSide e)) : ℝ := ‖f x‖ ^ 2
  have hA : Integrable A (k ∘ₘ ν) := hh.symm ▸ OneForm.integrableNormSq hf
  have hAI : Integrable (fun y => ∫ x, A x ∂K y) ν := by
    have h := Measure.integrable_integral_norm_of_integrable_comp (κ := k) hA
    change Integrable (fun y => ∫ x, ‖A x‖ ∂K y) ν at h
    have he (x : TorusField (C.extSide e)) : ‖A x‖ = A x := Real.norm_of_nonneg (sq_nonneg _)
    simpa only [he] using h
  have hP : MemLp P 2 ν := (condExpUp_memLp hD hCons b Q M mass g hg e d he f hf).1
  let I (y : TorusField (C.extSide (e + d))) := (∫ x, A x ∂K y) - ‖P y‖ ^ 2
  have hI : Integrable I ν := hAI.sub (OneForm.integrableNormSq hP)
  have heq : ∀ᵐ y ∂ν, C.condVarUp e d he f y = ENNReal.ofReal (I y) := by
    filter_upwards [condExpUp_ae_posterior hD hCons b Q M mass g hg e d he f hf] with y hy
    have := hp y
    have hM : MemLp (fun x => f x - ∫ z, f z ∂K y) 2 (K y) := hy.1.sub (memLp_const _)
    have hvar := complex_variance_eq_sub hy.1
    change (∫ x, ‖f x - ∫ z, f z ∂K y‖ ^ 2 ∂K y) =
      (∫ x, ‖f x‖ ^ 2 ∂K y) - ‖∫ z, f z ∂K y‖ ^ 2 at hvar
    have hpt : (fun x => ‖f x - ∫ z, f z ∂K y‖ₑ ^ 2) =
        fun x => ENNReal.ofReal (‖f x - ∫ z, f z ∂K y‖ ^ 2) := by
      funext x
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    change (∫⁻ x, ‖f x - ∫ z, f z ∂K y‖ₑ ^ 2 ∂K y) = _
    rw [hpt, ← ofReal_integral_eq_lintegral_ofReal (OneForm.integrableNormSq hM)
      (ae_of_all _ fun _ => sq_nonneg _), hvar]
    change ENNReal.ofReal ((∫ x, A x ∂K y) - ‖∫ z, f z ∂K y‖ ^ 2) =
      ENNReal.ofReal ((∫ x, A x ∂K y) - ‖P y‖ ^ 2)
    rw [show P y = ∫ z, f z ∂K y from hy.2]
  have hI₀ : ∀ᵐ y ∂ν, 0 ≤ I y := by
    filter_upwards [condExpUp_ae_posterior hD hCons b Q M mass g hg e d he f hf] with y hy
    have := hp y
    have H := complex_variance_eq_sub hy.1
    change 0 ≤ (∫ x, ‖f x‖ ^ 2 ∂K y) - ‖P y‖ ^ 2
    rw [show P y = ∫ z, f z ∂K y from hy.2, ← H]
    exact integral_nonneg fun _ => sq_nonneg _
  rw [lintegral_congr_ae heq, ← integral_eq_lintegral_of_nonneg_ae hI₀ hI.aestronglyMeasurable]
  change (∫ y, (∫ x, A x ∂K y) - ‖P y‖ ^ 2 ∂ν) = _
  rw [integral_sub hAI (OneForm.integrableNormSq hP)]
  have he : (∫ x, A x ∂ν.bind K) = ∫ y, ∫ x, A x ∂K y ∂ν :=
    Kernel.integral_comp (η := k) (κ := Kernel.const Unit ν) (a := ()) hA
  rw [← he, hh]
  exact congrArg₂ (· - ·) (OneForm.sqNormReal hf).symm (OneForm.sqNormReal hP).symm

private theorem sectorAverage_congr {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    (j : TorusSite N) {F G : TorusField N → ℂ}
    (hμ : ∀ y : TorusSite N, MeasurePreserving (fun (φ : TorusField N) x => φ (x + y)) μ μ)
    (h : F =ᵐ[μ] G) : sectorAverage j F =ᵐ[μ] sectorAverage j G := by
  have hall : ∀ᵐ φ ∂μ, ∀ y : TorusSite N,
      F (fun x => φ (x + y)) = G (fun x => φ (x + y)) :=
    ae_all_iff.2 fun y => (hμ y).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [hall] with φ hφ
  unfold sectorAverage
  rw [Finset.sum_congr rfl fun y _ => by rw [hφ y]]

private theorem lpNorm_le_of_sqNorm {N : ℕ} {μ : Measure (TorusField N)}
    {F : TorusField N → ℂ} (hF : MemLp F 2 μ) {B : ℝ} (hB : 0 ≤ B)
    (h : (sqNorm μ F).toReal ≤ B ^ 2) : lpNorm F 2 μ ≤ B := by
  rw [exports_sqNorm_eq_lpNorm_sq hF, ENNReal.toReal_ofReal (sq_nonneg _)] at h
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hB h

/-- After removing the coarse wave, the fine residual is bounded by the
round-trip error and the coarse residual, each with coefficient one. -/
public theorem quotient_bound (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    let μ := C.extLaw e
    let ν := C.extLaw (e + d)
    ∀ (j : TorusSite (C.extSide e)) (j' : TorusSite (C.extSide (e + d)))
      (F : TorusField (C.extSide e) → ℂ), MemLp F 2 μ →
      (∀ y : TorusSite (C.extSide e),
        MeasurePreserving (fun (φ : TorusField (C.extSide e)) x => φ (x + y)) μ μ) →
      (∀ y φ, F (fun x => φ (x + y)) = Complex.exp (-(wavePhase j y * Complex.I)) * F φ) →
      MemLp (wave j) 2 μ → 0 < sqNorm μ (wave j) → MemLp (wave j') 2 ν →
      let P := C.condExpUp e d he F
      ∀ B : ℝ, 0 ≤ B → (∫⁻ y, C.condVarUp e d he F y ∂ν).toReal ≤ B ^ 2 →
        lpNorm (perpPart μ (wave j) F) 2 μ ≤ B + lpNorm (perpPart ν (wave j') P) 2 ν := by
  intro C μ ν j j' F hF hμ hchar hY hYpos hY' P B hB hvar
  let A := C.condExpDown e d he
  let R := perpPart ν (wave j') P
  let k := l2Inner ν (wave j') P / ((sqNorm ν (wave j')).toReal : ℂ)
  have hP : MemLp P 2 ν := (condExpUp_memLp hD hCons b Q M mass g hg e d he F hF).1
  have hR : MemLp R 2 ν := exports_memLp_perpPart hY' hP
  obtain ⟨hAP, _⟩ := condExpDown_memLp hD hCons b Q M mass g hg e d he P hP
  obtain ⟨hAR, hARle⟩ := condExpDown_memLp hD hCons b Q M mass g hg e d he R hR
  change MemLp (A P) 2 μ at hAP
  change MemLp (A R) 2 μ at hAR
  change sqNorm μ (A R) ≤ sqNorm ν R at hARle
  have hARnorm := lpNorm_le_of_sqNorm hAR lpNorm_nonneg (by
    rw [← ENNReal.toReal_ofReal (sq_nonneg (lpNorm R 2 ν)), ← exports_sqNorm_eq_lpNorm_sq hR]
    exact ENNReal.toReal_mono (scalar_sqNorm_ne_top hR) hARle)
  have hFP : lpNorm (F - A P) 2 μ ≤ B := by
    apply lpNorm_le_of_sqNorm (hF.sub hAP) hB
    have hh := round_trip_loss hD hCons b Q M mass g hg e d he F hF
    change (sqNorm μ (F - A P)).toReal ≤ (sqNorm μ F).toReal - (sqNorm ν P).toReal at hh
    have hv := posterior_variance_loss hD hCons b Q M mass g hg e d he F hF
    change (∫⁻ y, C.condVarUp e d he F y ∂ν).toReal =
      (sqNorm μ F).toReal - (sqNorm ν P).toReal at hv
    rw [← hv] at hh
    exact hh.trans hvar
  have hLin : ∃ L : TorusField (C.extSide e) →L[ℝ] ℂ, A (wave j') = L := by
    let W : TorusField (C.extSide (e + d)) →L[ℝ] ℂ :=
      ∑ x, waveCoeff j' x • Complex.ofRealCLM.comp (ContinuousLinearMap.proj x)
    let T : TorusField (C.extSide e) →L[ℝ] TorusField (C.extSide (e + d)) :=
      ContinuousLinearMap.pi fun y => ∑ x, C.meanMap e d he y x • ContinuousLinearMap.proj x
    refine ⟨W.comp T, funext fun φ => ?_⟩
    rw [show A (wave j') φ = wave j' (C.meanMap e d he *ᵥ φ) from
      exports_forward_mean_wave C e d he j' φ]
    have hT (y : TorusSite (C.extSide (e + d))) : T φ y =
        ∑ x, C.meanMap e d he y x * φ x := by
      change ((∑ x, C.meanMap e d he y x • ContinuousLinearMap.proj x :
        TorusField (C.extSide e) →L[ℝ] ℝ) φ) = _
      simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply]
    simp only [W, wave, Matrix.mulVec, dotProduct, ContinuousLinearMap.comp_apply, hT,
      _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Complex.ofRealCLM_apply,
      ContinuousLinearMap.proj_apply]
  obtain ⟨L, hL⟩ := hLin
  obtain ⟨c, hc⟩ := sectorAverage_linear j L
  obtain ⟨hm, hp, hb⟩ := forwardLaw_marginal hD hCons b Q M mass g hg e d he
  let kernel : Kernel (TorusField (C.extSide e)) (TorusField (C.extSide (e + d))) :=
    ⟨C.forwardLaw e d he, hm⟩
  let : IsMarkovKernel kernel := ⟨hp⟩
  let : IsProbabilityMeasure ν := by
    obtain ⟨hs, _, hl, _⟩ := hD b Q M mass g hg
    have H (i : ℕ) (hi : i ≤ M + 1) : IsProbabilityMeasure (C.extLaw i) := by
      cases i with
      | zero => exact hs.isProbabilityMeasure
      | succ i => exact (hl i (by omega)).isProbabilityMeasure
    exact H (e + d) he
  have hk : kernel ∘ₘ μ = ν := hb
  have hPI : Integrable P (kernel ∘ₘ μ) := hk.symm ▸ hP.integrable (by norm_num)
  have hYI : Integrable (wave j') (kernel ∘ₘ μ) := hk.symm ▸ hY'.integrable (by norm_num)
  have hsplit : A P - A R =ᵐ[μ] k • L := by
    filter_upwards [Measure.ae_integrable_of_integrable_comp hPI,
      Measure.ae_integrable_of_integrable_comp hYI] with φ h₁ h₂
    change Integrable P (C.forwardLaw e d he φ) at h₁
    change Integrable (wave j') (C.forwardLaw e d he φ) at h₂
    have hEq : R = P - k • wave j' := rfl
    simp only [Pi.sub_apply, hEq, ObservationChain.condExpDown, A]
    have h₂' : Integrable (k • wave j') (C.forwardLaw e d he φ) :=
      Integrable.const_mul h₂ k
    rw [integral_sub h₁ h₂']
    simp only [Pi.smul_apply, integral_smul, sub_sub_cancel]
    change k * A (wave j') φ = k * L φ
    rw [hL]
  have hsum : F - A P + A R =ᵐ[μ] F - k • L := by
    filter_upwards [hsplit] with φ hφ
    change A P φ - A R φ = k * L φ at hφ
    change F φ - A P φ + A R φ = F φ - k * L φ
    rw [← hφ]
    abel
  have hproj := sectorAverage_congr j hμ hsum
  rw [sectorAverage_sub, sectorAverage_smul, hc, sectorAverage_fix j F hchar, smul_smul] at hproj
  obtain ⟨hA, hAn⟩ := sectorAverage_contraction j hμ ((hF.sub hAP).add hAR)
  calc
    _ ≤ lpNorm (F - (k * c) • wave j) 2 μ :=
      exports_perpPart_lpNorm_le_sub hY hF hYpos _
    _ = lpNorm (sectorAverage j (F - A P + A R)) 2 μ := by
      simp only [← toReal_eLpNorm, eLpNorm_congr_ae hproj]
    _ ≤ lpNorm (F - A P + A R) 2 μ := hAn
    _ ≤ lpNorm (F - A P) 2 μ + lpNorm (A R) 2 μ := lpNorm_add_le (hF.sub hAP) (by norm_num)
    _ ≤ B + lpNorm R 2 ν := add_le_add hFP hARnorm

end Phi44.Proofs.Odd
