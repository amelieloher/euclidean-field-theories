module

public import Phi44.Statements.S12.TransferOfGradients
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.Posterior
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S1314.TwoGrad.BackwardNorm
import Phi44.Proofs.S1314.Mobility.Eventually
import Phi44.Proofs.S12.OneForm.L2Calculus
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The scalar residual after conditioning

The conditional variance controlled by (T2) bounds the spin-space
residual in the first term of (5224). The same variance inequality
is used on the lifted tests in line 5317.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology InnerProductSpace ComplexConjugate

namespace Phi44.Proofs.TwoGrad

private theorem reverse_round_trip_variance_le (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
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

private theorem posterior_variance_eq (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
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

/-- Integrating (T2) bounds the residual after a round trip through
a later field, as in line 5306. -/
public theorem transfer_round_trip_residual (hT : TransferOfGradients.Stmt)
    (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g →
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M →
      let Ch := depthChain D.b D.Q M (T.lam M) g
      ∀ J : Ch.LinkFamily, Ch.IsLinkFamily J →
      ∀ (e d : ℕ) (h : e + (d + 1) ≤ M + 1)
        (f : TorusField (Ch.extSide e) → ℂ) (V : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ),
        IsWeakGrad (Ch.extLaw e) f V →
        let G := fun φ => Ch.condExpDown e (d + 1) h (Ch.condExpUp e (d + 1) h f) φ
        (sqNorm (Ch.extLaw e) (fun φ => f φ - G φ)).toReal ≤
          C * (Ch.extEll e / Ch.extEll (e + (d + 1)))⁻¹ ^ 2 *
            (sqNormField (Ch.extLaw e) V).toReal := by
  refine MobilityAux.tunedEventually_mono ?_ hT
  intro D hD'
  obtain ⟨_, _, C, hC, hT⟩ := hD'
  refine ⟨C, hC, ?_⟩
  filter_upwards [hT] with g hTg
  intro hg T M hM Ch J hJ e d h f V hf G
  let t := C * (Ch.extEll e / Ch.extEll (e + (d + 1)))⁻¹ ^ 2
  let F (φ : TorusField (Ch.extSide e)) := ∑ x, ‖V φ x‖ₑ ^ 2
  have hV (x) := (hf.2.1 x).aestronglyMeasurable.aemeasurable.enorm.pow_const (2 : ℕ)
  have hF : AEMeasurable F (Ch.extLaw e) := by dsimp [F]; fun_prop
  have hTv : ∀ y, Ch.condVarUp e (d + 1) h f y ≤
      ENNReal.ofReal t * Ch.condSqUp e (d + 1) h F y :=
    (hTg T M hM J hJ e d h).2.2 f V hf
  have hμ := lintegral_condSqUp hCons D.b D.Q M (T.lam M) g hg e (d + 1) h F hF
  have hv := lintegral_mono (μ := Ch.extLaw (e + (d + 1))) hTv
  have hEq : (∫⁻ y, ENNReal.ofReal t * Ch.condSqUp e (d + 1) h F y ∂Ch.extLaw (e + (d + 1))) =
      ENNReal.ofReal t * sqNormField (Ch.extLaw e) V := by
    rw [lintegral_const_mul'' _ hμ.1, hμ.2]
    rfl
  rw [hEq] at hv
  have hfini : sqNormField (Ch.extLaw e) V ≠ ∞ := by
    unfold sqNormField
    rw [lintegral_finsetSum' _ fun i _ => hV i]
    exact ENNReal.sum_ne_top.mpr fun i _ => scalar_sqNorm_ne_top (hf.2.1 i)
  have hv' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfini) hv
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC.le (sq_nonneg _))] at hv'
  have hVar := posterior_variance_eq hD hCons D.b D.Q M (T.lam M) g hg e (d + 1) h f hf.1
  change (∫⁻ y, Ch.condVarUp e (d + 1) h f y ∂Ch.extLaw (e + (d + 1))).toReal = _ at hVar
  rw [hVar] at hv'
  exact (reverse_round_trip_variance_le hD hCons D.b D.Q M (T.lam M) g hg e (d + 1) h f hf.1).trans hv'

end Phi44.Proofs.TwoGrad
