module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.S12.TransferOfGradients
import Phi44.Proofs.S1314.Mobility.Eventually
import Phi44.Proofs.S1314.TwoGrad.BackwardNorm
import Phi44.Proofs.S1314.TwoGrad.Posterior
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S1314.TwoGrad.FieldPairing
import Phi44.Proofs.S12.OneForm.L2Calculus

/-! Integrated conditional variance for the telescope in (e.pairing),
paper lines 4590–4596. -/

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology

namespace Phi44.Proofs.Source

open TwoGrad

private theorem conditional_sq_error {ι : Type*} {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ] {F : (ι → ℝ) → ℂ} (hF : MemLp F 2 μ) (a : ℂ) :
    (∫⁻ φ, ‖F φ - a‖ₑ ^ 2 ∂μ) =
      (∫⁻ φ, ‖F φ - ∫ x, F x ∂μ‖ₑ ^ 2 ∂μ) +
        ‖(∫ x, F x ∂μ) - a‖ₑ ^ 2 := by
  let m := ∫ x, F x ∂μ
  let H := fun φ => F φ - a
  let K := fun φ => F φ - m
  have ha : MemLp (fun _ : ι → ℝ => a) 2 μ := memLp_const _
  have hm : MemLp (fun _ : ι → ℝ => m) 2 μ := memLp_const _
  have hH : MemLp H 2 μ := hF.sub ha
  have hK : MemLp K 2 μ := hF.sub hm
  have hmean : ∫ φ, H φ ∂μ = m - a := by
    exact (integral_sub (hF.integrable (by norm_num)) (integrable_const a)).trans (by simp [m])
  have he (φ : ι → ℝ) : H φ - (∫ x, H x ∂μ) = K φ := by
    rw [hmean]
    simp only [H, K]
    abel
  have h := complex_variance_eq_sub hH
  simp_rw [he] at h
  rw [hmean, ← OneForm.sqNormReal hK, ← OneForm.sqNormReal hH] at h
  change sqNorm μ H = sqNorm μ K + ‖m - a‖ₑ ^ 2
  apply (ENNReal.toReal_eq_toReal_iff' (scalar_sqNorm_ne_top hH)
    (ENNReal.add_ne_top.mpr ⟨scalar_sqNorm_ne_top hK, ENNReal.pow_ne_top enorm_ne_top⟩)).mp
  rw [ENNReal.toReal_add (scalar_sqNorm_ne_top hK) (ENNReal.pow_ne_top enorm_ne_top),
    ENNReal.toReal_pow, toReal_enorm]
  change (sqNorm μ K).toReal = (sqNorm μ H).toReal - ‖m - a‖ ^ 2 at h
  linarith only [h]


/-- After integration, the loss of the squared norm equals the conditional
variance. This uses the genuine posterior integrals on the corresponding
almost-everywhere set. -/
public theorem conditional_variance_add (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    ∀ (f : TorusField (C.extSide e) → ℂ), MemLp f 2 (C.extLaw e) →
      (∫⁻ y, C.condVarUp e d he f y ∂C.extLaw (e + d)) +
        sqNorm (C.extLaw (e + d)) (C.condExpUp e d he f) = sqNorm (C.extLaw e) f := by
  intro C f hf
  let μ := C.extLaw e
  let ν := C.extLaw (e + d)
  let κ := C.stepLawUp e d he
  let P := C.condExpUp e d he f
  obtain ⟨hm, hprob, hbind⟩ := backwardLaw_marginal hD hCons b Q M mass g hg e d he
  have hP := (condExpUp_memLp hD hCons b Q M mass g hg e d he f hf).1
  have hPmeas : AEMeasurable (fun y => ‖P y‖ₑ ^ 2) ν := hP.aestronglyMeasurable.aemeasurable.enorm.pow_const _
  have hfmeas : AEMeasurable (fun x => ‖f x‖ₑ ^ 2) (ν.bind κ) := by
    change AEMeasurable _ ((C.extLaw (e + d)).bind κ)
    rw [show (C.extLaw (e + d)).bind κ = μ from hbind]
    exact hf.aestronglyMeasurable.aemeasurable.enorm.pow_const _
  change (∫⁻ y, C.condVarUp e d he f y ∂ν) + (∫⁻ y, ‖P y‖ₑ ^ 2 ∂ν) = _
  rw [← lintegral_add_right' _ hPmeas]
  calc
    _ = ∫⁻ y, ∫⁻ x, ‖f x‖ₑ ^ 2 ∂κ y ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [condExpUp_ae_posterior hD hCons b Q M mass g hg e d he f hf] with y hy
      let : IsProbabilityMeasure (κ y) := hprob y
      change (∫⁻ x, ‖f x - ∫ z, f z ∂κ y‖ₑ ^ 2 ∂κ y) + ‖P y‖ₑ ^ 2 = _
      rw [show P y = ∫ z, f z ∂κ y from hy.2]
      simpa only [sub_zero] using (conditional_sq_error hy.1 0).symm
    _ = _ := by
      rw [← Measure.lintegral_bind hm.aemeasurable hfmeas, show ν.bind κ = μ from hbind]
      rfl

/-- The L² difference after conditioning to a later level and lifting back
is bounded by the conditional variance in that posterior. -/
public theorem backward_round_trip_variance (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    ∀ (f : TorusField (C.extSide e) → ℂ), MemLp f 2 (C.extLaw e) →
      let P := C.condExpUp e d he f
      let AP := C.condExpDown e d he P
      (sqNorm (C.extLaw e) (fun x => f x - AP x)).toReal ≤
        (∫⁻ y, C.condVarUp e d he f y ∂C.extLaw (e + d)).toReal := by
  intro C f hf P AP
  obtain ⟨hP, _⟩ := condExpUp_memLp hD hCons b Q M mass g hg e d he f hf
  obtain ⟨hAP, hcontract⟩ := condExpDown_memLp hD hCons b Q M mass g hg e d he P hP
  have hc : ‖hAP.toLp AP‖ ^ 2 ≤ ‖hP.toLp P‖ ^ 2 := by
    rw [← scalar_sqNorm_eq hAP, ← scalar_sqNorm_eq hP]
    exact ENNReal.toReal_mono (scalar_sqNorm_ne_top hP) hcontract
  have heq : ⟪hf.toLp f, hAP.toLp AP⟫_ℂ = ⟪hP.toLp P, hP.toLp P⟫_ℂ := by
    rw [← scalar_pairing_eq hf hAP, ← scalar_pairing_eq hP hP]
    exact chain_pairing hD hCons b Q M mass g hg e d he f P hf hP
  have hv := conditional_variance_add hD hCons b Q M mass g hg e d he f hf
  have hvfinite : (∫⁻ y, C.condVarUp e d he f y ∂C.extLaw (e + d)) ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (self_le_add_right _ _)
    rw [hv]
    exact (scalar_sqNorm_ne_top hf).lt_top
  have hvReal := congrArg ENNReal.toReal hv
  rw [ENNReal.toReal_add hvfinite (scalar_sqNorm_ne_top hP),
    scalar_sqNorm_eq hP, scalar_sqNorm_eq hf] at hvReal
  change (sqNorm (C.extLaw e) (f - AP)).toReal ≤ _
  rw [scalar_sqNorm_eq (hf.sub hAP), MemLp.toLp_sub hf hAP, norm_sub_sq (𝕜 := ℂ),
    heq, inner_self_eq_norm_sq_to_K]
  have hRe : RCLike.re ((((‖hP.toLp P‖ : ℝ) : ℂ) ^ 2)) = ‖hP.toLp P‖ ^ 2 :=
    by rw [← Complex.ofReal_pow]; exact Complex.ofReal_re _
  change ‖hf.toLp f‖ ^ 2 - 2 * RCLike.re (((‖hP.toLp P‖ : ℝ) : ℂ) ^ 2) +
      ‖hAP.toLp AP‖ ^ 2 ≤ _
  rw [hRe]
  linarith only [hvReal, hc]

/-- The integrated (T2) variance bound controls a round trip from
each earlier level, including the spins. -/
public theorem backward_round_trip_of_transfer (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hT : TransferOfGradients.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g →
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M →
      let Ch := depthChain D.b D.Q M (T.lam M) g
      ∀ J : Ch.LinkFamily, Ch.IsLinkFamily J →
      ∀ (e d : ℕ) (h : e + (d + 1) ≤ M + 1)
        (F : TorusField (Ch.extSide e) → ℂ)
        (GF : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ),
        IsWeakGrad (Ch.extLaw e) F GF →
        let G := Ch.condExpUp e (d + 1) h F
        let lift := Ch.condExpDown e (d + 1) h G
        let ratio := Ch.extEll e / Ch.extEll (e + (d + 1))
        (sqNorm (Ch.extLaw e) (fun x => F x - lift x)).toReal ≤
          C * ratio⁻¹ ^ 2 * (sqNormField (Ch.extLaw e) GF).toReal := by
  refine MobilityAux.tunedEventually_mono ?_ hT
  intro D hD'
  obtain ⟨_, _, C, hC, hT⟩ := hD'
  refine ⟨C, hC, hT.mono ?_⟩
  intro g hTg hg T M hM Ch J hJ e d h F GF hF G lift ratio
  have hVar := (hTg T M hM J hJ e d h).2.2 F GF hF
  have hm (x : TorusSite (Ch.extSide e)) :
      AEMeasurable (fun z => ‖GF z x‖ₑ ^ 2) (Ch.extLaw e) :=
    (hF.2.1 x).aestronglyMeasurable.aemeasurable.enorm.pow_const _
  have hm' : AEMeasurable (fun z => ∑ x, ‖GF z x‖ₑ ^ 2) (Ch.extLaw e) := by fun_prop
  obtain ⟨hCond, hInt⟩ := lintegral_condSqUp hCons D.b D.Q M (T.lam M) g hg e (d + 1) h _ hm'
  have hIntegrated : (∫⁻ y, Ch.condVarUp e (d + 1) h F y ∂Ch.extLaw (e + (d + 1))) ≤
      ENNReal.ofReal (C * ratio⁻¹ ^ 2) * sqNormField (Ch.extLaw e) GF := by
    refine (lintegral_mono hVar).trans_eq ?_
    have hi := lintegral_const_mul'' (ENNReal.ofReal (C * ratio⁻¹ ^ 2)) hCond
    rw [hInt] at hi
    exact hi
  have hUp := backward_round_trip_variance hD hCons D.b D.Q M (T.lam M) g hg e (d + 1) h F hF.1
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (sqNormField_ne_top hF.2.1)) hIntegrated
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hr
  exact hUp.trans hr

end Phi44.Proofs.Source
