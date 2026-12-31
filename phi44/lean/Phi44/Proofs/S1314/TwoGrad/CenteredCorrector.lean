module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.Posterior
import Phi44.Proofs.S1314.TwoGrad.KernelDuality
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S1314.TwoGrad.WeakDomain
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# Centered correctors conditioned on an observation

Line 5237 uses the zero-momentum response estimate at the shorter
length. The centered conditional mean is bounded by the conditional
difference from the constant wave coefficient.
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.TwoGrad

/-- Centering the conditioned column costs no factor in the
squared norm bound of line 5317. -/
public theorem conditional_centered_column_le
    (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (d : ℕ) (hd : 0 + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    let μ := C.extLaw 0
    let ν := C.extLaw (0 + d)
    ∀ (f w : TorusField (C.extSide 0) → ℂ) (a c : ℂ),
      MemLp f 2 μ → MemLp w 2 μ → (∀ᵐ x ∂μ, a * f x - c = w x) →
      let m := ∫ x, f x ∂μ
      ‖a‖ ^ 2 * (sqNorm ν (C.condExpUp 0 d hd (fun x => f x - m))).toReal ≤
        (sqNorm ν (C.condExpUp 0 d hd w)).toReal := by
  intro C μ ν f w a c hf hw he m
  have : IsProbabilityMeasure μ := (hD b Q M mass g hg).1.isProbabilityMeasure
  have : IsProbabilityMeasure ν := by
    obtain ⟨hm, hp, hb⟩ := forwardLaw_marginal hD hCons b Q M mass g hg 0 d hd
    change μ.bind _ = ν at hb
    exact hb ▸ isProbabilityMeasure_bind hm.aemeasurable (ae_of_all _ hp)
  obtain ⟨hm, hp, hb⟩ := backwardLaw_marginal hD hCons b Q M mass g hg 0 d hd
  let K := C.stepLawUp 0 d hd
  let P := C.condExpUp 0 d hd
  have he' : ∀ᵐ y ∂ν, ∀ᵐ x ∂K y, a * f x - c = w x := by
    apply Measure.ae_ae_of_ae_bind hm.aemeasurable
    rwa [hb]
  have hL : MemLp (fun x => f x - m) 2 μ := hf.sub (memLp_const m)
  have hPf := (condExpUp_memLp hD hCons b Q M mass g hg 0 d hd f hf).1
  have hPw := (condExpUp_memLp hD hCons b Q M mass g hg 0 d hd w hw).1
  have hPL := (condExpUp_memLp hD hCons b Q M mass g hg 0 d hd _ hL).1
  have hfK := condExpUp_ae_posterior hD hCons b Q M mass g hg 0 d hd f hf
  have hwK := condExpUp_ae_posterior hD hCons b Q M mass g hg 0 d hd w hw
  have hLK := condExpUp_ae_posterior hD hCons b Q M mass g hg 0 d hd _ hL
  have hpairs : ∀ᵐ y ∂ν, P w y = a * P f y - c ∧
      P (fun x => f x - m) y = P f y - m := by
    filter_upwards [he', hfK, hwK, hLK] with y hy hyf hyw hyl
    have := hp y
    have hi := hyf.1.integrable (by norm_num)
    have hJ (z : ℂ) : Integrable (fun _ : TorusField (C.extSide 0) => z) (K y) := integrable_const z
    constructor
    · change C.condExpUp 0 d hd w y = a * C.condExpUp 0 d hd f y - c
      rw [hyw.2, hyf.2, ← integral_congr_ae hy, integral_sub (hi.const_mul a) (hJ c),
        integral_const_mul, integral_const, probReal_univ, one_smul]
    · change C.condExpUp 0 d hd (fun x => f x - m) y = C.condExpUp 0 d hd f y - m
      rw [hyl.2, hyf.2, integral_sub hi (hJ m), integral_const, probReal_univ, one_smul]
  have hmean : ∫ y, P f y ∂ν = m := by
    have hi : Integrable f (ν.bind K) := by rw [hb]; exact hf.integrable (by norm_num)
    calc
      _ = ∫ y, ∫ x, f x ∂K y ∂ν := integral_congr_ae (hfK.mono fun _ hy => hy.2)
      _ = ∫ x, f x ∂ν.bind K := (integral_probability_bind _ _ hm hp f hi).symm
      _ = m := by rw [hb]
  have hmeanw : ∫ y, P w y ∂ν = a * m - c := by
    rw [integral_congr_ae (hpairs.mono fun _ hy => hy.1),
      integral_sub ((hPf.integrable (by norm_num)).const_mul a) (integrable_const c),
      integral_const_mul, hmean, integral_const, probReal_univ, one_smul]
  change MemLp (P w) 2 ν at hPw
  change MemLp (P (fun x => f x - m)) 2 ν at hPL
  have hvar := complex_variance_eq_sub hPw
  have hEq : ‖a‖ ^ 2 * (∫ y, ‖P (fun x => f x - m) y‖ ^ 2 ∂ν) =
      ∫ y, ‖P w y - ∫ z, P w z ∂ν‖ ^ 2 ∂ν := by
    rw [← integral_const_mul, hmeanw]
    apply integral_congr_ae
    filter_upwards [hpairs] with y hy
    rw [hy.1, hy.2, show a * P f y - c - (a * m - c) = a * (P f y - m) by ring, norm_mul, mul_pow]
  change ‖a‖ ^ 2 * (sqNorm ν (P (fun x => f x - m))).toReal ≤ (sqNorm ν (P w)).toReal
  dsimp only [sqNorm]
  rw [OneForm.sqNormReal hPL, OneForm.sqNormReal hPw, hEq, hvar]
  exact sub_le_self _ (sq_nonneg _)

end Phi44.Proofs.TwoGrad
