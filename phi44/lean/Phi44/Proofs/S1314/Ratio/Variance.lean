module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S12.Step.SpinVariance
import Phi44.Proofs.S12.Step.SpinTransfer
import Phi44.Proofs.S12.Step.SpinFluctuation
import Phi44.Proofs.S12.Step.GradientDifference
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S1314.TwoGrad.FieldPairing
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.TwoGrad.RareEventShift

/-!
# Replacing the response by its conditional mean

At line 5350, the recent piece of the response is controlled by the
conditional variance estimate (T2), and the earlier piece by its spin
second moment.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Ratio

open S12Step TwoGrad

/-- Conditional fluctuations reduce the projected norm by at most the
square root of their integrated variance. -/
public theorem projection_norm_gap (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hDom : ChainDomination.Stmt) {b Q M : ℕ} [NeZero b] [NeZero Q]
    {mass g : ℝ} (hg : 0 < g) (j : ℕ) (hj : j ≤ M) :
    let C := depthChain b Q M mass g
    let μ := C.extLaw 0
    let ν := C.extLaw (j + 1)
    ∀ (F U : TorusField (C.side 0) → ℂ) (G : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ),
      IsWeakGrad μ F G → MemLp U 2 μ →
      ∀ (A : ℝ), 0 ≤ A →
      (∀ ψ, C.condVarUp 0 (j + 1) (by change 0 + (j + 1) ≤ M + 1; omega) F ψ ≤
        ENNReal.ofReal (A ^ 2) * C.condSqUp 0 (j + 1) (by change 0 + (j + 1) ≤ M + 1; omega)
          (fun φ => ∑ x, ‖G φ x‖ₑ ^ 2) ψ) →
      |Real.sqrt (sqNorm μ (F + U)).toReal - Real.sqrt (sqNorm ν (C.spinsTo j hj (F + U))).toReal| ≤
        Real.sqrt 2 * (A * Real.sqrt (sqNormField μ G).toReal + Real.sqrt (sqNorm μ U).toReal) := by
  intro C μ ν F U G hF hU A hA hVar
  let V (f : TorusField (C.side 0) → ℂ) :=
    ∫⁻ ψ, ∫⁻ φ, ‖f φ - C.spinsTo j hj f ψ‖ₑ ^ 2 ∂C.spinsLawGiven j hj ψ ∂ν
  have hVarF : V F ≤ ENNReal.ofReal (A ^ 2) * sqNormField μ G :=
    spin_transfer_variance hD hCons hg j hj F G hF _ hVar
  have hVarTot : V (F + U) ≤ 2 * (ENNReal.ofReal (A ^ 2) * sqNormField μ G) + 2 * sqNorm μ U :=
    (spins_variance_comparison hD hCons hDom hg j hj F U hF.1 hU).trans
      (add_le_add (mul_le_mul' le_rfl hVarF) le_rfl)
  let f := F + U
  have hf : MemLp f 2 μ := hF.1.add hU
  have hP : MemLp (C.spinsTo j hj f) 2 ν := (spinsTo_memLp hD hCons hg j hj f hf).1
  obtain ⟨hMeas, hMarg⟩ := spinsLawGiven_marginal hD hCons b Q M mass g hg j hj
  have hSplit : sqNorm μ f = V f + sqNorm ν (C.spinsTo j hj f) := by
    have hh := spins_sq_error_split hD hCons hDom hg j hj f hf 0 (MemLp.zero)
    change (∫⁻ ψ, ∫⁻ φ, ‖f φ - (0 : ℂ)‖ₑ ^ 2 ∂C.spinsLawGiven j hj ψ ∂ν) =
      V f + sqNorm ν (fun ψ => C.spinsTo j hj f ψ - 0) at hh
    simp only [sub_zero] at hh
    rw [← hh]
    have hMarg' : ν.bind (C.spinsLawGiven j hj) = μ := hMarg
    let B (φ : TorusField (C.side 0)) := ‖f φ‖ₑ ^ 2
    have hB : AEMeasurable B (ν.bind (C.spinsLawGiven j hj)) :=
      hMarg'.symm ▸ hf.aestronglyMeasurable.aemeasurable.enorm.pow_const _
    change (∫⁻ φ, B φ ∂μ) = ∫⁻ ψ, ∫⁻ φ, B φ ∂C.spinsLawGiven j hj ψ ∂ν
    calc
      _ = ∫⁻ φ, B φ ∂ν.bind (C.spinsLawGiven j hj) := congrArg (fun κ => ∫⁻ φ, B φ ∂κ) hMarg'.symm
      _ = _ := Measure.lintegral_bind hMeas.aemeasurable hB

  have hVfin : V f ≠ ∞ := by
    exact ne_top_of_le_ne_top (scalar_sqNorm_ne_top hf) (le_self_add.trans_eq hSplit.symm)
  have hPfin : sqNorm ν (C.spinsTo j hj f) ≠ ∞ := scalar_sqNorm_ne_top hP
  have hReal := congrArg ENNReal.toReal hSplit
  rw [ENNReal.toReal_add hVfin hPfin] at hReal
  let x := (sqNorm ν (C.spinsTo j hj f)).toReal
  let y := (V f).toReal
  change (sqNorm μ f).toReal = y + x at hReal
  have hx : 0 ≤ x := ENNReal.toReal_nonneg
  have hy : 0 ≤ y := ENNReal.toReal_nonneg
  have hFin : (2 * (ENNReal.ofReal (A ^ 2) * sqNormField μ G) + 2 * sqNorm μ U) ≠ ∞ := by
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (sqNormField_ne_top hF.2.1)),
        ENNReal.mul_ne_top (by norm_num) (scalar_sqNorm_ne_top hU)⟩
  have hY := ENNReal.toReal_mono hFin hVarTot
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mp hFin).1 (ENNReal.add_ne_top.mp hFin).2,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg A),
    ENNReal.toReal_ofNat] at hY
  change |Real.sqrt (sqNorm μ f).toReal - Real.sqrt x| ≤ _
  rw [hReal, abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (le_add_of_nonneg_left hy)))]
  calc
    _ ≤ Real.sqrt y := by
      have hh : Real.sqrt (y + x) ≤ Real.sqrt y + Real.sqrt x := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        nlinarith only [Real.sq_sqrt hx, Real.sq_sqrt hy,
          mul_nonneg (Real.sqrt_nonneg y) (Real.sqrt_nonneg x)]
      linarith only [hh]
    _ ≤ _ := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have h₁ := Real.sq_sqrt (ENNReal.toReal_nonneg (a := sqNormField μ G))
      have h₂ := Real.sq_sqrt (ENNReal.toReal_nonneg (a := sqNorm μ U))
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      change y ≤ _
      have hY' : y ≤ 2 * (A ^ 2 * (sqNormField μ G).toReal) + 2 * (sqNorm μ U).toReal := hY
      rw [← h₁, ← h₂] at hY'
      have hcross := mul_nonneg hA (mul_nonneg (Real.sqrt_nonneg (sqNormField μ G).toReal)
        (Real.sqrt_nonneg (sqNorm μ U).toReal))
      exact hY'.trans (by nlinarith only [hcross])

end Phi44.Proofs.Ratio
