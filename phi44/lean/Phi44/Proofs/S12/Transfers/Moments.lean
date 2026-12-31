module

public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S12.Exist.GibbsData
import Phi44.Proofs.S8b.Exports.PredictionChainPairing
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Linear observables used in Tweedie's formula

The test observables in Proposition 12.3, paper line 4056, lie in the
square-integrable domain of the conditional chain rule.
-/

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Matrix ContDiff

namespace Phi44.Proofs.Transfers

private theorem bind_map_prod {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (F : X × Y → Z) (hF : Measurable F) :
    μ.bind (fun x => ν.map fun y => F (x, y)) = (μ.prod ν).map F := by
  have hm : Measurable (fun x => ν.map fun y => F (x, y)) := by
    rw [Measure.measurable_measure]
    intro s hs
    convert measurable_measure_prodMk_left (ν := ν) (hF hs) using 1
    funext x
    exact Measure.map_apply (hF.comp measurable_prodMk_left) hs
  ext s hs
  rw [Measure.bind_apply hs hm.aemeasurable, Measure.map_apply hF hs, Measure.prod_apply (hF hs)]
  apply lintegral_congr
  intro x
  exact Measure.map_apply (hF.comp measurable_prodMk_left) hs

/-- Coordinate functions have finite second moments at every level. -/
public theorem coordinate_memLp (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hLift : LiftLaw.Stmt) (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e : ℕ) (he : e ≤ M + 1) :
    let Ch := depthChain b Q M mass g
    ∀ i : TorusSite (Ch.extSide e), MemLp (fun x => x i) 2 (Ch.extLaw e) := by
  let Ch := depthChain b Q M mass g
  have hSpin := (hD b Q M mass g hg).1
  have hm (i : TorusSite (Ch.extSide 0)) :
      MemLp (fun x => x i) 2 (Ch.extLaw 0) := by
    change MemLp (fun x : TorusField (levelSide Q b M 0) => x i) 2 (torusGibbs _ mass g)
    simpa only [pow_one] using S12Exist.torusPower_memLp mass g hg hSpin i 1
  cases e with
  | zero => exact hm
  | succ e =>
    suffices ∀ i : TorusSite (Ch.extSide (0 + (e + 1))),
        MemLp (fun x : TorusField (Ch.extSide (0 + (e + 1))) => x i) 2 (Ch.extLaw (0 + (e + 1))) by
      dsimp only
      exact Eq.mp (congrArg (fun n => ∀ i : TorusSite (Ch.extSide n),
        MemLp (fun x : TorusField (Ch.extSide n) => x i) 2 (Ch.extLaw n)) (Nat.zero_add _)) this
    intro i
    have hz : 0 + (e + 1) ≤ Ch.M + 1 := by
      change 0 + (e + 1) ≤ M + 1
      omega
    obtain ⟨S, _, _, hS⟩ := hLift Ch 0 (e + 1) hz
    let A := Ch.meanMap 0 (e + 1) hz
    let μ := Ch.extLaw 0
    let ν := multivariateGaussian 0 S
    let F (p : TorusField (Ch.extSide 0) × EuclideanSpace ℝ (TorusSite (Ch.extSide (0 + (e + 1))))) :=
      A *ᵥ p.1 + WithLp.ofLp p.2
    have hF : Measurable F := by
      unfold F
      exact ((A.mulVecLin.toContinuousLinearMap.continuous.measurable).comp measurable_fst).add
        ((WithLp.measurable_ofLp _ _).comp measurable_snd)
    have hMarg := (exports_forwardLaw_marginal hD hCons b Q M mass g hg 0 (e + 1) hz).2.2
    change μ.bind (Ch.forwardLaw 0 (e + 1) hz) = Ch.extLaw (0 + (e + 1)) at hMarg
    rw [show Ch.forwardLaw 0 (e + 1) hz = (fun x => ν.map fun y => F (x, y)) from funext hS] at hMarg
    have hmarg : Ch.extLaw (0 + (e + 1)) = (μ.prod ν).map F :=
      hMarg.symm.trans (bind_map_prod μ ν F hF)
    rw [hmarg, memLp_map_measure_iff ((continuous_apply i).measurable.aestronglyMeasurable)
      hF.aemeasurable]
    let : IsProbabilityMeasure μ := hSpin.isProbabilityMeasure
    have hlin : MemLp (fun x => (A *ᵥ x) i) 2 μ :=
      memLp_finsetSum _ fun j _ => (hm j).const_mul (A i j)
    have hnoise : MemLp (fun x : EuclideanSpace ℝ (TorusSite (Ch.extSide (0 + (e + 1)))) => WithLp.ofLp x i) 2 ν := by
      let f : StrongDual ℝ (EuclideanSpace ℝ (TorusSite (Ch.extSide (0 + (e + 1))))) :=
        PiLp.proj 2 (fun _ => ℝ) i
      exact IsGaussian.memLp_dual ν f 2 (by simp)
    exact (hlin.comp_fst ν).add (hnoise.comp_snd μ)

/-- A finite real linear combination of coordinates, viewed as complex,
has the constant classical gradient in the weak calculus. -/
public theorem linear_weakGrad {I : Type*} [Fintype I] [DecidableEq I]
    (μ : Measure (I → ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ i : I, MemLp (fun x => x i) 2 μ) (a : I → ℝ) :
    IsWeakGrad μ (fun x => (Complex.ofReal (a ⬝ᵥ x))) (fun _ i => (a i : ℂ)) := by
  let F (x : I → ℝ) : ℂ := (Complex.ofReal (a ⬝ᵥ x))
  let L : (I → ℝ) →L[ℝ] ℂ := ∑ i, (a i) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i))
  have he (x : I → ℝ) : L x = F x := by
    simp only [L, F, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, _root_.sum_apply,
      _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Complex.ofRealCLM_apply, Complex.real_smul]
  have hF : MemLp F 2 μ := (memLp_finsetSum Finset.univ fun i _ => (hμ i).const_mul (a i)).ofReal
  refine ⟨hF, fun _ => memLp_const _, ?_⟩
  intro ψ hψ hψc i
  have hC : Continuous F := (funext he) ▸ L.continuous
  have hχ : Continuous (fun x => (Complex.ofReal (partialAt ψ i x))) :=
    Complex.continuous_ofReal.comp ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hc : HasCompactSupport (fun x => (Complex.ofReal (partialAt ψ i x))) :=
    (hψc.fderiv ℝ).comp_left (g := fun D : (I → ℝ) →L[ℝ] ℝ => (D (Pi.single i 1) : ℂ)) (by simp)
  have h0 := (hC.mul hχ).integrable_of_hasCompactSupport (μ := volume) (hc.mul_left (f := F))
  have h1 := (continuous_const.mul (Complex.continuous_ofReal.comp hψ.continuous)).integrable_of_hasCompactSupport (μ := volume)
    ((hψc.comp_left Complex.ofReal_zero).mul_left (f := fun _ => (a i : ℂ)))
  refine ⟨h0, h1, ?_⟩
  have hD (x : I → ℝ) : fderiv ℝ F x (Pi.single i 1) = (a i : ℂ) := by
    rw [← funext he, L.fderiv, he]
    dsimp only [F]
    rw [dotProduct_single_one]
  have hψ' : Differentiable ℝ (fun x => (ψ x : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp (hψ.differentiable (by simp))
  have hψD (x : I → ℝ) : fderiv ℝ (fun x => (ψ x : ℂ)) x (Pi.single i 1) = (Complex.ofReal (partialAt ψ i x)) := by
    exact congrArg (fun D : (I → ℝ) →L[ℝ] ℂ => D (Pi.single i 1))
      ((Complex.ofRealCLM.hasFDerivAt.comp x (hψ.differentiable (by simp) x).hasFDerivAt).fderiv)
  have h02 := (hC.mul (Complex.continuous_ofReal.comp hψ.continuous)).integrable_of_hasCompactSupport (μ := volume)
    ((hψc.comp_left Complex.ofReal_zero).mul_left (f := F))
  have h01 : Integrable (fun x => F x * fderiv ℝ (fun x => (ψ x : ℂ)) x (Pi.single i 1)) := by
    simp only [hψD]
    exact h0
  have h11 : Integrable (fun x => fderiv ℝ F x (Pi.single i 1) * (ψ x : ℂ)) := by
    simp only [hD]
    exact h1
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h11 h01 h02
    (fun x _ => ((funext he) ▸ L.differentiable : Differentiable ℝ F) x) (fun x _ => hψ' x)
  simp only [hD, hψD] at hh
  simpa only [F] using hh

end Phi44.Proofs.Transfers
