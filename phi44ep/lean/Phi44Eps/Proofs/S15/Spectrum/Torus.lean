module

public import Phi44Eps.Statements.S15.ResponseStatements
public import Phi44Eps.Statements.Foundations.FndB.SpectralMeasure
import Phi44Eps.Proofs.Foundations.Spectral.Main
import Phi44Eps.Proofs.Foundations.SpinEnergy.Energy
import Phi44Eps.Proofs.S15.Correlation.Main
import Phi44Eps.Proofs.S15.Correlation.Semigroup
import Phi44Eps.Proofs.S15.Correlation.Torus
import Phi44Eps.Proofs.S15.CorrelationLimit.Torus
import Phi44Eps.Proofs.S15.Langevin.TorusLaw
import Phi44Eps.Proofs.S15.Spectrum.Expansion
import Phi44Eps.Proofs.S15.Spectrum.Kernel

/-!
# The spectral measure of `X_v` on a torus

`exists_torusSpectrum`: the spectral measure of `-𝓛` for `X_v` (`SpectralMeasure.partResolvent.Stmt`) satisfies the formulas e.vol.spectral, e.vol.quadratic and e.vol.schur (`paper/phi44eps.tex`, lines 5740–5788), and
`Γ_κ[v]` is the minimum `torusSpinResponse` of the energy.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal InnerProductSpace

namespace Phi44Eps.Proofs.SpectrumKernel

open Correlation

/-- The response depends on the class of the observable in `L²(μ)` only. -/
private theorem diffusionResponse_congr {X : Type*} [Fintype X] [DecidableEq X] (B : Matrix X X ℝ) (μ : Measure (X → ℝ)) (κ : ℝ) {f f' : (X → ℝ) → ℝ} (h : f =ᵐ[μ] f') :
    diffusionResponse B μ κ f = diffusionResponse B μ κ f' := by
  simp only [diffusionResponse]
  refine iInf_congr fun F => congrArg (· + _) (integral_congr_ae ?_)
  filter_upwards [h] with u hu
  rw [hu]

private theorem exists_spectral {X : Type} [Fintype X] [DecidableEq X] {U : (X → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) {μ : Measure (X → ℝ)} (hμ : μ = gibbsMeasure U) (hp : IsProbabilityMeasure μ)
    (f : Lp ℝ 2 μ) : ∃ σ, IsSpectralMeasure 1 μ f σ ∧ ∀ κ : ℝ, 0 < κ → diffusionResponse 1 μ κ f = ∫ u, u / (u + κ) ∂σ := by
  subst hμ
  obtain ⟨⟨σ, hσ, -⟩, h⟩ := spectralMeasureResolvent X 1 U (by simp) hU hp f
  exact ⟨σ, hσ, fun κ hκ => (h σ hσ κ hκ).2.2.2⟩

variable {n : ℕ} [NeZero n] {ε lam : ℝ} {g : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : TorusSite n → ℝ≥0 → Ω → ℝ} {φ : ℝ≥0 → Ω → TorusField n}

/-- **The spectral measure on a torus**, and `Γ_κ[v]` as the minimum of the energy. -/
theorem exists_torusSpectrum (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hg' : g < ⊤) (h : IsTorusDynamics ε g lam n W φ P) (v : TorusField n) :
    ∃ σ, IsResponseSpectrum φ P v σ ∧ IsLaplaceTransform σ (observableCorr φ P (fieldPairing v) (fieldPairing v)) ∧
      ∀ κ : ℝ, 0 < κ → responseForm φ P κ v = torusSpinResponse ε g lam n κ v := by
  have hA := isSymm_torusInteraction n ε
  have hJ : (torusMatrix n ε lam 0).IsSymm := by
    rw [torusMatrix_eq]
    exact (hA.add (Matrix.isSymm_diagonal _)).neg
  obtain ⟨hU, hlaw, -⟩ := Phi44Eps.Proofs.spinEnergy (TorusSite n) g 0 _ 0 hg hg' hJ
  have hp := hU.isProbabilityMeasure
  rw [← hlaw] at hp
  have hF : MemLp (fieldPairing v) 2 (ferroLaw g 0 (torusMatrix n ε lam 0) 0) := by
    have e : fieldPairing v = fun u => ∑ x, v x * u x := funext fun u => by rw [fieldPairing, tsum_fintype]
    rw [e]
    exact memLp_finsetSum _ fun x _ => (memLp_spin hg hg' x).const_mul (v x)
  obtain ⟨σ, hσ, hΓ⟩ := exists_spectral hU.contDiff hlaw hp hF.toLp
  have hcorr (t : ℝ≥0) := observableCorr_eq hA hg hg' torusMatrix_eq (isLangevinFrom_of_torus hg' h) hF hF t
  have hL : IsLaplaceTransform σ (observableCorr φ P (fieldPairing v) (fieldPairing v)) := by
    refine ⟨hσ.isFiniteMeasure, hσ.nonneg, fun t ht => ?_⟩
    have h1 := (hcorr t.toNNReal).2
    rw [Real.coe_toNNReal t ht] at h1
    exact h1.trans (hσ.eq t ht)
  have hC := CorrelationLimit.isTorusCorr_timeCorr hε hg hg' h
  have hst := (torusDynamicsLawUnique ε hε g hg hg' lam ⟨n, NeZero.pos n⟩).2 Ω P W φ h |>.1
  have hint := integrable_spin_mul hg hg' h
  have hdiag (x : TorusSite n) : timeCorr φ P x x = timeCorr φ P 0 0 := by
    have h1 := hC.translation 0 0 x
    rwa [zero_add] at h1
  have hK : IsCorrKernel (torusKineticKernel n ε 0 + lam + 3 * g.toReal * timeCorr φ P 0 0 0) (timeCorr φ P) :=
    { bounded := ⟨_, fun x y t _ => abs_timeCorr_le hst hint (fun x => by rw [hdiag]) x y t⟩
      differentiableAt := hC.differentiableAt
      nonneg := hC.nonneg
      sum_le := fun x t ht S => (Finset.sum_le_univ_sum_of_nonneg fun y => hC.nonneg x y t ht).trans (hC.sum_le x t ht)
      symm := hC.symm
      lower := fun x t ht => by
        rw [hdiag x]
        exact hC.lower t ht }
  have hv : Summable fun x => |v x| := Summable.of_finite
  have H := hK.isResponseSpectrum hv (fun t => (hcorr t).1) (fun t _ => observableCorr_eq_tsum hst hint (fun x => by rw [hdiag]) hv (fun _ => .of_forall fun _ => Summable.of_finite) t) hL
    fun κ hκ => responseKernelTorus ε hε g hg hg' lam n Ω P W φ h κ hκ
  refine ⟨σ, H, hL, fun κ hκ => ?_⟩
  rw [H.quadratic κ hκ, ← hΓ κ hκ, torusSpinResponse, torusLaw_eq_ferroLaw hg']
  exact diffusionResponse_congr 1 _ κ hF.coeFn_toLp

end Phi44Eps.Proofs.SpectrumKernel
