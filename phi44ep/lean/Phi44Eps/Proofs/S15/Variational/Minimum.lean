module

public import Phi44Eps.Statements.S15.VariationalStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.Resolvent.Equation
import Phi44Eps.Proofs.Foundations.SpinEnergy.Calculus
import Phi44Eps.Proofs.Foundations.SpinEnergy.Energy
import Phi44Eps.Proofs.S15.Spectrum.Torus
import Phi44Eps.Proofs.S15.Variational.Lipschitz

/-!
# The response as a minimum over the form domain, and the upper bound for the mobility

Paper `paper/phi44eps.tex`, lines 5816–5846. The targets are `variationalFormulasMinimum` (e.vol.min) and `variationalFormulasMobility` (e.vol.upper). With `F_* = κ(κ - 𝓛)⁻¹ X_v` the energy of `F` is
`Γ_κ[v] + 𝔼[(F - F_*)²] + κ⁻¹ 𝔼[|∂(F - F_*)|²]` (`ResolventEquation.Stmt`), and `Γ_κ[v]` is the response of every stationary dynamics by the spectral measure of `X_v`. For the mobility the trial function is
`X_{v₀} + f`, whose gradient is `v₀ + ∂f`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Matrix

namespace Phi44Eps.Proofs

namespace Variational

section Minimum

variable {X : Type} [Fintype X] [DecidableEq X] {μ : Measure (X → ℝ)}

private theorem gradientEnergy_one (V : Lp (EuclideanSpace ℝ X) 2 μ) : gradientEnergy 1 μ V = ∫ φ, ‖V φ‖ ^ 2 ∂μ := by
  simp only [gradientEnergy, Matrix.one_mulVec, normSq, EuclideanSpace.real_norm_sq_eq]

private theorem diffusionResponse_congr (κ : ℝ) {f f' : (X → ℝ) → ℝ} (h : f =ᵐ[μ] f') : diffusionResponse 1 μ κ f = diffusionResponse 1 μ κ f' := by
  simp only [diffusionResponse]
  refine iInf_congr fun F => congrArg (· + _) (integral_congr_ae ?_)
  filter_upwards [h] with u hu
  rw [hu]

omit [Fintype X] [DecidableEq X] in
private theorem norm_sq_sub {f : (X → ℝ) → ℝ} (hf : MemLp f 2 μ) (F : Lp ℝ 2 μ) : ‖hf.toLp f - F‖ ^ 2 = ∫ φ, (f φ - F φ) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hf.toLp f) F, hf.coeFn_toLp] with φ h1 h2
  rw [h1, Pi.sub_apply, h2, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- The infimum over the test functions is the minimum over the form domain. -/
private theorem response_minimum {U : (X → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) (hμ : μ = gibbsMeasure U) (hp : IsProbabilityMeasure μ) {f : (X → ℝ) → ℝ} (hf : MemLp f 2 μ) {κ : ℝ} (hκ : 0 < κ) :
    (∀ F V, InFormDomain μ F V → diffusionResponse 1 μ κ f ≤ ∫ φ, (f φ - F φ) ^ 2 ∂μ + κ⁻¹ * ∫ φ, ‖V φ‖ ^ 2 ∂μ) ∧
      ∃ F V, InFormDomain μ F V ∧ diffusionResponse 1 μ κ f = ∫ φ, (f φ - F φ) ^ 2 ∂μ + κ⁻¹ * ∫ φ, ‖V φ‖ ^ 2 ∂μ := by
  subst hμ
  obtain ⟨Vs, hVs, -, h⟩ := resolventEquation X 1 U (by simp) hU hp (hf.toLp f) κ hκ
  rw [← diffusionResponse_congr κ hf.coeFn_toLp]
  refine ⟨fun F V hF => ?_, _, Vs, hVs, ?_⟩
  · have h1 := (h F V hF).2
    rw [norm_sq_sub, gradientEnergy_one V, gradientEnergy_one] at h1
    rw [h1, add_assoc]
    exact le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.2 hκ.le) (integral_nonneg fun φ => sq_nonneg _)))
  · have h1 := (h _ Vs hVs).2
    rw [norm_sq_sub, gradientEnergy_one Vs, sub_self, sub_self, gradientEnergy_one] at h1
    have h2 : ∫ φ, ‖(0 : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U)) φ‖ ^ 2 ∂gibbsMeasure U = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ X) 2 (gibbsMeasure U)] with φ hφ
      rw [hφ]
      simp
    rw [h2, norm_zero] at h1
    rw [h1]
    ring

end Minimum

section Linear

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private theorem fieldPairing_eq (v : X → ℝ) : fieldPairing v = ⇑(∑ x, v x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x) := funext fun φ => by
  simp [fieldPairing, tsum_fintype]

private theorem spinGradient_fieldPairing (v φ : X → ℝ) : spinGradient (fieldPairing v) φ = v := funext fun x => by
  rw [spinGradient, fieldPairing_eq, ContinuousLinearMap.fderiv]
  simp [Pi.single_apply]

/-- `X_v` is in the form domain, and its gradient is the constant vector `v`. -/
private theorem inFormDomain_pairing {g : ℝ≥0∞} (hg : 0 < g) (hg' : g < ⊤) (b : ℝ) (J : Matrix X X ℝ) (h v : X → ℝ) :
    ∃ (F : Lp ℝ 2 (ferroLaw g b J h)) (V : Lp (EuclideanSpace ℝ X) 2 (ferroLaw g b J h)), InFormDomain (ferroLaw g b J h) F V ∧ F =ᵐ[ferroLaw g b J h] fieldPairing v ∧
      V =ᵐ[ferroLaw g b J h] fun _ => WithLp.toLp 2 v := by
  let L : (X → ℝ) →L[ℝ] ℝ := ∑ x, v x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x
  have hL : fieldPairing v = ⇑L := fieldPairing_eq v
  have hl : LocallyLipschitz (fieldPairing v) := hL ▸ L.lipschitzWith.locallyLipschitz
  have hb (φ : X → ℝ) : |fieldPairing v φ| ≤ (‖L‖ + ‖v‖) * (1 + ‖φ‖) ^ 1 := by
    have h1 := L.le_opNorm φ
    rw [hL, ← Real.norm_eq_abs, pow_one]
    refine h1.trans (mul_le_mul (le_add_of_nonneg_right (norm_nonneg v)) (le_add_of_nonneg_left zero_le_one) (norm_nonneg φ) (by positivity))
  obtain ⟨hF, hV, h1⟩ := locallyLipschitzInFormDomain X g b J h hg hg' (fieldPairing v) (‖L‖ + ‖v‖) 1 hl hb fun φ _ => by
    rw [spinGradient_fieldPairing, pow_one]
    calc ‖v‖ ≤ ‖L‖ + ‖v‖ := le_add_of_nonneg_left (norm_nonneg _)
      _ ≤ (‖L‖ + ‖v‖) * (1 + ‖φ‖) := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (norm_nonneg φ))
  refine ⟨_, _, h1, hF.coeFn_toLp, hV.coeFn_toLp.trans (.of_forall fun φ => ?_)⟩
  simp only [spinGradient_fieldPairing]

end Linear

section Torus

variable {n : ℕ} [NeZero n] {ε lam κ : ℝ} {g : ℝ≥0∞}

private theorem torus_minimum (hg : 0 < g) (hg' : g < ⊤) (hκ : 0 < κ) (v : TorusField n) :
    (∀ F V, InFormDomain (torusLaw n ε g lam 0 0) F V →
        torusSpinResponse ε g lam n κ v ≤ ∫ φ, (fieldPairing v φ - F φ) ^ 2 ∂torusLaw n ε g lam 0 0 + κ⁻¹ * ∫ φ, ‖V φ‖ ^ 2 ∂torusLaw n ε g lam 0 0) ∧
      ∃ F V, InFormDomain (torusLaw n ε g lam 0 0) F V ∧
        torusSpinResponse ε g lam n κ v = ∫ φ, (fieldPairing v φ - F φ) ^ 2 ∂torusLaw n ε g lam 0 0 + κ⁻¹ * ∫ φ, ‖V φ‖ ^ 2 ∂torusLaw n ε g lam 0 0 := by
  exact response_minimum (contDiff_spinEnergy g (-lam) (torusMatrix n ε lam 0) 0) (ferroLaw_eq_gibbsMeasure hg hg' _ _ _) (isProbabilityMeasure_ferroLaw hg _ _ _)
    (memLp_pairing hg _ _ _ v) hκ

end Torus

end Variational

open Variational

/-- **Lemma 15.8, the minimum** (`Phi44Eps.VariationalFormulas.partMinimum.Stmt`; paper, e.vol.min, line 5820). -/
theorem variationalFormulasMinimum : Phi44Eps.VariationalFormulas.partMinimum.Stmt := by
  intro ε hε g hg hg' lam n _ κ v hκ μ E
  refine ⟨fun Ω _ P _ W φ h => ?_, torus_minimum hg hg' hκ v⟩
  obtain ⟨σ, -, -, h1⟩ := SpectrumKernel.exists_torusSpectrum hε hg hg' h v
  exact h1 κ hκ

/-- **The upper bound for the mobility** (`Phi44Eps.VariationalFormulas.partMobility.Stmt`; paper, e.vol.upper, line 5844). -/
theorem variationalFormulasMobility : Phi44Eps.VariationalFormulas.partMobility.Stmt := by
  intro ε hε g hg hg' lam n _ κ hκ μ f V hf
  obtain ⟨F₀, V₀, h₀, hF₀, hV₀⟩ : ∃ (F : Lp ℝ 2 μ) (V : Lp (EuclideanSpace ℝ (TorusSite n)) 2 μ), InFormDomain μ F V ∧ F =ᵐ[μ] fieldPairing (zeroWave n) ∧
      V =ᵐ[μ] fun _ => WithLp.toLp 2 (zeroWave n) := inFormDomain_pairing hg hg' (-lam) (torusMatrix n ε lam 0) 0 (zeroWave n)
  have h1 : InFormDomain μ (F₀ + f) (V₀ + V) := Submodule.add_mem _ h₀ hf
  have h2 := (torus_minimum (ε := ε) (lam := lam) hg hg' hκ (zeroWave n)).1 _ _ h1
  have e1 : ∫ φ, (fieldPairing (zeroWave n) φ - (F₀ + f) φ) ^ 2 ∂μ = ∫ φ, f φ ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add F₀ f, hF₀] with φ h3 h4
    rw [h3, Pi.add_apply, h4]
    ring
  have e2 : ∫ φ, ‖(V₀ + V) φ‖ ^ 2 ∂μ = ∫ φ, ‖WithLp.toLp 2 (zeroWave n) + V φ‖ ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add V₀ V, hV₀] with φ h3 h4
    rw [h3, Pi.add_apply, h4]
  rw [e1, e2] at h2
  refine (mul_le_mul_of_nonneg_left h2 hκ.le).trans (le_of_eq ?_)
  rw [mul_add, mul_inv_cancel_left₀ hκ.ne', add_comm]

end Phi44Eps.Proofs
