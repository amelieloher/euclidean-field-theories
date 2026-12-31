module

public import Phi44Eps.Statements.S15.VariationalStatements
public import Phi44Eps.Statements.S16.Noise
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.S15.Poincare.Gradient
import Phi44Eps.Proofs.S16.Variance.Main

/-!
# The variance along the observations for a function of the field

Paper `paper/phi44eps.tex`, Proposition 14.5, Step 1 (lines 5331–5345). Lemma 16.7 (`varianceAlongObservations`) without cutoff, for a function of the field alone and in terms of the literal laws of the torus.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Matrix

namespace Phi44Eps.Proofs.SpecificHeat

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

/-- The model with the observation at the length `s`. -/
private abbrev model (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam s : ℝ) : ObsModel := ⟨ε, g, lam, N, s⟩

/-- The field of the pair `(φ, h_s)` without cutoff has the law of the torus. -/
theorem map_fst_pairLaw_top (s : ℝ) : (torusObsPairLaw N ε g lam s ⊤ 0).map Prod.fst = torusCutLawTop N ε g lam ⊤ 0 := by
  have hG := ObsEnergy.isGaussian_centredGaussian (torusWindowMatrix N ε s ⊤)
  rw [torusObsPairLaw, Measure.map_map measurable_fst (by fun_prop : Continuous fun p : TorusField N × TorusField N => (p.1, 0 + torusWindowMatrix N ε s ⊤ *ᵥ p.1 + p.2)).measurable]
  refine Measure.map_fst_prod.trans ?_
  rw [measure_univ, one_smul]

omit [NeZero N] in
theorem isChainBase_top : IsChainBase (⊤ : ℝ≥0∞) (0 : TorusField N) := ⟨ENNReal.zero_lt_top, fun _ => rfl⟩

/-- `|K_t^{1/2} ∂E_{t,k}[F]|²`. -/
@[expose] noncomputable def gradSqAt (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (F : TorusField N → ℝ) (t : ℝ) (k : TorusField N) : ℝ :=
  sqNorm (halfSmoothMatrix N t *ᵥ spinGradient (fun k => ∫ φ, F φ ∂torusCutLaw N ε g lam t k) k)

theorem variance_literal (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) {F : TorusField N → ℝ} (hF : Measurable F) (hL : MemLp F 2 (torusCutLawTop N ε g lam ⊤ 0))
    {r : ℝ} (hr : 0 < r) :
    (∀ t ∈ Ici r, Integrable (gradSqAt N ε g lam F t) (torusObsLaw N ε g lam t ⊤ 0)) ∧
    IntegrableOn (fun t => alphaExp ε * cutMass ε t / t * ∫ k, gradSqAt N ε g lam F t k ∂torusObsLaw N ε g lam t ⊤ 0) (Ici r) ∧
      Var[F; torusCutLawTop N ε g lam ⊤ 0] = meanCondCov N ε g lam r ⊤ 0 F F +
        ∫ t in Ici r, alphaExp ε * cutMass ε t / t * ∫ k, gradSqAt N ε g lam F t k ∂torusObsLaw N ε g lam t ⊤ 0 := by
  have hs : 0 < r / 2 := by positivity
  have hsr : r / 2 < r := by linarith
  have hL' : MemLp (fun p : TorusField N × TorusField N => F p.1) 2 (torusObsPairLaw N ε g lam (r / 2) ⊤ 0) := by
    rw [← map_fst_pairLaw_top (r / 2)] at hL
    exact hL.comp_of_map measurable_fst.aemeasurable
  have H := varianceAlongObservations (model N ε g lam (r / 2)) ⟨hε.1, hε.2, hg, hs⟩ ⊤ (0 : TorusField N) ⟨isChainBase_top, ENNReal.ofReal_lt_top⟩ r hsr le_top (fun p => F p.1) hL'
  obtain ⟨-, h0, h1, h2⟩ := H
  have e0 : coarseLengths r ⊤ = Ici r := by
    ext t
    simp [coarseLengths]
  have eG (t : ℝ) (ht : t ∈ Ici r) (k : TorusField N) :
      sqNorm ((model N ε g lam (r / 2)).smooth t *ᵥ (model N ε g lam (r / 2)).meanGradPair (.ofReal t) (fun p => F p.1) k) = gradSqAt N ε g lam F t k := by
    have h : (fun k => ∫ p, F p.1 ∂torusObsPairLaw N ε g lam (r / 2) (.ofReal t) k) = fun k => ∫ φ, F φ ∂torusCutLaw N ε g lam t k :=
      funext fun k => Poincare.scaleMean_fst (N := N) (ε := ε) (g := g) (lam := lam) (r / 2) (hr.trans_le ht) hF k
    rw [gradSqAt, ← h]
    rfl
  have e (t : ℝ) (ht : t ∈ Ici r) : (model N ε g lam (r / 2)).α * (model N ε g lam (r / 2)).d t *
      (∫ k, sqNorm ((model N ε g lam (r / 2)).smooth t *ᵥ (model N ε g lam (r / 2)).meanGradPair (.ofReal t) (fun p => F p.1) k) ∂torusObsLaw N ε g lam t ⊤ 0) / t =
      alphaExp ε * cutMass ε t / t * ∫ k, gradSqAt N ε g lam F t k ∂torusObsLaw N ε g lam t ⊤ 0 := by
    simp only [eG t ht]
    exact mul_div_right_comm _ _ _
  rw [e0] at h0 h1 h2
  refine ⟨fun t ht => (h0 t ht).congr (ae_of_all _ (eG t ht)), (integrableOn_congr_fun e measurableSet_Ici).1 h1, ?_⟩
  have e3 := setIntegral_congr_fun (μ := volume) measurableSet_Ici e
  have e1 : Var[fun p : TorusField N × TorusField N => F p.1; torusObsPairLaw N ε g lam (r / 2) ⊤ 0] = Var[F; torusCutLawTop N ε g lam ⊤ 0] := by
    rw [← map_fst_pairLaw_top (r / 2), variance_map hF.aemeasurable measurable_fst.aemeasurable]
    rfl
  have e2 (k : TorusField N) : Var[fun p : TorusField N × TorusField N => F p.1; torusObsPairLaw N ε g lam (r / 2) (.ofReal r) k] = cov[F, F; torusCutLaw N ε g lam r k] := by
    rw [← Poincare.map_fst_pairLaw (r / 2) hr k, covariance_self hF.aemeasurable, variance_map hF.aemeasurable measurable_fst.aemeasurable]
    rfl
  exact e1.symm.trans (h2.trans (congrArg₂ (· + ·) (integral_congr_ae (ae_of_all _ e2)) e3))

end Phi44Eps.Proofs.SpecificHeat
