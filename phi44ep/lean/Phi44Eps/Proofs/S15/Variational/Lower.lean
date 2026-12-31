module

public import Phi44Eps.Statements.S15.VariationalStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.S9.Chain.Main
import Phi44Eps.Proofs.S9.ChainExists.Existence
import Phi44Eps.Proofs.S15.Variational.Lipschitz

/-!
# The lower bound for the response

Paper `paper/phi44eps.tex`, e.vol.lower, line 5826. The target is `variationalFormulasLower`. The form `M(F,F') = 𝔼[cov(F,F' | h_r)]` is bilinear and positive semidefinite, and `M(F,F) ≤ 𝔼[F²]`. So for every test function `F`
`V = M(X_v, X_v - F) + M(X_v, F) ≤ V^{1/2} 𝔼[(X_v - F)²]^{1/2} + (κS)^{1/2} (κ⁻¹ 𝔼[|∂F|²])^{1/2}`,
and the Cauchy–Schwarz inequality gives the claim.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Matrix

namespace Phi44Eps.Proofs

namespace Variational

/-- `(p + q)² ≤ (A + B)(a + b)` if `p² ≤ A a` and `q² ≤ B b`. -/
private theorem sq_add_le {p q A B a b : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : p ^ 2 ≤ A * a) (hq : q ^ 2 ≤ B * b) : (p + q) ^ 2 ≤ (A + B) * (a + b) := by
  have h1 : (2 * (p * q)) ^ 2 ≤ (A * b + B * a) ^ 2 := by
    have h2 := mul_le_mul hp hq (sq_nonneg q) (mul_nonneg hA ha)
    linarith only [h2, sq_nonneg (A * b - B * a)]
  have h3 := abs_le_of_sq_le_sq' h1 (add_nonneg (mul_nonneg hA hb) (mul_nonneg hB ha))
  linarith only [h3.2, hp, hq]

section Chain

variable {N : ℕ} [NeZero N] {ε lam r : ℝ} {g : ℝ≥0∞}

/-- The facts on the mean of the conditional covariance that the proof uses. -/
private theorem meanCondCov_facts (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hg' : g < ⊤) (hr : 0 < r) {F F' : TorusField N → ℝ} (hF : Measurable F) (hF' : Measurable F')
    (hL : MemLp F 2 (torusLaw N ε g lam 0 0)) (hL' : MemLp F' 2 (torusLaw N ε g lam 0 0)) :
    (∀ᵐ k ∂torusObsLaw N ε g lam r ⊤ 0, MemLp F 2 (torusCutLaw N ε g lam r k) ∧ MemLp F' 2 (torusCutLaw N ε g lam r k)) ∧
      Integrable (fun k => cov[F, F'; torusCutLaw N ε g lam r k]) (torusObsLaw N ε g lam r ⊤ 0) ∧
      meanCondCov N ε g lam r ⊤ 0 F F ≤ ∫ φ, F φ ^ 2 ∂torusLaw N ε g lam 0 0 := by
  have hb : IsChainBase (⊤ : ℝ≥0∞) (0 : TorusField N) := ⟨ENNReal.zero_lt_top, fun _ => rfl⟩
  have hp : IsFerroParam g (-lam) := ⟨hg, fun h => absurd h hg'.ne⟩
  have e : torusCutLawTop N ε g lam ⊤ 0 = torusLaw N ε g lam 0 0 := by simp only [torusCutLawTop, torusCutKernelTop, ite_true]
  obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 N ε g lam ⊤ 0 hε.1.le hε.2 hp hb
  have hr' : r ∈ chainLengths ⊤ := ⟨hr, le_top⟩
  rw [← e] at hL hL' ⊢
  have h1 := meanConditionalCovariance N ε g lam ⊤ 0 hε.1.le hε.2 hp hb Ω P φ H hch r hr' F F' hF hF' hL hL'
  have h2 := meanConditionalCovariance N ε g lam ⊤ 0 hε.1.le hε.2 hp hb Ω P φ H hch r hr' F F hF hF hL hL
  refine ⟨h1.1, h1.2.1, ?_⟩
  rw [h2.2.2.2, ← hch.field_law, integral_map hch.measurable_field.aemeasurable (hF.pow_const 2).aestronglyMeasurable]
  simp only [← pow_two]
  exact sub_le_self _ (integral_nonneg fun ω => sq_nonneg _)

/-- The inequality of Cauchy and Schwarz for `𝔼[cov(·,· | h_r)]`, and additivity. -/
private theorem meanCondCov_split (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hg' : g < ⊤) (hr : 0 < r) {F G : TorusField N → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hL : MemLp F 2 (torusLaw N ε g lam 0 0)) (hL' : MemLp G 2 (torusLaw N ε g lam 0 0)) :
    meanCondCov N ε g lam r ⊤ 0 F F = meanCondCov N ε g lam r ⊤ 0 F (F - G) + meanCondCov N ε g lam r ⊤ 0 F G ∧
      meanCondCov N ε g lam r ⊤ 0 F G ^ 2 ≤ meanCondCov N ε g lam r ⊤ 0 F F * meanCondCov N ε g lam r ⊤ 0 G G := by
  have hprob (k : TorusField N) : IsProbabilityMeasure (torusCutLaw N ε g lam r k) := isProbabilityMeasure_ferroLaw hg _ _ _
  obtain ⟨hm, hFG, -⟩ := meanCondCov_facts (N := N) (lam := lam) hε hg hg' hr hF hG hL hL'
  obtain ⟨-, hFF, -⟩ := meanCondCov_facts (N := N) (lam := lam) hε hg hg' hr hF hF hL hL
  obtain ⟨-, hGG, -⟩ := meanCondCov_facts (N := N) (lam := lam) hε hg hg' hr hG hG hL' hL'
  constructor
  · have h1 : meanCondCov N ε g lam r ⊤ 0 F (F - G) = meanCondCov N ε g lam r ⊤ 0 F F - meanCondCov N ε g lam r ⊤ 0 F G := by
      simp only [meanCondCov]
      rw [← integral_sub hFF hFG]
      refine integral_congr_ae ?_
      filter_upwards [hm] with k hk
      exact covariance_sub_right hk.1 hk.1 hk.2
    rw [h1, sub_add_cancel]
  · have h1 (t : ℝ) : 0 ≤ meanCondCov N ε g lam r ⊤ 0 F F * (t * t) + 2 * meanCondCov N ε g lam r ⊤ 0 F G * t + meanCondCov N ε g lam r ⊤ 0 G G := by
      have h2 : meanCondCov N ε g lam r ⊤ 0 F F * (t * t) + 2 * meanCondCov N ε g lam r ⊤ 0 F G * t + meanCondCov N ε g lam r ⊤ 0 G G =
          ∫ k, Var[t • F + G; torusCutLaw N ε g lam r k] ∂torusObsLaw N ε g lam r ⊤ 0 := by
        have h4 : Integrable (fun k => cov[F, F; torusCutLaw N ε g lam r k] * (t * t) + 2 * cov[F, G; torusCutLaw N ε g lam r k] * t) (torusObsLaw N ε g lam r ⊤ 0) :=
          (hFF.mul_const _).add ((hFG.const_mul _).mul_const _)
        simp only [meanCondCov]
        rw [← integral_mul_const, ← integral_const_mul, ← integral_mul_const, ← integral_add (hFF.mul_const _) ((hFG.const_mul _).mul_const _),
          ← integral_add h4 hGG]
        refine integral_congr_ae ?_
        filter_upwards [hm] with k hk
        rw [variance_add (hk.1.const_smul t) hk.2, variance_smul, covariance_smul_left, covariance_self hk.1.aemeasurable, covariance_self hk.2.aemeasurable]
        ring
      rw [h2]
      exact integral_nonneg fun k => variance_nonneg _ _
    have h3 := discrim_le_zero h1
    rw [discrim] at h3
    linarith only [h3]

end Chain

end Variational

open Variational

/-- **Lemma 15.8, the lower bound** (`Phi44Eps.VariationalFormulas.partLower.Stmt`; paper, e.vol.lower, line 5826). -/
theorem variationalFormulasLower : Phi44Eps.VariationalFormulas.partLower.Stmt := by
  intro ε hε g hg hg' lam n _ κ r S v hκ hr hS V hV hF
  have hp : IsProbabilityMeasure (torusLaw n ε g lam 0 0) := isProbabilityMeasure_ferroLaw hg _ _ _
  have hX : MemLp (fieldPairing v) 2 (torusLaw n ε g lam 0 0) := memLp_pairing hg _ _ _ v
  have hXm : Measurable (fieldPairing v) := (continuous_pairing v).measurable
  rw [torusSpinResponse, diffusionResponse]
  refine le_ciInf fun F => ?_
  have hFc := F.2.1.continuous
  have hFL : MemLp F.1 2 (torusLaw n ε g lam 0 0) := hFc.memLp_of_hasCompactSupport F.2.2
  obtain ⟨h1, -⟩ := meanCondCov_split (r := r) hε hg hg' hr hXm hFc.measurable hX hFL
  obtain ⟨-, h2⟩ := meanCondCov_split (r := r) hε hg hg' hr hXm (hXm.sub hFc.measurable) hX (hX.sub hFL)
  obtain ⟨-, -, h3⟩ := meanCondCov_facts (r := r) hε hg hg' hr (hXm.sub hFc.measurable) hXm (hX.sub hFL) hX
  have hD : 0 ≤ dirichletEnergy 1 (torusLaw n ε g lam 0 0) F.1 := integral_nonneg fun φ => Finset.sum_nonneg fun x _ => sq_nonneg _
  have h4 : meanCondCov n ε g lam r ⊤ 0 (fieldPairing v) F.1 ^ 2 ≤ κ * S * (κ⁻¹ * dirichletEnergy 1 (torusLaw n ε g lam 0 0) F.1) := by
    refine (hF F).trans (le_of_eq ?_)
    field_simp
  have h5 := sq_add_le hV.le (mul_nonneg hκ.le hS) (integral_nonneg fun φ => sq_nonneg _) (mul_nonneg (inv_nonneg.2 hκ.le) hD) (h2.trans (mul_le_mul_of_nonneg_left h3 hV.le)) h4
  rw [← h1] at h5
  exact div_le_of_le_mul₀ (add_nonneg hV.le (mul_nonneg hκ.le hS)) (add_nonneg (integral_nonneg fun φ => sq_nonneg _) (mul_nonneg (inv_nonneg.2 hκ.le) hD)) (h5.trans_eq (mul_comm _ _))

end Phi44Eps.Proofs
