module

public import Phi44Eps.Statements.S15.VariationalStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.FormDomain.Basic
import Phi44Eps.Proofs.S9.Tangent.Response
import Phi44Eps.Proofs.S15.Poincare.Convex
import Phi44Eps.Proofs.S15.Poincare.Mixture
import Phi44Eps.Proofs.S15.Poincare.Scales
import Phi44Eps.Proofs.S16.Variance.Mixture

/-!
# The Poincaré inequality at an arbitrary source: Lemma 15.9

Paper `paper/phi44eps.tex`, `l.vol.poincare` (line 5851), proof lines 5858–5888. The target is `poincareAtSource`. Let `s` be the length with `d_s = 1 + |λ|`. For `r ≤ s` the energy is convex and the inequality of Brascamp and Lieb gives the
claim. For `r > s` the variance along the lengths gives `var_{r,h}(F) ≤ e^{χ_r d_s} 𝔼_{r,h}[var_{s,h_s}(F)]`, and the first case at the length `s` bounds the conditional variance. Both steps are for test functions; the form
domain is their closure.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace Poincare

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

/-- There is a length `s` with `d_s = c`, and `s < r` if `d_r < c`. -/
private theorem exists_length (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) {c r : ℝ} (hr : 0 < r) (hc : cutMass ε r < c) : ∃ s, 0 < s ∧ s ≤ r ∧ cutMass ε s = c := by
  have hα : 0 < alphaExp ε := by rw [alphaExp]; linarith
  have hG : 0 < Real.Gamma (1 - alphaExp ε / 2) := Real.Gamma_pos_of_pos (by rw [alphaExp]; linarith)
  have hc0 : 0 < c := (cutMass_pos hε1 hr).trans hc
  have hx : 0 < c * Real.Gamma (1 - alphaExp ε / 2) := mul_pos hc0 hG
  have hs : 0 < (c * Real.Gamma (1 - alphaExp ε / 2)) ^ (-alphaExp ε)⁻¹ := Real.rpow_pos_of_pos hx _
  have e : cutMass ε ((c * Real.Gamma (1 - alphaExp ε / 2)) ^ (-alphaExp ε)⁻¹) = c := by
    rw [cutMass, ← Real.rpow_mul hx.le, inv_mul_cancel₀ (neg_ne_zero.2 hα.ne'), Real.rpow_one, mul_div_cancel_right₀ _ hG.ne']
  refine ⟨_, hs, ?_, e⟩
  by_contra hn
  have h1 := div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hr (not_le.1 hn).le (neg_nonpos.2 hα.le)) hG.le
  exact absurd (e.symm.le.trans h1) (not_le.2 hc)

/-- The energy of a test function is integrable, and it is `∫ |∂F|²`. -/
private theorem energy_eq {X : Type} [Fintype X] [DecidableEq X] {μ : Measure (X → ℝ)} [IsFiniteMeasure μ] (F : SpinTestFunction X) :
    Integrable (fun φ => ‖FormDomain.gradE F.1 φ‖ ^ 2) μ ∧ dirichletEnergy 1 μ F.1 = ∫ φ, ‖FormDomain.gradE F.1 φ‖ ^ 2 ∂μ := by
  obtain ⟨-, h, -⟩ := FormDomain.hasFormGradient_testFunction (μ := μ) F
  refine ⟨(memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h, integral_congr_ae (ae_of_all _ fun φ => ?_)⟩
  simp only [Matrix.one_mulVec, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, FormDomain.gradE]

/-- The inequality for test functions. -/
private theorem poincare_test (hε : ε ∈ Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hg' : g < ⊤) {r : ℝ} (hr : 0 < r) (h : TorusField N) (F : SpinTestFunction (TorusSite N)) :
    Var[F.1; torusCutLaw N ε g lam r h] ≤
      Real.exp ((∑ x, twoPoint (torusCutLaw N ε g lam r 0) x) * (1 + |lam|)) * ∫ φ, ‖FormDomain.gradE F.1 φ‖ ^ 2 ∂torusCutLaw N ε g lam r h := by
  have hε' : ε ∈ Icc (0 : ℝ) (1 / 5) := ⟨hε.1.le, hε.2⟩
  have hp : IsFerroParam g (-lam) := ⟨hg, fun h => absurd h hg'.ne⟩
  have hP (t : ℝ) (k : TorusField N) : IsProbabilityMeasure (torusCutLaw N ε g lam t k) := isProbabilityMeasure_ferroLaw hg _ _ _
  -- the convex case
  have hconv (t : ℝ) (ht : 0 < t) (hd : 1 + |lam| ≤ cutMass ε t) (k : TorusField N) :
      Var[F.1; torusCutLaw N ε g lam t k] ≤ ∫ φ, ‖FormDomain.gradE F.1 φ‖ ^ 2 ∂torusCutLaw N ε g lam t k :=
    (brascampLiebPoincare (TorusSite N) g (-lam) _ k hg hg' (posSemidef_torusMatrix hε' ht hd) F).trans_eq (energy_eq F).2
  have hE : 0 ≤ ∫ φ, ‖FormDomain.gradE F.1 φ‖ ^ 2 ∂torusCutLaw N ε g lam r h := integral_nonneg fun _ => sq_nonneg _
  have hχ : 0 ≤ ∑ x, twoPoint (torusCutLaw N ε g lam r 0) x := Finset.sum_nonneg fun x _ => SourceTangent.twoPoint_nonneg hε'.1 hε'.2 hp hr x
  rcases le_or_gt (1 + |lam|) (cutMass ε r) with hd | hd
  · exact (hconv r hr hd h).trans (le_mul_of_one_le_left hE (Real.one_le_exp (mul_nonneg hχ (by positivity))))
  obtain ⟨s, hs, hsr, e⟩ := exists_length hε'.1 hε'.2 hr hd
  have hFm : Measurable F.1 := F.2.1.continuous.measurable
  have hFL : MemLp F.1 2 (torusCutLaw N ε g lam r h) := F.2.1.continuous.memLp_of_hasCompactSupport F.2.2
  have h1 := varianceAlongScales ε hε g lam N s r h hp hs hsr F.1 hFm hFL
  obtain ⟨-, i1, e1, -⟩ := condMean_facts (lam := lam) hε'.1 hε'.2 hg hs hsr h hFm hFL
  obtain ⟨i2, e2⟩ := integral_condMean (lam := lam) hε'.1 hε'.2 hg hs hsr h (energy_eq F).1
  rw [e] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [e1, ← e2]
  exact integral_mono i1 i2 fun k => hconv s hs e.ge k

/-- The mean of the square is the square of the norm in `L²`. -/
private theorem integral_sq_eq {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] {f : α → E} (hf : MemLp f 2 μ) :
    ∫ a, ‖f a‖ ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  have h4 : 0 ≤ ∫ a, ‖f a‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h5 : ∫ a, ‖f a‖ ^ (2 : ℝ≥0∞).toReal ∂μ = ∫ a, ‖f a‖ ^ 2 ∂μ := integral_congr_ae (.of_forall fun a => by simp)
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, h5, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul h4]
  norm_num

/-- The mean of the square is continuous in `L²`. -/
private theorem tendsto_integral_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] {f : ℕ → α → E} {f' : α → E} (hf : ∀ n, MemLp (f n) 2 μ) (hf' : MemLp f' 2 μ)
    (h : Tendsto (fun n => eLpNorm (f n - f') 2 μ) atTop (𝓝 0)) : Tendsto (fun n => ∫ a, ‖f n a‖ ^ 2 ∂μ) atTop (𝓝 (∫ a, ‖f' a‖ ^ 2 ∂μ)) := by
  have h1 := ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf f' hf').2 h).norm
  simp only [Lp.norm_toLp] at h1
  simp only [integral_sq_eq hf', integral_sq_eq (hf _)]
  exact h1.pow 2

end Poincare

open Poincare

/-- **Lemma 15.9, Poincaré inequality at an arbitrary source** (`Phi44Eps.PoincareAtSource.Stmt`; paper, e.vol.poincare, line 5855). -/
theorem poincareAtSource : Phi44Eps.PoincareAtSource.Stmt := by
  intro ε hε g hg hg' lam n _ r h hr μ χ F V hFV
  have hP : IsProbabilityMeasure μ := isProbabilityMeasure_ferroLaw hg _ _ _
  obtain ⟨u, hu, hu'⟩ := (FormDomain.hasFormGradient_coe hFV).exists_seq
  have hF := Lp.memLp F
  have m1 (k : ℕ) : MemLp (u k).1 2 μ := (u k).2.1.continuous.memLp_of_hasCompactSupport (u k).2.2
  have m2 (k : ℕ) : MemLp (FormDomain.gradE (u k).1) 2 μ := by
    obtain ⟨-, h, -⟩ := FormDomain.hasFormGradient_testFunction (μ := μ) (u k)
    exact h
  have h1 := tendsto_integral_sq m2 (Lp.memLp V) hu'
  -- the variance of the difference tends to zero
  have h2 : Tendsto (fun k => Var[(u k).1 - ⇑F; μ]) atTop (𝓝 0) := by
    have h3 : Tendsto (fun k => (eLpNorm ((u k).1 - ⇑F) 2 μ).toReal ^ 2) atTop (𝓝 0) := by
      have h4 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hu).pow 2
      simpa using h4
    refine squeeze_zero (fun k => variance_nonneg _ _) (fun k => ?_) h3
    have hd := (m1 k).sub hF
    refine (variance_le_expectation_sq hd.aestronglyMeasurable).trans_eq ?_
    rw [← integral_sq_eq hd]
    exact integral_congr_ae (ae_of_all _ fun φ => by simp)
  have key (δ : ℝ) (hδ : 0 < δ) : Var[F; μ] ≤ (1 + δ) * (Real.exp (χ * (1 + |lam|)) * ∫ φ, ‖V φ‖ ^ 2 ∂μ) := by
    have h5 := ((h1.const_mul (Real.exp (χ * (1 + |lam|)))).const_mul (1 + δ)).add (h2.const_mul (1 + δ⁻¹))
    rw [mul_zero, add_zero] at h5
    refine ge_of_tendsto' h5 fun k => ?_
    have h6 := (abs_le.1 (ObsVariance.abs_variance_sub_le hF (m1 k) hδ)).2
    rw [← neg_sub (u k).1 (F : TorusField n → ℝ), variance_neg] at h6
    have h7 := mul_le_mul_of_nonneg_left (poincare_test (lam := lam) hε hg hg' hr h (u k)) (by positivity : 0 ≤ 1 + δ)
    linarith
  have hlim : Tendsto (fun δ : ℝ => (1 + δ) * (Real.exp (χ * (1 + |lam|)) * ∫ φ, ‖V φ‖ ^ 2 ∂μ)) (𝓝[>] 0) (𝓝 (Real.exp (χ * (1 + |lam|)) * ∫ φ, ‖V φ‖ ^ 2 ∂μ)) := by
    have h8 := (by fun_prop : Continuous fun δ : ℝ => (1 + δ) * (Real.exp (χ * (1 + |lam|)) * ∫ φ, ‖V φ‖ ^ 2 ∂μ)).tendsto 0
    rw [add_zero, one_mul] at h8
    exact h8.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with δ hδ using key δ hδ)

end Phi44Eps.Proofs
