module

public import Phi44Eps.Statements.S15.VariationalStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.ScaleCalculus.Derivative
import Phi44Eps.Proofs.S9.Tangent.Response
import Phi44Eps.Proofs.S15.Poincare.Gradient
import Phi44Eps.Proofs.S15.Poincare.Mixture
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Variance.Mixture
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# The variance along the lengths

Paper `paper/phi44eps.tex`, lines 5869–5886. The target is `varianceAlongScales`. Let `V(t) = 𝔼_{r,h}[var_{t,h_t}(F)]`, `s ≤ t ≤ r`. The law `E_{r,h}` is the mixture of the laws `E_{t,k}` over the law of `k = h_t`, so
`V(t) = 𝔼_{r,h}[F²] - 𝔼_{r,h}[f_t(h_t)²]`. For bounded continuous `F` the calculus along the scales gives `V'(t) = (α d_t/t) 𝔼[|K_t^{1/2} ∂f_t(h_t)|²] ≤ -χ_r (∂_t d_t) V(t)`, so `e^{χ_r d_t} V(t)` decreases
(`variance_le_of_bounded`). Both sides of the inequality are continuous quadratic forms on `L²(E_{r,h})`, and the bounded continuous functions are dense there.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace Phi44Eps.Proofs

namespace Poincare

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

/-- `t ∂_t d_t = -α d_t`. -/
private theorem hasDerivAt_cutMass (ε : ℝ) {t : ℝ} (ht : 0 < t) : HasDerivAt (cutMass ε) (-Scale.rate ε t) t := by
  refine ((Real.hasDerivAt_rpow_const (p := -alphaExp ε) (Or.inl ht.ne')).div_const (Real.Gamma (1 - alphaExp ε / 2))).congr_deriv ?_
  rw [Scale.rate, cutMass, Real.rpow_sub_one ht.ne']
  ring

theorem cutMass_pos (hε1 : ε ≤ 1 / 5) {t : ℝ} (ht : 0 < t) : 0 < cutMass ε t :=
  div_pos (Real.rpow_pos_of_pos ht _) (Real.Gamma_pos_of_pos (by rw [alphaExp]; linarith only [hε1]))

private theorem deriv_deriv_sq (x : ℝ) : deriv (deriv fun x : ℝ => x ^ 2) x = 2 := by
  have h : deriv (fun x : ℝ => x ^ 2) = fun x => 2 * x := by
    funext x
    simp
  rw [h]
  simp

private theorem cont_sq {Y : Type*} [TopologicalSpace Y] {f : ℝ → Y → ℝ} {S : Set (ℝ × Y)} (h : ContinuousOn (Function.uncurry f) S) :
    ContinuousOn (Function.uncurry fun t k => f t k ^ 2) S := fun p hp => (h p hp).pow 2

/-- The inequality for bounded continuous functions. -/
private theorem variance_le_of_bounded (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) (h : TorusField N) (F : TorusField N →ᵇ ℝ) :
    Var[F; torusCutLaw N ε g lam r h] ≤ Real.exp ((∑ x, twoPoint (torusCutLaw N ε g lam r 0) x) * cutMass ε s) * meanCondCov N ε g lam s (.ofReal r) h F F := by
  have hε1 : ε < 1 := by linarith [hε.2]
  have hr := hs.trans_le hsr
  have hFm : Measurable F := F.continuous.measurable
  have hP (t : ℝ) (k : TorusField N) : IsProbabilityMeasure (torusCutLaw N ε g lam t k) := isProbabilityMeasure_ferroLaw hg.1 _ _ _
  have hFL (t : ℝ) (k : TorusField N) : MemLp F 2 (torusCutLaw N ε g lam t k) := MemLp.of_bound F.continuous.aestronglyMeasurable ‖F‖ (.of_forall F.norm_coe_le_norm)
  set χ := ∑ x, twoPoint (torusCutLaw N ε g lam r 0) x with hχ
  have hχ0 : 0 ≤ χ := Finset.sum_nonneg fun x _ => SourceTangent.twoPoint_nonneg hε.1 hε.2 hg hr x
  set V : ℝ → ℝ := fun t => meanCondCov N ε g lam t (.ofReal r) h F F with hV
  let f := scaleMean N ε g lam (s / 2) fun p => F p.1
  let D := scaleGradientSq N ε g lam (s / 2) fun p => F p.1
  let y : ℝ → ℝ := fun t => ∫ k, f t k ^ 2 ∂torusObsLaw N ε g lam t (.ofReal r) h
  have hs2 : 0 < s / 2 := by positivity
  have hs3 : s / 2 < s := by linarith
  have hG : Scale.Good fun p : TorusField N × TorusField N => F p.1 := Scale.good_of_expGrowth (hFm.comp measurable_fst) (C := ‖F‖) fun p =>
    (F.norm_coe_le_norm p.1).trans (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity)))
  obtain ⟨⟨cf, sf⟩, cD, sD⟩ := Scale.scale_data (N := N) (lam := lam) hε.1 hε1 hg.1 hs2 hs3 hsr hG
  have hy := Scale.continuousOn_obsMean (lam := lam) hε.1 hε1 hg.1 hs hsr le_rfl h (v := fun t k => f t k ^ 2) (cont_sq cf) (sf.pow 2)
  have hD := (Scale.continuousOn_obsMean (lam := lam) hε.1 hε1 hg.1 hs hsr le_rfl h (v := D) cD sD).1
  -- `V(t)` is a constant minus the second moment of the conditional mean
  have hVy (t : ℝ) (ht : t ∈ Icc s r) : V t = Var[F; torusCutLaw N ε g lam r h] + (∫ φ, F φ ∂torusCutLaw N ε g lam r h) ^ 2 - y t := by
    have ht0 := hs.trans_le ht.1
    have hPo := ObsLaws.isProbabilityMeasure_obsLaw (N := N) (ε := ε) (lam := lam) hg.1 t (.ofReal r) h
    have e : f t = fun k => ∫ φ, F φ ∂torusCutLaw N ε g lam t k := funext fun k => scaleMean_fst (s / 2) ht0 hFm k
    obtain ⟨-, -, -, h1, h2, h3⟩ := condMean_facts (lam := lam) hε.1 hε.2 hg.1 ht0 ht.2 h hFm (hFL r h)
    rw [← e] at h1 h3
    have h4 : ∫ k, f t k ∂torusObsLaw N ε g lam t (.ofReal r) h = ∫ φ, F φ ∂torusCutLaw N ε g lam r h := by
      rw [e]
      exact h2
    rw [variance_eq_sub h1, h4] at h3
    simp only [Pi.pow_apply] at h3
    simp only [hV, y]
    linarith only [h3]
  have hVc : ContinuousOn V (Icc s r) := (continuousOn_const.sub hy.2).congr hVy
  have hVd (t : ℝ) (ht : t ∈ Ioo s r) : HasDerivAt V (Scale.rate ε t * ∫ k, D t k ∂torusObsLaw N ε g lam t (.ofReal r) h) t := by
    have h1 := Scale.hasDerivAt_functional (Ψ := fun x : ℝ => x ^ 2) hε.1 hε1 hg.1 lam h hs2 hs3 (R := .ofReal r) le_rfl hG (by fun_prop)
      ⟨2, 0, fun x => by rw [deriv_deriv_sq]; simp⟩ ht
    simp only [deriv_deriv_sq] at h1
    rw [integral_const_mul] at h1
    refine ((h1.const_sub (Var[F; torusCutLaw N ε g lam r h] + (∫ φ, F φ ∂torusCutLaw N ε g lam r h) ^ 2)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t ht using hVy t ⟨ht.1.le, ht.2.le⟩
    · simp only [D]
      ring
  -- the differential inequality
  have hle (t : ℝ) (ht : t ∈ Ioo s r) : ∫ k, D t k ∂torusObsLaw N ε g lam t (.ofReal r) h ≤ χ * V t := by
    obtain ⟨-, h1, h2, -⟩ := condMean_facts (lam := lam) hε.1 hε.2 hg.1 (hs.trans ht.1) ht.2.le h hFm (hFL r h)
    simp only [hV]
    rw [h2, ← integral_const_mul]
    exact integral_mono (hD t ⟨ht.1.le, ht.2.le⟩).1 (h1.const_mul χ) fun k => scaleGradientSq_le hε hg (s / 2) (hs.trans ht.1) ht.2.le F.continuous F.norm_coe_le_norm k
  have hdW (t : ℝ) (ht : t ∈ Ioo s r) : HasDerivAt (fun t => Real.exp (χ * cutMass ε t) * V t)
      (Real.exp (χ * cutMass ε t) * (Scale.rate ε t * (∫ k, D t k ∂torusObsLaw N ε g lam t (.ofReal r) h - χ * V t))) t :=
    ((((hasDerivAt_cutMass ε (hs.trans ht.1)).const_mul χ).exp).mul (hVd t ht)).congr_deriv (by ring)
  have hanti : AntitoneOn (fun t => Real.exp (χ * cutMass ε t) * V t) (Icc s r) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s r) ?_ (fun t ht => ?_) fun t ht => ?_
    · have h1 : ContinuousOn (cutMass ε) (Icc s r) := fun t ht => (hasDerivAt_cutMass ε (hs.trans_le ht.1)).continuousAt.continuousWithinAt
      exact ((continuousOn_const.mul h1).rexp).mul hVc
    · rw [interior_Icc] at ht
      exact (hdW t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hdW t ht).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (mul_nonpos_of_nonneg_of_nonpos (Scale.rate_pos hε.1 hε1 (hs.trans ht.1)).le (sub_nonpos.2 (hle t ht)))
  have h1 := hanti (left_mem_Icc.2 hsr) (right_mem_Icc.2 hsr) hsr
  have h2 : V r = Var[F; torusCutLaw N ε g lam r h] := by
    simp only [hV, meanCondCov]
    rw [ObsLaws.obsLaw_self hg.1 hr, integral_dirac, covariance_self hFm.aemeasurable]
  simp only [h2] at h1
  refine le_trans ?_ h1
  exact le_mul_of_one_le_left (variance_nonneg _ _) (Real.one_le_exp (mul_nonneg hχ0 (cutMass_pos hε.2 hr).le))

end Poincare

open Poincare

/-- **The variance along the lengths** (`Phi44Eps.VarianceAlongScales.Stmt`; paper, lines 5869–5886). -/
theorem varianceAlongScales : Phi44Eps.VarianceAlongScales.Stmt := by
  intro ε hε g lam n _ s r h hg hs hsr χ F hF hL
  have hε' : ε ∈ Icc (0 : ℝ) (1 / 5) := ⟨hε.1.le, hε.2⟩
  have hP (t : ℝ) (k : TorusField n) : IsProbabilityMeasure (torusCutLaw n ε g lam t k) := isProbabilityMeasure_ferroLaw hg.1 _ _ _
  set μ := torusCutLaw n ε g lam r h with hμ
  set A := Real.exp (χ * cutMass ε s) with hA
  have hA0 : 0 < A := Real.exp_pos _
  set M : (TorusField n → ℝ) → ℝ := fun G => meanCondCov n ε g lam s (.ofReal r) h G G with hM
  -- the mean of the conditional variance is at most the variance
  have hMle {G : TorusField n → ℝ} (hG : Measurable G) (hGL : MemLp G 2 μ) : M G ≤ Var[G; μ] := by
    have h1 := (condMean_facts (lam := lam) hε'.1 hε'.2 hg.1 hs hsr h hG hGL).2.2.2.2.2
    rw [h1]
    exact le_add_of_nonneg_right (variance_nonneg _ _)
  have key (δ : ℝ) (hδ : δ ∈ Ioo (0 : ℝ) 1) : Var[F; μ] ≤ (1 + δ) * (A * ((1 + δ) * M F + (δ ^ 2 + δ))) + (δ ^ 2 + δ) := by
    have hδ0 := hδ.1
    obtain ⟨G, hG, hGL⟩ := hL.exists_boundedContinuous_eLpNorm_sub_le (by simp) (ε := .ofReal δ) (ENNReal.ofReal_pos.2 hδ0).ne'
    have hGm : Measurable G := G.continuous.measurable
    have hd := hL.sub hGL
    have hv : Var[F - ⇑G; μ] ≤ δ ^ 2 := by
      refine (variance_le_expectation_sq hd.aestronglyMeasurable).trans ?_
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hG
      rw [ENNReal.toReal_ofReal hδ0.le] at h2
      have h4 : 0 ≤ ∫ p, ((F - ⇑G) ^ 2) p ∂μ := integral_nonneg fun _ => sq_nonneg _
      have h3 : ∫ p, ((F - ⇑G) ^ 2) p ∂μ = (eLpNorm (F - ⇑G) 2 μ).toReal ^ 2 := by
        have h5 : ∫ p, ‖(F - ⇑G) p‖ ^ (2 : ℝ≥0∞).toReal ∂μ = ∫ p, ((F - ⇑G) ^ 2) p ∂μ := integral_congr_ae (.of_forall fun p => by simp)
        rw [hd.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, h5, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul h4]
        norm_num
      rw [h3]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg h2 2
    have hc : (1 + δ⁻¹) * δ ^ 2 = δ ^ 2 + δ := by
      field_simp
    have hc0 : 0 ≤ 1 + δ⁻¹ := by positivity
    have h1 := (abs_le.1 (ObsVariance.abs_variance_sub_le hL hGL hδ0)).2
    have h2 := variance_le_of_bounded hε' hg hs hsr h G
    -- the same inequality for the conditional variances
    have h3 : M G ≤ (1 + δ) * M F + (1 + δ⁻¹) * M (F - ⇑G) := by
      obtain ⟨hae, iF, eF, -⟩ := condMean_facts (lam := lam) hε'.1 hε'.2 hg.1 hs hsr h hF hL
      obtain ⟨-, iG, eG, -⟩ := condMean_facts (lam := lam) hε'.1 hε'.2 hg.1 hs hsr h hGm hGL
      obtain ⟨-, iD, eD, -⟩ := condMean_facts (lam := lam) hε'.1 hε'.2 hg.1 hs hsr h (hF.sub hGm) hd
      change meanCondCov n ε g lam s (.ofReal r) h G G ≤ (1 + δ) * meanCondCov n ε g lam s (.ofReal r) h F F + (1 + δ⁻¹) * meanCondCov n ε g lam s (.ofReal r) h (F - ⇑G) (F - ⇑G)
      rw [eF, eG, eD, ← integral_const_mul, ← integral_const_mul, ← integral_add (iF.const_mul _) (iD.const_mul _)]
      refine integral_mono_ae iG ((iF.const_mul _).add (iD.const_mul _)) ?_
      filter_upwards [hae] with k hk
      have hGk : MemLp G 2 (torusCutLaw n ε g lam s k) := MemLp.of_bound G.continuous.aestronglyMeasurable ‖G‖ (.of_forall G.norm_coe_le_norm)
      have h4 := (abs_le.1 (ObsVariance.abs_variance_sub_le hGk hk hδ0)).2
      rw [← neg_sub F ⇑G, variance_neg] at h4
      linarith
    have h4 : (1 + δ⁻¹) * M (F - ⇑G) ≤ δ ^ 2 + δ := (mul_le_mul_of_nonneg_left ((hMle (hF.sub hGm) hd).trans hv) hc0).trans_eq hc
    have h5 : (1 + δ⁻¹) * Var[F - ⇑G; μ] ≤ δ ^ 2 + δ := (mul_le_mul_of_nonneg_left hv hc0).trans_eq hc
    have h6 : Var[G; μ] ≤ A * ((1 + δ) * M F + (δ ^ 2 + δ)) := h2.trans (mul_le_mul_of_nonneg_left (by linarith) hA0.le)
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 1 + δ)
    linarith
  have hlim : Filter.Tendsto (fun δ : ℝ => (1 + δ) * (A * ((1 + δ) * M F + (δ ^ 2 + δ))) + (δ ^ 2 + δ)) (𝓝[>] 0) (𝓝 (A * M F)) := by
    have h1 : Continuous fun δ : ℝ => (1 + δ) * (A * ((1 + δ) * M F + (δ ^ 2 + δ))) + (δ ^ 2 + δ) := by fun_prop
    have h2 := h1.tendsto 0
    simp only [add_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with δ hδ using key δ hδ

end Phi44Eps.Proofs
