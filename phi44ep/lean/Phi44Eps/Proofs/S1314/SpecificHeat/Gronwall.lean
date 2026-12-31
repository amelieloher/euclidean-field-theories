module

public import Phi44Eps.Statements.S15.VariationalStatements
public import Phi44Eps.Statements.S16.Noise
public import Phi44Eps.Proofs.S1314.SpecificHeat.Literal
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Kernel.MeasurableIntegral
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S9.Chain.Bayes
import Phi44Eps.Proofs.S9.Tangent.Response
import Phi44Eps.Proofs.S15.Poincare.Gradient
import Phi44Eps.Proofs.S15.Poincare.Mixture
import Phi44Eps.Proofs.S15.Poincare.Scales
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Variance.Gradient
import Phi44Eps.Proofs.S16.Variance.Mixture

/-!
# The growth of the mean conditional variance beyond a length

Paper `paper/phi44eps.tex`, Proposition 14.5, Step 2 (lines 5346–5360), e.therm.gronwall: `I_n(R) ≤ n⁻³ var(B) ≤ e^{d_R χ} I_n(R)`, where `χ` is the susceptibility of the torus without cutoff. Between two finite lengths this is
`varianceAlongScales`; the length tends to infinity by `variance_literal`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Matrix

namespace Phi44Eps.Proofs.SpecificHeat

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

/-- The model with the observation at the length `s`. -/
private abbrev model' (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam s : ℝ) : ObsModel := ⟨ε, g, lam, N, s⟩

section Fix

variable (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) {F : TorusField N → ℝ} (hF : Measurable F) (hL : MemLp F 2 (torusCutLawTop N ε g lam ⊤ 0))
include hε hg hF hL

private theorem ae_memLp_cut {r : ℝ} (hr : 0 < r) : (∀ᵐ k ∂torusObsLaw N ε g lam r ⊤ 0, MemLp F 2 (torusCutLaw N ε g lam r k)) ∧
    Integrable (fun k => cov[F, F; torusCutLaw N ε g lam r k]) (torusObsLaw N ε g lam r ⊤ 0) := by
  have hM : (model' N ε g lam r).IsAdmissible := ⟨hε.1, hε.2, hg, hr⟩
  have hL' : MemLp (fun p : TorusField N × TorusField N => F p.1) 2 (torusObsPairLaw N ε g lam r ⊤ 0) := by
    rw [← map_fst_pairLaw_top r] at hL
    exact hL.comp_of_map measurable_fst.aemeasurable
  have h1 := ObsVariance.ae_memLp_fieldEtaLaw (M := model' N ε g lam r) (R := ⊤) (h := (0 : TorusField N)) (t := r) hM isChainBase_top le_rfl le_top hL'
  have h2 := (ObsVariance.variance_eq (M := model' N ε g lam r) (R := ⊤) (h := (0 : TorusField N)) (t := r) hM isChainBase_top le_rfl le_top hL').1
  refine ⟨?_, h2.congr (ae_of_all _ fun k => ?_)⟩
  · filter_upwards [h1] with k hk
    rw [← Poincare.map_fst_pairLaw r hr k]
    exact (memLp_map_measure_iff hF.aestronglyMeasurable measurable_fst.aemeasurable).2 hk
  · change Var[fun p : TorusField N × TorusField N => F p.1; torusObsPairLaw N ε g lam r (.ofReal r) k] = cov[F, F; torusCutLaw N ε g lam r k]
    rw [← Poincare.map_fst_pairLaw (ε := ε) (g := g) (lam := lam) r hr k, covariance_self hF.aemeasurable, variance_map hF.aemeasurable measurable_fst.aemeasurable]
    rfl

omit hε hL in
private theorem measurable_condVar (r : ℝ) : Measurable fun k => cov[F, F; torusCutLaw N ε g lam r k] := by
  have hK := Chain.isMarkovKernel_fieldKernel (N := N) ε hg.1 lam r
  have h1 : StronglyMeasurable fun k => ∫ φ, F φ ∂Chain.fieldKernel N ε g lam r k := hF.stronglyMeasurable.integral_kernel
  have h2 : StronglyMeasurable fun p : TorusField N × TorusField N => (F p.2 - ∫ φ, F φ ∂Chain.fieldKernel N ε g lam r p.1) * (F p.2 - ∫ φ, F φ ∂Chain.fieldKernel N ε g lam r p.1) := by
    have h3 := (hF.comp measurable_snd).stronglyMeasurable.sub (h1.comp_measurable (measurable_fst (α := TorusField N) (β := TorusField N)))
    exact h3.mul h3
  have h4 := (h2.integral_kernel_prod_right' (κ := Chain.fieldKernel N ε g lam r)).measurable
  simpa only [covariance, Chain.fieldKernel_apply] using h4

/-- The mean conditional variance at the length `r` is the mean over `h_{r'}` of that for the base `(r', h_{r'})`. -/
private theorem tower {r r' : ℝ} (hr : 0 < r) (hrr : r ≤ r') :
    Integrable (fun k => meanCondCov N ε g lam r (.ofReal r') k F F) (torusObsLaw N ε g lam r' ⊤ 0) ∧
      ∫ k, meanCondCov N ε g lam r (.ofReal r') k F F ∂torusObsLaw N ε g lam r' ⊤ 0 = meanCondCov N ε g lam r ⊤ 0 F F := by
  have hM : (model' N ε g lam r).IsAdmissible := ⟨hε.1, hε.2, hg, hr⟩
  obtain ⟨κ, hκ, hκk, e⟩ := ObsVariance.exists_fieldEtaKernel (M := model' N ε g lam r) hM (t := r') hrr
  have e1 := e ⊤ (0 : TorusField N) isChainBase_top le_top
  have hi := (ae_memLp_cut hε hg hF hL hr).2
  have hi' : Integrable (fun p : TorusField N × TorusField N => cov[F, F; torusCutLaw N ε g lam r p.2]) (torusObsPairLaw N ε g lam r ⊤ 0) := hi.comp_measurable measurable_snd
  have e2 : torusObsPairLaw N ε g lam r ⊤ 0 = κ ∘ₘ torusObsLaw N ε g lam r' ⊤ 0 := e1
  have e3 (R : ℝ≥0∞) (k : TorusField N) : ∫ p, cov[F, F; torusCutLaw N ε g lam r p.2] ∂torusObsPairLaw N ε g lam r R k = meanCondCov N ε g lam r R k F F :=
    (integral_map measurable_snd.aemeasurable (measurable_condVar hg hF r).aestronglyMeasurable).symm
  have e4 (k : TorusField N) : ∫ p, cov[F, F; torusCutLaw N ε g lam r p.2] ∂κ k = meanCondCov N ε g lam r (.ofReal r') k F F := by
    rw [hκk]
    exact e3 (.ofReal r') k
  rw [e2] at hi'
  have h1 := ObsVariance.integrable_mean hi'
  have h2 := ObsVariance.integral_mean hi'
  rw [← e2, e3] at h2
  simp only [e4] at h1 h2
  exact ⟨h1, h2⟩

omit hF hL in
/-- The susceptibility of the torus increases with the length. -/
private theorem chi_le_top {r : ℝ} (hr : 0 < r) : ∑ x, twoPoint (torusCutLaw N ε g lam r 0) x ≤ ∑ x, twoPoint (torusCutLawTop N ε g lam ⊤ 0) x := by
  have hI := (interactionIncreases ε hε lam).2.2 N
  have hr' := ENNReal.ofReal_pos.2 hr
  refine Finset.sum_le_sum fun x _ => ?_
  have h := (Phi44Eps.Proofs.nonnegativeField (TorusSite N) g (-lam) _ 0 hg (hI.1 (.ofReal r) hr') fun _ => le_rfl).2.2 (-lam) _ 0 (hI.1 ⊤ ENNReal.zero_lt_top) le_rfl
    (hI.2 (.ofReal r) ⊤ hr' le_top) (fun _ => le_rfl) 2 ![0, x]
  rw [spinMoment_pair, spinMoment_pair] at h
  rw [← ObsLaws.cutLawTop_ofReal hr]
  exact h

theorem meanCondCov_le (hε0 : 0 < ε) {r r' : ℝ} (hr : 0 < r) (hrr : r ≤ r') :
    meanCondCov N ε g lam r' ⊤ 0 F F ≤ Real.exp ((∑ x, twoPoint (torusCutLawTop N ε g lam ⊤ 0) x) * cutMass ε r) * meanCondCov N ε g lam r ⊤ 0 F F := by
  have hr' := hr.trans_le hrr
  obtain ⟨h1, h2⟩ := tower hε hg hF hL hr hrr
  obtain ⟨h3, h4⟩ := ae_memLp_cut hε hg hF hL hr'
  rw [← h2, ← integral_const_mul]
  refine integral_mono_ae h4 (h1.const_mul _) ?_
  filter_upwards [h3] with k hk
  have h5 := varianceAlongScales ε ⟨hε0, hε.2⟩ g lam N r r' k hg hr hrr F hF hk
  rw [← covariance_self hF.aemeasurable] at h5
  refine h5.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Poincare.meanCondCov_nonneg hF))
  exact mul_le_mul_of_nonneg_right (chi_le_top hε hg hr') (Poincare.cutMass_pos hε.2 hr).le

omit hε hg hF hL in
private theorem gradSqAt_nonneg (F : TorusField N → ℝ) (t : ℝ) (k : TorusField N) : 0 ≤ gradSqAt N ε g lam F t k := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **The variance beyond the length `r`** (e.therm.gronwall, line 5358), not yet divided by the volume. -/
theorem variance_top_le (hε0 : 0 < ε) {r : ℝ} (hr : 0 < r) : meanCondCov N ε g lam r ⊤ 0 F F ≤ Var[F; torusCutLawTop N ε g lam ⊤ 0] ∧
    Var[F; torusCutLawTop N ε g lam ⊤ 0] ≤ Real.exp ((∑ x, twoPoint (torusCutLawTop N ε g lam ⊤ 0) x) * cutMass ε r) * meanCondCov N ε g lam r ⊤ 0 F F := by
  set q : ℝ → ℝ := fun t => alphaExp ε * cutMass ε t / t * ∫ k, gradSqAt N ε g lam F t k ∂torusObsLaw N ε g lam t ⊤ 0 with hq
  have hq0 (t : ℝ) (ht : 0 < t) : 0 ≤ q t := by
    have hα : 0 ≤ alphaExp ε := by rw [alphaExp]; linarith
    exact mul_nonneg (div_nonneg (mul_nonneg hα (Poincare.cutMass_pos hε.2 ht).le) ht.le) (integral_nonneg fun k => gradSqAt_nonneg F t k)
  have H (t : ℝ) (ht : 0 < t) := (variance_literal hε hg hF hL ht).2
  refine ⟨?_, ?_⟩
  · rw [(H r hr).2]
    exact le_add_of_nonneg_right (setIntegral_nonneg measurableSet_Ici fun t ht => hq0 t (hr.trans_le ht))
  · have h1 : Tendsto (fun t => ∫ u in Ici t, q u) atTop (𝓝 0) := by
      have h2 := (intervalIntegral_tendsto_integral_Ioi r ((H r hr).1.mono_set Ioi_subset_Ici_self) tendsto_id).const_sub (∫ u in Ioi r, q u)
      rw [sub_self] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop r] with t ht
      have hi := (H r hr).1
      rw [integral_Ici_eq_integral_Ioi, id, intervalIntegral.integral_of_le ht, ← Ioc_union_Ioi_eq_Ioi ht,
        setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (hi.mono_set fun u hu => hu.1.le) (hi.mono_set fun u hu => ht.trans (le_of_lt hu))]
      ring
    rw [← add_zero (Real.exp _ * _)]
    refine le_of_tendsto_of_tendsto tendsto_const_nhds ((tendsto_const_nhds (x := Real.exp ((∑ x, twoPoint (torusCutLawTop N ε g lam ⊤ 0) x) * cutMass ε r) *
      meanCondCov N ε g lam r ⊤ 0 F F)).add h1) ?_
    filter_upwards [eventually_ge_atTop r] with t ht
    rw [(H t (hr.trans_le ht)).2]
    exact add_le_add_left (meanCondCov_le hε hg hF hL hε0 hr ht) _

end Fix

end Phi44Eps.Proofs.SpecificHeat
