module

public import Phi44Eps.Statements.S17.FastPart
import Phi44Eps.Proofs.S17.Sites.Near
import Phi44Eps.Proofs.S16.FirstMoment.Main
import Phi44Eps.Proofs.S16.SmoothGradient.Main
import Phi44Eps.Proofs.S16.Variance.Gradient
import Phi44Eps.Proofs.S16.MeanDerivative.ByParts
import Phi44Eps.Proofs.S16.MeanDerivative.Main
import Phi44Eps.Proofs.S16.Response.Tower
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.Order.Moments
import Phi44Eps.Proofs.S16.Size.Linear
import Phi44Eps.Proofs.S16.Response.Conditional

/-!
# Moments of the smoothed gradients used at the far sites

Paper lines 7286–7288. Conditional Cauchy–Schwarz converts the pointwise
variance estimate of line 6240 into a fourth-moment estimate. The first
moment bound of Lemma 16.11 applies to the two nonnegative gradients.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs

public theorem fourthNormSites {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) : eLpNorm f 4 μ = (∫⁻ q, ENNReal.ofReal (f q ^ 4) ∂μ) ^ (1 / 4 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf, ENNReal.toReal_ofNat]
  congr 1
  apply lintegral_congr
  intro q
  rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (abs_nonneg _), (show Even (4 : ℕ) by decide).pow_abs]

private theorem fourthGradientSites {M : ObsModel} (ha : M.IsAdmissible) {R s : ℝ}
    (hs : M.s₀ < s) (hsR : s ≤ R) (h : M.Fld) {A : ℝ} (hA : 0 ≤ A)
    {F : M.Fld → ℝ} (hF : Measurable F) (hF2 : MemLp F 2 (M.etaLaw (.ofReal R) h))
    (hbound : ∀ q, MemLp F 2 (M.etaLaw (.ofReal s) q) →
      ∀ x, (M.smooth s *ᵥ M.meanGrad (.ofReal s) F q) x ^ 2 ≤ A * Var[F; M.etaLaw (.ofReal s) q])
    (x : TorusSite M.N) {g : M.Fld → ℝ} (hg : Measurable g)
    (he : ∀ᵐ q ∂M.obsLaw s (.ofReal R) h, g q = (M.smooth s *ᵥ M.meanGrad (.ofReal s) F q) x) :
    eLpNorm g 4 (M.obsLaw s (.ofReal R) h) ≤ ENNReal.ofReal (√A) * eLpNorm F 4 (M.etaLaw (.ofReal R) h) := by
  have hR := ha.s₀_pos.trans (hs.trans_le hsR)
  have hb : IsChainBase (.ofReal R) h := ⟨ENNReal.ofReal_pos.2 hR, fun ht => absurd ht ENNReal.ofReal_ne_top⟩
  let μ := M.obsLaw s (.ofReal R) h
  let Q : M.Fld → ℝ≥0∞ := fun q => ∫⁻ η, ENNReal.ofReal (F η ^ 2) ∂M.etaLaw (.ofReal s) q
  have hmQ : Measurable Q := measurableObsIntegralSites ha ha.s₀_pos hs.le (hF.pow_const 2).ennreal_ofReal
  obtain ⟨κ, hκ, hκe, hmix⟩ := ObsResponse.exists_etaKernel ha hs.le
  have hmix := hmix (.ofReal R) h hb (ENNReal.ofReal_le_ofReal hsR)
  have hF2' : MemLp F 2 (κ ∘ₘ μ) := hmix ▸ hF2
  have h4 : ∫⁻ q, ENNReal.ofReal (g q ^ 4) ∂μ ≤ ENNReal.ofReal A ^ 2 * ∫⁻ η, ENNReal.ofReal (F η ^ 4) ∂M.etaLaw (.ofReal R) h := by
    have hp : ∀ᵐ q ∂μ, ENNReal.ofReal (g q ^ 4) ≤ ENNReal.ofReal A ^ 2 * ∫⁻ η, ENNReal.ofReal (F η ^ 4) ∂M.etaLaw (.ofReal s) q := by
      filter_upwards [he, ObsResponse.ae_memLp hF2'] with q hq hq2
      rw [hκe] at hq2
      have instFarCondProb : IsProbabilityMeasure (M.etaLaw (.ofReal s) q) := ObsForm.isProbabilityMeasure_etaLaw ha _ _
      have hvar : Var[F; M.etaLaw (.ofReal s) q] ≤ ∫ η, F η ^ 2 ∂M.etaLaw (.ofReal s) q := variance_le_expectation_sq hq2.aestronglyMeasurable
      have hsquare : ENNReal.ofReal (g q ^ 2) ≤ ENNReal.ofReal A * Q q := by
        change _ ≤ ENNReal.ofReal A * ∫⁻ η, ENNReal.ofReal (F η ^ 2) ∂M.etaLaw (.ofReal s) q
        rw [hq, ← ofReal_integral_eq_lintegral_ofReal hq2.integrable_sq (ae_of_all _ fun η => sq_nonneg (F η)), ← ENNReal.ofReal_mul hA]
        exact ENNReal.ofReal_le_ofReal ((hbound q hq2 x).trans (mul_le_mul_of_nonneg_left hvar hA))
      have hJ := conditionalSquareSites (M.etaLaw (.ofReal s) q) (hF.pow_const 2).ennreal_ofReal
      have hJ' : Q q ^ 2 ≤ ∫⁻ η, ENNReal.ofReal (F η ^ 4) ∂M.etaLaw (.ofReal s) q := by
        refine hJ.trans_eq (lintegral_congr fun η => ?_)
        rw [← ENNReal.ofReal_pow (sq_nonneg _), ← pow_mul]
      calc
        _ = ENNReal.ofReal (g q ^ 2) ^ 2 := by rw [← ENNReal.ofReal_pow (sq_nonneg _), ← pow_mul]
        _ ≤ (ENNReal.ofReal A * Q q) ^ 2 := pow_le_pow_left' hsquare 2
        _ ≤ _ := by rw [mul_pow]; exact mul_le_mul' le_rfl hJ'
    refine (lintegral_mono_ae hp).trans_eq ?_
    change (∫⁻ q, ENNReal.ofReal A ^ 2 * ∫⁻ η, ENNReal.ofReal (F η ^ 4) ∂M.obsLaw M.s₀ (.ofReal s) q ∂μ) = ENNReal.ofReal A ^ 2 * ∫⁻ η, ENNReal.ofReal (F η ^ 4) ∂M.obsLaw M.s₀ (.ofReal R) h
    rw [lintegral_const_mul _ (measurableObsIntegralSites ha ha.s₀_pos hs.le (hF.pow_const 4).ennreal_ofReal),
      obsIntegralTowerSites ha h ha.s₀_pos hs.le hsR (hF.pow_const 4).ennreal_ofReal]
  rw [fourthNormSites hg.aestronglyMeasurable, fourthNormSites hF.aestronglyMeasurable]
  refine (ENNReal.rpow_le_rpow h4 (by norm_num : 0 ≤ (1 / 4 : ℝ))).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast_mul]
  norm_num only [Nat.cast_ofNat, show (2 * (1 / 4) : ℝ) = 1 / 2 by norm_num]
  rw [ENNReal.ofReal_rpow_of_nonneg hA (by norm_num), ← Real.sqrt_eq_rpow]

private theorem smoothVarianceSites {M : ObsModel} (ha : M.IsAdmissible) {s : ℝ} (hs : M.s₀ < s)
    {A : ℝ} (hA : ∀ (q : M.Fld) (G : M.Fld × M.Fld → ℝ), MemLp G 2 (M.fieldEtaLaw (.ofReal s) q) →
      ∀ x, (M.smooth s *ᵥ M.meanGradPair (.ofReal s) G q) x ^ 2 ≤ A * Var[G; M.fieldEtaLaw (.ofReal s) q])
    (q : M.Fld) {F : M.Fld → ℝ} (hF : MemLp F 2 (M.etaLaw (.ofReal s) q)) (x : TorusSite M.N) :
    (M.smooth s *ᵥ M.meanGrad (.ofReal s) F q) x ^ 2 ≤ A * Var[F; M.etaLaw (.ofReal s) q] := by
  have hp := MeanDeriv.memLp_comp_snd hF
  have hv := hA q (fun p => F p.2) hp x
  rw [((meanDerivative M ha s q hs).2.1 F hF).2.2.1] at hv
  have e : Var[F; M.etaLaw (.ofReal s) q] = Var[fun p => F p.2; M.fieldEtaLaw (.ofReal s) q] :=
    variance_map hF.aemeasurable measurable_snd.aemeasurable
  rwa [← e] at hv

private theorem nonnegativeRepSites {M : ObsModel} {μ : Measure M.Fld} {f : M.Fld → M.Fld}
    (hi : ∀ x, Integrable (fun q => f q x) μ) (hn : ∀ᵐ q ∂μ, 0 ≤ f q) :
    ∃ g : M.Fld → M.Fld, Measurable g ∧ (∀ q, 0 ≤ g q) ∧ g =ᵐ[μ] f := by
  let g : M.Fld → M.Fld := fun q x => max 0 ((hi x).aestronglyMeasurable.mk (fun q => f q x) q)
  refine ⟨g, Measurable.of_eval fun x => measurable_const.max (hi x).aestronglyMeasurable.stronglyMeasurable_mk.measurable,
    fun q x => le_max_left _ _, ?_⟩
  have he : ∀ᵐ q ∂μ, ∀ x, f q x = (hi x).aestronglyMeasurable.mk (fun q => f q x) q := ae_all_iff.2 fun x => (hi x).aestronglyMeasurable.ae_eq_mk
  filter_upwards [he, hn] with q hq hqn
  funext x
  exact (congrArg (max 0) (hq x).symm).trans (max_eq_right (hqn x))

private theorem smoothSubSites {M : ObsModel} (ha : M.IsAdmissible) {s : ℝ} (hs : M.s₀ < s)
    {q : M.Fld} {F G : M.Fld → ℝ} (hF : MemLp F 2 (M.etaLaw (.ofReal s) q))
    (hG : MemLp G 2 (M.etaLaw (.ofReal s) q)) :
    M.smooth s *ᵥ M.meanGrad (.ofReal s) (F - G) q =
      M.smooth s *ᵥ M.meanGrad (.ofReal s) F q - M.smooth s *ᵥ M.meanGrad (.ofReal s) G q := by
  have he := ObsVariance.gradVec_sub ha hs (MeanDeriv.memLp_comp_snd hF) (MeanDeriv.memLp_comp_snd hG)
  change ObsVariance.gradVec M s (fun p => (F - G) p.2) q = _ at he
  unfold ObsVariance.gradVec at he
  rwa [((meanDerivative M ha s q hs).2.1 (F - G) (hF.sub hG)).2.2.1,
    ((meanDerivative M ha s q hs).2.1 F hF).2.2.1,
    ((meanDerivative M ha s q hs).2.1 G hG).2.2.1] at he

private theorem smoothConstSites {M : ObsModel} (ha : M.IsAdmissible) {s : ℝ} (hs : M.s₀ < s)
    (q : M.Fld) (d : ℝ) : M.smooth s *ᵥ M.meanGrad (.ofReal s) (fun _ => d) q = 0 := by
  have instFarConstProb := ObsForm.isProbabilityMeasure_etaLaw ha (.ofReal s) q
  rw [((meanDerivative M ha s q hs).2.1 (fun _ => d) (memLp_const d)).2.1]
  simp only [covariance_const_right, ← Pi.zero_def, Matrix.mulVec_zero]

private theorem firstRepSites {M : ObsModel} {μ : Measure M.Fld} {f g : M.Fld → M.Fld}
    (hi : ∀ x, Integrable (fun q => f q x) μ) (he : g =ᵐ[μ] f) (hn : ∀ q, 0 ≤ g q) (x : TorusSite M.N) :
    ∫⁻ q, ENNReal.ofReal (g q x) ∂μ = ENNReal.ofReal (∫ q, f q x ∂μ) := by
  have h : (fun q => g q x) =ᵐ[μ] (fun q => f q x) := he.fun_comp fun a => a x
  rw [← ofReal_integral_eq_lintegral_ofReal ((hi x).congr h.symm) (ae_of_all _ fun q => hn q x), integral_congr_ae h]

/-- The absolute fast gradient is bounded almost everywhere by a nonnegative function
with the first and fourth moments required by (e.junc.far). -/
public theorem farGradientMajorant {M : ObsModel} (ha : M.IsAdmissible) {R s : ℝ}
    (hs : M.s₀ < s) (hsR : s ≤ R) (h : M.Fld) (κ : ℝ) (hκ : 0 < κ)
    (b : M.Fld) {c D L B : ℝ} (hD : 0 < D) (hL : 0 < L) (hB : 0 < B)
    (ker : M.Fld) (hker : HasRange c R (D * R ^ M.α) ker)
    (hfirst : ∀ F : M.Fld → ℝ, F = M.obs b ∨ F = M.slow (.ofReal R) h κ b →
      let f : M.Fld → M.Fld := fun q => M.smooth s *ᵥ M.meanGrad (.ofReal s) F q
      (∀ᵐ q ∂M.obsLaw s (.ofReal R) h, 0 ≤ f q) ∧
      (∀ x, Integrable (fun q => f q x) (M.obsLaw s (.ofReal R) h)) ∧
      (∀ x, ∫ q, f q x ∂M.obsLaw s (.ofReal R) h ≤ (Matrix.circulant ker *ᵥ b) x))
    (hgrad : ∀ (q : M.Fld) (F : M.Fld × M.Fld → ℝ), MemLp F 2 (M.fieldEtaLaw (.ofReal s) q) →
      ∀ x, (M.smooth s *ᵥ M.meanGradPair (.ofReal s) F q) x ^ 2 ≤ L * s ^ (M.α - 3) * Var[F; M.fieldEtaLaw (.ofReal s) q])
    (hlin : eLpNorm (M.centred (.ofReal R) h b) 4 (M.etaLaw (.ofReal R) h) ≤ ENNReal.ofReal (B * R ^ (M.α / 2) * √(sqNorm b))) :
    ∃ (f : M.Fld → M.Fld) (ker' : M.Fld), Measurable f ∧ (∀ q, 0 ≤ f q) ∧
      HasRange c R ((2 * D + 2 * √L * B) * R ^ M.α) ker' ∧
      (∀ x, ∫⁻ q, ENNReal.ofReal (f q x) ∂M.obsLaw s (.ofReal R) h ≤ ENNReal.ofReal ((Matrix.circulant ker' *ᵥ b) x)) ∧
      (∀ x, eLpNorm (fun q => f q x) 4 (M.obsLaw s (.ofReal R) h) ≤ ENNReal.ofReal ((2 * D + 2 * √L * B) * s ^ (-((3 - M.α) / 2)) * R ^ (M.α / 2) * √(sqNorm b))) ∧
      (∀ᵐ q ∂M.obsLaw s (.ofReal R) h, ∀ x, |(M.smooth s *ᵥ M.meanGrad (.ofReal s) (M.fast (.ofReal R) h κ b) q) x| ≤ f q x) := by
  have hs0 : 0 < s := ha.s₀_pos.trans hs
  have hR0 := hs0.trans_le hsR
  have hb : M.IsBase (.ofReal R) h := MeanDeriv.isBase_ofReal ha (hs.trans_le hsR) h
  let X := M.obs b
  let U := M.slow (.ofReal R) h κ b
  let Z := M.centred (.ofReal R) h b
  let μ := M.obsLaw s (.ofReal R) h
  have instFarProb : IsProbabilityMeasure μ := ObsVariance.isProbabilityMeasure_obsLaw ha _ _ _
  have instFarEtaProb := ObsForm.isProbabilityMeasure_etaLaw ha (.ofReal R) h
  obtain ⟨hnX, hiX, hmX⟩ := hfirst X (Or.inl rfl)
  obtain ⟨hnU, hiU, hmU⟩ := hfirst U (Or.inr rfl)
  obtain ⟨gX, hgX, h0X, heX⟩ := nonnegativeRepSites hiX hnX
  obtain ⟨gU, hgU, h0U, heU⟩ := nonnegativeRepSites hiU hnU
  let f := gX + gU
  let ker' : M.Fld := fun x => 2 * ker x
  have hker' : HasRange c R ((2 * D + 2 * √L * B) * R ^ M.α) ker' := by
    refine ⟨fun x => mul_nonneg (by norm_num) (hker.1 x), ?_⟩
    calc
      _ = 2 * ∑ x, ker x * Real.exp (2 * c * torusNorm x / R) := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by dsimp [ker']; ring
      _ ≤ 2 * (D * R ^ M.α) := mul_le_mul_of_nonneg_left hker.2 (by norm_num)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.rpow_nonneg hR0.le _)
  have hfirst' (x : TorusSite M.N) : ∫⁻ q, ENNReal.ofReal (f q x) ∂μ ≤ ENNReal.ofReal ((Matrix.circulant ker' *ᵥ b) x) := by
    have hx : Measurable (fun q => gX q x) := (measurable_pi_apply x).comp hgX
    have hu : Measurable (fun q => gU q x) := (measurable_pi_apply x).comp hgU
    simp only [f, Pi.add_apply]
    simp_rw [ENNReal.ofReal_add (h0X _ _) (h0U _ _)]
    rw [lintegral_add_left hx.ennreal_ofReal, firstRepSites hiX heX h0X x, firstRepSites hiU heU h0U x]
    have hp : 0 ≤ ∫ q, (M.smooth s *ᵥ M.meanGrad (.ofReal s) X q) x ∂μ := integral_nonneg_of_ae (hnX.mono fun q hq => hq x)
    have hu' : 0 ≤ ∫ q, (M.smooth s *ᵥ M.meanGrad (.ofReal s) U q) x ∂μ := integral_nonneg_of_ae (hnU.mono fun q hq => hq x)
    rw [← ENNReal.ofReal_add hp hu']
    apply ENNReal.ofReal_le_ofReal
    have e : (Matrix.circulant ker' *ᵥ b) x = 2 * (Matrix.circulant ker *ᵥ b) x := by
      simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply, ker', mul_assoc, ← mul_sum]
    rw [e]
    linarith only [hmX x, hmU x]
  have hZ : Measurable Z := by unfold Z ObsModel.centred ObsModel.obs dotProduct; fun_prop
  have hU : Measurable U := (Lp.stronglyMeasurable (M.slowPair (.ofReal R) h κ b).fst).measurable
  have hX2 : MemLp X 2 (M.etaLaw (.ofReal R) h) := ObsForm.memLp_obs ha hb b
  have hZ2 : MemLp Z 2 (M.etaLaw (.ofReal R) h) := hX2.sub (memLp_const _)
  have hU2 : MemLp U 2 (M.etaLaw (.ofReal R) h) := Lp.memLp (M.slowPair (.ofReal R) h κ b).fst
  obtain ⟨Kern, hKern, hKe, hmix⟩ := ObsResponse.exists_etaKernel ha hs.le
  have hmix := hmix (.ofReal R) h hb.chain (ENNReal.ofReal_le_ofReal hsR)
  have hZ2' : MemLp Z 2 (Kern ∘ₘ μ) := hmix ▸ hZ2
  have hU2' : MemLp U 2 (Kern ∘ₘ μ) := hmix ▸ hU2
  have hXeq : ∀ᵐ q ∂μ, M.smooth s *ᵥ M.meanGrad (.ofReal s) Z q = M.smooth s *ᵥ M.meanGrad (.ofReal s) X q := by
    exact ae_of_all _ fun q => by
      have instFarXProb := ObsForm.isProbabilityMeasure_etaLaw ha (.ofReal s) q
      have hXq := ObsForm.memLp_obs ha (MeanDeriv.isBase_ofReal ha hs q) b
      change M.smooth s *ᵥ M.meanGrad (.ofReal s) (X - fun _ => ∫ η, X η ∂M.etaLaw (.ofReal R) h) q = _
      rw [smoothSubSites ha hs hXq (memLp_const _), smoothConstSites ha hs, sub_zero]
  have hmaj : ∀ᵐ q ∂μ, ∀ x, |(M.smooth s *ᵥ M.meanGrad (.ofReal s) (M.fast (.ofReal R) h κ b) q) x| ≤ f q x := by
    filter_upwards [ObsResponse.ae_memLp hZ2', ObsResponse.ae_memLp hU2', heX, heU, hXeq] with q hZq hUq eX eU eZ
    rw [hKe] at hZq hUq
    change ∀ x, |(M.smooth s *ᵥ M.meanGrad (.ofReal s) (Z - U) q) x| ≤ f q x
    rw [smoothSubSites ha hs hZq hUq, eZ, ← eX, ← eU]
    intro x
    change |gX q x - gU q x| ≤ gX q x + gU q x
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (h0X q x), abs_of_nonneg (h0U q x)])
  have hfour (x : TorusSite M.N) : eLpNorm (fun q => f q x) 4 μ ≤ ENNReal.ofReal ((2 * D + 2 * √L * B) * s ^ (-((3 - M.α) / 2)) * R ^ (M.α / 2) * √(sqNorm b)) := by
    have hx : Measurable (fun q => gX q x) := (measurable_pi_apply x).comp hgX
    have hu : Measurable (fun q => gU q x) := (measurable_pi_apply x).comp hgU
    have hA : 0 ≤ L * s ^ (M.α - 3) := by positivity
    have hbd (F : M.Fld → ℝ) (q : M.Fld) (hF : MemLp F 2 (M.etaLaw (.ofReal s) q)) (y : TorusSite M.N) := smoothVarianceSites ha hs hgrad q hF y
    have hgx := fourthGradientSites ha hs hsR h hA hZ hZ2 (hbd Z) x hx (by filter_upwards [heX, hXeq] with q e1 e2; rw [e1, e2])
    have hgu := fourthGradientSites ha hs hsR h hA hU hU2 (hbd U) x hu (heU.fun_comp fun v => v x)
    have hu4 : eLpNorm U 4 (M.etaLaw (.ofReal R) h) ≤ eLpNorm Z 4 (M.etaLaw (.ofReal R) h) := (slowPartMoments M ha _ h hb κ hκ b 4 (by norm_num) (by norm_num)).1
    have hsum : eLpNorm (fun q => f q x) 4 μ ≤ eLpNorm (fun q => gX q x) 4 μ + eLpNorm (fun q => gU q x) 4 μ :=
      eLpNorm_add_le (by norm_num)
    have hsq : 0 ≤ sqNorm b := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsqrt : √(L * s ^ (M.α - 3)) = √L * s ^ (-((3 - M.α) / 2)) := by
      rw [Real.sqrt_mul hL.le, Real.sqrt_eq_rpow (x := s ^ (M.α - 3)), ← Real.rpow_mul hs0.le]
      congr 2
      ring
    have hB0 : 0 ≤ B * R ^ (M.α / 2) * √(sqNorm b) := by positivity
    calc
      _ ≤ _ := hsum
      _ ≤ ENNReal.ofReal (√(L * s ^ (M.α - 3))) * eLpNorm Z 4 (M.etaLaw (.ofReal R) h) + ENNReal.ofReal (√(L * s ^ (M.α - 3))) * eLpNorm Z 4 (M.etaLaw (.ofReal R) h) := add_le_add hgx (hgu.trans (mul_le_mul' le_rfl hu4))
      _ ≤ ENNReal.ofReal (√(L * s ^ (M.α - 3))) * ENNReal.ofReal (B * R ^ (M.α / 2) * √(sqNorm b)) + ENNReal.ofReal (√(L * s ^ (M.α - 3))) * ENNReal.ofReal (B * R ^ (M.α / 2) * √(sqNorm b)) := by gcongr
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity), hsqrt]
        apply ENNReal.ofReal_le_ofReal
        have h1 : 2 * √L * B ≤ 2 * D + 2 * √L * B := by linarith
        calc
          _ = (2 * √L * B) * s ^ (-((3 - M.α) / 2)) * R ^ (M.α / 2) * √(sqNorm b) := by ring
          _ ≤ _ := by gcongr
  exact ⟨f, ker', hgX.add hgU, fun q => add_nonneg (h0X q) (h0U q), hker', hfirst', hfour, hmaj⟩

end Phi44Eps.Proofs
