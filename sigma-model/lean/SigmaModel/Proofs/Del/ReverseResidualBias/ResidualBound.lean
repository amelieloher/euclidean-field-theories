module

public import SigmaModel.Proofs.Del.ReverseResidualBias.EmptyAtom
public import SigmaModel.Proofs.Del.ReverseResidualBias.Covariance
public import SigmaModel.Proofs.Del.DiskChange.Bias
public import SigmaModel.Proofs.Grad.ProjectionVariance.Restrict
public import SigmaModel.Proofs.Gap.FinalSmooth.HistoryMean

/-!
# Residual laws and smooth density representatives

P2:L3825–3846. The residual law and its conditional history law give the
joint draw. A density derivative bound on the residual support is enough
to apply the covariance estimate.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad

namespace SigmaModel.DelReverseResidualBias

variable {g : Grid} [LinearOrder g.TestLabel]

theorem joint_draw_good (D : ConditionalData g 2)
    (p : StepData g.X g.Y g.Y g.TestLabel 3) (V : Config g.Y 3)
    {C c₀ cPath : ℝ} {P : ℕ} (hp : RuleProperties p C P c₀ cPath) (hs : RuleSmooth p C P)
    (hR : 3 ≤ g.coarse) [IsProbabilityMeasure (compactResidual D V)]
    (hchart : ∀ᵐ q ∂compactResidual D V, (q,V) ∈ p.chart)
    {Q : Set (Config g.X 3)} (hQm : MeasurableSet Q)
    (hout : ∀ᵐ q ∂compactResidual D V, q ∈ Q)
    (hQo : ∀ q ∈ Q, (q,V) ∈ p.output) :
    IsProbabilityMeasure (DelJointDraw D p V) ∧
      ∀ᵐ z ∂DelJointDraw D p V, (z.1,V) ∈ p.output ∧ p.active ∅ (z.1,V) z.2 := by
  obtain ⟨κ, hκ, he⟩ := GradProjectionVariance.exists_lawKernel (h := p) le_rfl hR hp hs
  let K := κ.comap (fun q : Config g.X 3 => (q,V)) (measurable_id.prodMk measurable_const)
  have hKe (q : Config g.X 3) : K q = p.π ∅ (q,V) := he (q,V)
  rw [joint_draw_eq D p V K hKe]
  constructor
  · constructor
    rw [Measure.compProd_apply MeasurableSet.univ]
    calc
      _ = ∫⁻ q, (1 : ℝ≥0∞) ∂compactResidual D V := by
        apply lintegral_congr_ae
        filter_upwards [hchart] with q hq
        have := (GradProjectionVariance.law_facts (h := p) le_rfl hR hp hs hq).1
        rw [hKe]
        simp
      _ = 1 := by simp
  · have hm : MeasurableSet {z : Config g.X 3 × p.Collection |
        z.1 ∈ Q ∧ p.active ∅ (z.1,V) z.2} :=
      (hQm.preimage measurable_fst).inter
        ((GradProjectionVariance.measurableSet_active (h := p) le_rfl hR hp hs).preimage
          ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
    have hh : ∀ᵐ z ∂compactResidual D V ⊗ₘ K, z.1 ∈ Q ∧ p.active ∅ (z.1,V) z.2 := by
      rw [Measure.ae_compProd_iff hm]
      filter_upwards [hchart, hout] with q hq ho
      rw [hKe]
      filter_upwards [(GradProjectionVariance.law_facts (h := p) le_rfl hR hp hs hq).2]
        with γ hγ
      exact ⟨ho,hγ⟩
    exact hh.mono fun z hz => ⟨hQo _ hz.1,hz.2⟩

theorem residual_bound_of_density_jet (D : ConditionalData g 2)
    (p : StepData g.X g.Y g.Y g.TestLabel 3)
    {Sstar : Config g.Y 3 → Config g.X 3} {Ctail ctail atail : ℝ}
    (hr : DelResidualControl D Sstar Ctail ctail atail) (hb : 1 ≤ D.b)
    {V : Config g.Y 3} (hV : Ecut D.tests.rate V < 8 * D.tests.T)
    {α c₀ cPath : ℝ} {P : ℕ} (hp : RuleProperties p α P c₀ cPath) (hs : RuleSmooth p α P)
    (hR : 3 ≤ g.coarse)
    {Q : Set (Config g.X 3)} (hQ : IsCompact Q) (hQc : Q ⊆ chart D.tests.τ)
    (hμ : ∀ᵐ q ∂compactResidual D V, q ∈ Q)
    (f : Config g.X 3 → ℂ) (hf : Measurable f) (hbf : boundedTest f)
    (h : Config g.X 3 × p.Collection → ℝ) (J : Config g.X 3 → ℝ)
    (hJm : Measurable J)
    (hJs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension J) (ambientChart (chart D.tests.τ)))
    (hJeq : ∀ᵐ q ∂compactResidual D V, J q = ∫ γ, h (q,γ) ∂p.π ∅ (q,V))
    (hGs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun q => historyMean p f (q,V)))
      (ambientChart (chart D.tests.τ)))
    {a s u B K N : ℝ} (hsa : 2 * s ≤ a) (hsk : 2 * s ≤ atail)
    (hu : 0 ≤ u) (hus : u ≤ s) (hB : 0 ≤ B) (hK : 0 ≤ K) (o : g.Y)
    (hrow : ∀ y, ∑ x, Real.exp (-s * siteDist (g.index x) y) ≤ B)
    (hjet : ∀ᵐ q ∂compactResidual D V, ∀ x v, ‖v‖ ≤ 1 →
      |jet J q ![x] ![v]| ≤ (D.b * K) * Real.exp (-a * siteDist o (g.index x)))
    (hcost : (∑ y, Real.exp (-u * siteDist o (g.index y)) *
      (∫ q, complexSiteSq (fun q => historyMean p f (q,V)) q y ∂compactResidual D V)) ≤ N) :
    ‖∫ q, DelResidualBias D p f h V q ∂compactResidual D V‖ ^ 2 ≤
      Ctail ^ 2 * (Real.sqrt 3 * K) ^ 2 * B ^ 3 * N := by
  have hprob := (hr.2.2 V hV).1
  have hbm := (GapFinalSmooth.measurable_historyMean p le_rfl hR hp hs hf).comp
    (measurable_id.prodMk measurable_const : Measurable (fun q : Config g.X 3 => (q,V)))
  obtain ⟨M, hM, hbM⟩ := hbf
  have hGb : ∀ᵐ q ∂compactResidual D V, ‖historyMean p f (q,V)‖ ≤ M :=
    .of_forall fun q => GapFinalSmooth.norm_historyMean_le p hM hbM (q,V)
  have hc : Continuous (Bg.ambientConfig : Config g.X 3 → g.X → Amb 3) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have hJc : ContinuousOn J Q := by
    refine (hJs.continuousOn.comp hc.continuousOn (fun q hq => ?_)).congr (fun q _ => ?_)
    · exact CompactLocalCentres.ambientChart_coe _ q (hQc hq)
    · exact (CompactLocalCentres.normalizedExtension_coe J q).symm
  obtain ⟨M', hM'⟩ := hQ.exists_bound_of_continuousOn hJc
  have hJi : Integrable J (compactResidual D V) :=
    Integrable.of_bound hJm.aestronglyMeasurable M' (hμ.mono fun q hq => hM' q hq)
  have hϕ (w : g.X → Amb 3) :
      normalizedExtension (fun q => (J q : ℂ)) w = Complex.ofReal (normalizedExtension J w) := by
    unfold normalizedExtension
    split <;> rfl
  have hJsc : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun q => (J q : ℂ)))
      (ambientChart (chart D.tests.τ)) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hJs).congr (fun w _ => hϕ w)
  refine residual_bias_sq_le D p hr hb hV f h J hJm hJi hJsc hJeq hbm hGs hGb
    hsa hsk hu hus hB (by positivity) o hrow (fun x => ?_) hcost
  have he := integrated_siteSq_real_le (compactResidual D V) J x
    (show 0 ≤ (D.b * K) * Real.exp (-a * siteDist o (g.index x)) by positivity)
    (hjet.mono fun q hq v hv => hq x v hv)
  exact he.trans_eq (by norm_num; ring)

/-- Absorb the square of the likelihood-ratio amplitude into the allowed strength factor. -/
theorem residual_bound_with_budget (D : ConditionalData g 2)
    (p : StepData g.X g.Y g.Y g.TestLabel 3)
    {Sstar : Config g.Y 3 → Config g.X 3} {Ctail ctail atail : ℝ}
    (hr : DelResidualControl D Sstar Ctail ctail atail) (hb : 1 ≤ D.b)
    {V : Config g.Y 3} (hV : Ecut D.tests.rate V < 8 * D.tests.T)
    {α c₀ cPath : ℝ} {P : ℕ} (hp : RuleProperties p α P c₀ cPath) (hs : RuleSmooth p α P)
    (hR : 3 ≤ g.coarse)
    {Q : Set (Config g.X 3)} (hQ : IsCompact Q) (hQc : Q ⊆ chart D.tests.τ)
    (hμ : ∀ᵐ q ∂compactResidual D V, q ∈ Q)
    (f : Config g.X 3 → ℂ) (hf : Measurable f) (hbf : boundedTest f)
    (h : Config g.X 3 × p.Collection → ℝ) (J : Config g.X 3 → ℝ)
    (hJm : Measurable J)
    (hJs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension J) (ambientChart (chart D.tests.τ)))
    (hJeq : ∀ᵐ q ∂compactResidual D V, J q = ∫ γ, h (q,γ) ∂p.π ∅ (q,V))
    (hGs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun q => historyMean p f (q,V)))
      (ambientChart (chart D.tests.τ)))
    {a s uB u cDel B K N eps : ℝ} (hsa : 2 * s ≤ a) (hsk : 2 * s ≤ atail)
    (huB : 0 ≤ uB) (hus : uB ≤ s) (hB : 0 ≤ B) (hK : 0 ≤ K) (hN : 0 ≤ N)
    (heps : 0 ≤ eps) (o : g.Y)
    (hrow : ∀ y, ∑ x, Real.exp (-s * siteDist (g.index x) y) ≤ B)
    (hjet : ∀ᵐ q ∂compactResidual D V, ∀ x v, ‖v‖ ≤ 1 →
      |jet J q ![x] ![v]| ≤ (D.b * (K * Real.exp (eps * D.b / 16))) *
        Real.exp (-a * siteDist o (g.index x)))
    (hcost : (∑ y, Real.exp (-uB * siteDist o (g.index y)) *
      (∫ q, complexSiteSq (fun q => historyMean p f (q,V)) q y ∂compactResidual D V)) ≤
        N * DelReverseCost D p u cDel f o V) :
    ‖∫ q, DelResidualBias D p f h V q ∂compactResidual D V‖ ^ 2 ≤
      (Ctail ^ 2 * (Real.sqrt 3 * K) ^ 2 * B ^ 3 * N) *
        Real.exp (eps * D.b) * DelReverseCost D p u cDel f o V := by
  have hh := residual_bound_of_density_jet D p hr hb hV hp hs hR hQ hQc hμ
    f hf hbf h J hJm hJs hJeq hGs hsa hsk huB hus hB (by positivity) o hrow hjet hcost
  have hnonneg := DelDiskChange.reverseCost_nonneg D p u cDel f o V
  refine hh.trans ?_
  calc
    _ = (Ctail ^ 2 * (Real.sqrt 3 * K) ^ 2 * B ^ 3 * N) *
        (Real.exp (eps * D.b / 16))^2 * DelReverseCost D p u cDel f o V := by ring
    _ ≤ _ := by
      gcongr
      rw [pow_two, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [mul_nonneg heps (zero_le_one.trans hb)])

end SigmaModel.DelReverseResidualBias
