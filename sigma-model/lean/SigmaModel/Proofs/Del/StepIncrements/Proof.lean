module

public import SigmaModel.Statements.Del.Removal
public import SigmaModel.Proofs.Del.StepIncrements.Bounds
public import SigmaModel.Proofs.Del.StepIncrements.Regular
public import SigmaModel.Proofs.Hist.PrefixEndpoints.Closed.HistoryPrefixEndpoints
public import SigmaModel.Proofs.Hist.PrefixPaths.Motion
public import SigmaModel.Proofs.Grad.ProjectionVariance.AllOmission
public import SigmaModel.Proofs.Compact.Truncation.NoiseLaw

/-!
# `DelStepIncrements` (p.del.removal, P2:L3708–3724)

Target: at every step of the chain the increments of the test along the prefixes of one label
are at most `exp (-c b (t-1)) M j`, where the sum of the `M j` is bounded by the gradient cost
over the strength for `n ≥ 4` and by the disk cost for `n = 3`.

For `n ≥ 4` the increment is bounded along the move paths (`lintegral_pair_le`), and the
omitted site gradients sum to the gradient cost (`GradAllOmissionGradients`).  For `n = 3`
the endpoint laws are dominated by omitted inputs (`HistoryPrefixEndpoints`) and the pairs
agree off the disk of the label.  `step_increments` sums over the labels.

The smoothness of the test at level `i`, which the two bounds for `n ≥ 4` use, comes from
`smooth_level`; `Del.Rules.ChainValid` contains no smoothness of the move paths.
-/

public section

namespace SigmaModel

open Compact Hist Stiff Grad Del MeasureTheory ProbabilityTheory DelStepIncrements
open scoped ENNReal

namespace DelStepIncrements

/-- A test which is smooth on the chart of all nonzero fields is bounded. -/
private theorem exists_bound {R n : ℕ} [NeZero R] {f : Config (Site R R) n → ℂ}
    (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension f) (ambientChart Set.univ)) :
    ∃ C : ℝ, ∀ q, ‖f q‖ ≤ C := by
  have hc : Continuous f := by
    have h : ContinuousOn f Set.univ :=
      HistoryObservationKernel.continuousOn_of_normalizedExtension
        (hf.continuousOn.mono fun v hv => ⟨hv.1, Set.mem_univ _⟩)
    exact continuousOn_univ.mp h
  obtain ⟨C, hC⟩ := (isCompact_range hc.norm).bddAbove
  exact ⟨C, fun q => hC ⟨q, rfl⟩⟩

/-- The projected tests are measurable. -/
private theorem measurable_projected {s : Schedule} {hs : s.Valid}
    {K : ReverseKernels s hs false} (h₀ : IsMarkovKernel K.initial)
    (h₁ : ∀ i, IsMarkovKernel (K.steps i)) {f : Config (s.LevelSite false 0) s.n → ℂ}
    (hf : Measurable f) (i : Fin (s.J+1)) : Measurable (projected K f i) := by
  have hm (u : Config (s.LevelSite false 0) s.n → ℝ) (hu : Measurable u) :
      ∀ k : Fin (s.J+1), Measurable (K.test u k) := by
    intro k
    induction k using Fin.induction with
    | zero =>
      have := h₀
      exact (hu.stronglyMeasurable.integral_kernel (κ := K.initial)).measurable
    | succ k ih =>
      have := h₁ k
      exact (ih.stronglyMeasurable.integral_kernel (κ := K.steps k)).measurable
  exact (Complex.measurable_ofReal.comp (hm _ (Complex.measurable_re.comp hf) i)).add
    (measurable_const.mul (Complex.measurable_ofReal.comp (hm _ (Complex.measurable_im.comp hf) i)))

variable {n L : ℕ} {r : Del.Rules n L} {H β : ℝ} {R : ℕ} {hs : (r.schedule H β R).Valid}
  {D : Chain (r.schedule H β R) hs}

/-- The omitted inputs of a step are the omitted laws of its incoming level. -/
private theorem omitted_level (hr : r.Valid) (hD : r.ChainValid D)
    (i : Fin (r.schedule H β R).J) :
    letI := (D.steps false i).order
    letI := (r.schedule H β R).levelNeZero hs false i.castSucc
    (D.steps false i).data.omittedInputOn {q | Ecut r.t.rate q < 8 * r.t.T} =
      levelOmission (D.laws false) r.t D.b i.castSucc := by
  let := (D.steps false i).order
  let := (r.schedule H β R).levelNeZero hs false i.castSucc
  have : NeZero ((r.schedule H β R).sideAt false i.castSucc) :=
    (r.schedule H β R).levelNeZero hs false i.castSucc
  funext E
  have hn := hr.1
  have ht : r.t.Valid := hr.2.2.2.2.1
  obtain ⟨rp, -, hstep, -, hpb, -⟩ := (hD.1 false).2.2.1 i
  obtain ⟨-, -, -, hchart, -, -, henergy, hmean, hcutx, hcuty, -⟩ := hstep
  have hleg := (hD.2.2.1 false i).1
  have hfine : 3 ≤ ((r.schedule H β R).grid hs false i).fine := by
    obtain ⟨h3, hL, hle, -⟩ := hleg
    exact h3.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hle)
  have hgu : CutoffGuards (R := ((r.schedule H β R).grid hs false i).fine) (n := n) r.t :=
    (hD.2.2.2.2.1 false i.castSucc).1
  have hb1 : 1 ≤ (D.steps false i).data.b := rp.positive.2.1
  have hmean0 (q : Config ((r.schedule H β R).grid hs false i).X n) (hq : q ∈ chart r.t.τ)
      (Y : ((r.schedule H β R).grid hs false i).Y) :
      ((r.schedule H β R).grid hs false i).mean r.φ q Y ≠ 0 := by
    intro h
    have h0 := norm_eq_zero.mpr h
    exact absurd ((hmean q hq Y).trans_le h0.le) (by norm_num)
  obtain ⟨_, _, _, _, hnl⟩ := CompactNoiseLaw.proof n hn r.t ht
  obtain ⟨Zn, -, -, hZn, -, hgrid⟩ := hnl (D.steps false i).data.b hb1
  have hnoise : ∀ q ∈ chart r.t.τ,
      Integrable (((r.schedule H β R).grid hs false i).noiseWeight r.φ r.t
        (D.steps false i).data.b q) (productUnif ((r.schedule H β R).grid hs false i).Y n) ∧
      ∫ V, ((r.schedule H β R).grid hs false i).noiseWeight r.φ r.t
        (D.steps false i).data.b q V
        ∂productUnif ((r.schedule H β R).grid hs false i).Y n =
          Zn ^ Fintype.card ((r.schedule H β R).grid hs false i).Y := fun q hq => by
    have h := (hgrid ((r.schedule H β R).grid hs false i) r.φ q (hmean0 q hq)).2.1
    exact ⟨Integrable.of_integral_ne_zero (h ▸ (pow_pos hZn _).ne'), h⟩
  have hUc := continuousOn_level (hs := hs) hr hD i
  obtain ⟨-, -, hZf, -⟩ := CompactLawGuards.proof n _ hn hfine r.t ht hgu.2.1 hgu.2.2
    (D.steps false i).data.b _ (zero_lt_one.trans_le hb1) hUc
  have h := HistoryObservationKernel.omitted_input (D.steps false i).data r.φ r.t
    ((D.laws false).U i.castSucc) hchart henergy hcutx hcuty _ hnoise
    (show 0 < n by omega) hZf (pow_pos hZn _) rp.normalizer.1 hUc E
  refine h.trans ?_
  rw [hpb]
  unfold levelOmission
  split_ifs with hE
  · subst hE
    exact GradProjectionVariance.omittedLaw_empty hgu _ _
  · rfl

/-- The sum of the omitted site gradients of a smooth test at a level is bounded by its
gradient cost (l.grad.project; P2:L3723–3725). -/
private theorem level_gradient (hr : r.Valid) (hD : r.ChainValid D)
    (i : Fin (r.schedule H β R).J) (hb : 0 < D.b i.val)
    (K : ReverseKernels (r.schedule H β R) hs false)
    (f : Config ((r.schedule H β R).LevelSite false 0) n → ℂ) :
    letI := (r.schedule H β R).levelNeZero hs false i.castSucc
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension (projected K f i.castSucc))
      (ambientChart (chart r.t.τ)) →
    ∃ σ : (r.schedule H β R).LevelSite false i.castSucc → ℝ, (∀ x, 0 ≤ σ x) ∧
      ∑ x, σ x ≤ (r.metricBound + 1) * Pcost D r.φ r.t r.Kvel K f i.castSucc ∧
      ∀ x E, (∫⁻ q, ENNReal.ofReal (complexSiteSq (projected K f i.castSucc) q x)
        ∂levelOmission (D.laws false) r.t D.b i.castSucc E) ≤ ENNReal.ofReal (σ x) := by
  let := (r.schedule H β R).levelNeZero hs false i.castSucc
  have : NeZero ((r.schedule H β R).sideAt false i.castSucc) :=
    (r.schedule H β R).levelNeZero hs false i.castSucc
  intro hsm
  have hn := hr.1
  have hmB : 1 ≤ r.metricBound := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, hmB, -⟩ := hr
    exact hmB
  have hfine : 3 ≤ (r.schedule H β R).sideAt false i.castSucc :=
    hs.2.2.2.2.2.2.2.2.1 false i i.isLt.le
  have hgu : CutoffGuards (R := (r.schedule H β R).sideAt false i.castSucc) (n := n) r.t :=
    (hD.2.2.2.2.1 false i.castSucc).1
  have hW := hD.2.2.2.2.2.1 i.castSucc
  have hVc := continuousOn_level (hs := hs) hr hD i
  have hint : costIntegrable r.t (D.b i.val) r.Kvel ((D.laws false).U i.castSucc)
      (Grad.irregularWeights (r.schedule H β R) hs r.φ D.b (D.incoming false)
        (D.incoming true) i.castSucc) (projected K f i.castSucc) :=
    costIntegrable_of_smooth hn hfine hgu hb hVc _ (fun q hq v hv => (hW q hq v hv).1) hsm
  obtain ⟨-, -, hZ, -⟩ := CompactLawGuards.proof n _ hn hfine r.t hr.2.2.2.2.1 hgu.2.1
    hgu.2.2 (D.b i.val) _ hb hVc
  have hsum := GradAllOmissionGradients.proof _ n hfine r.t (D.b i.val) r.Kvel r.metricBound
    (by linarith) hgu _ hZ _ hW _ hsm hint
  refine ⟨fun x => sSup (Set.range fun E => ∫ q, complexSiteSq (projected K f i.castSucc) q x
    ∂omittedLaw r.t (D.b i.val) ((D.laws false).U i.castSucc) E), fun x => ?_, hsum,
    fun x E => ?_⟩
  · refine Real.sSup_nonneg ?_
    rintro _ ⟨E, rfl⟩
    exact integral_nonneg fun q => GradPrefixPathCost.complexSiteSq_nonneg _ q x
  · have he : levelOmission (D.laws false) r.t D.b i.castSucc E =
        omittedLaw r.t (D.b i.val) ((D.laws false).U i.castSucc) E := by
      unfold levelOmission
      split_ifs with hE
      · subst hE
        exact (GradProjectionVariance.omittedLaw_empty hgu _ _).symm
      · rfl
    rw [he]
    refine le_of_eq_of_le (ofReal_integral_eq_lintegral_ofReal (hint.2 x E)
      (Filter.Eventually.of_forall fun q =>
        GradPrefixPathCost.complexSiteSq_nonneg _ q x)).symm ?_
    exact ENNReal.ofReal_le_ofReal (le_csSup (Set.finite_range _).bddAbove ⟨E, rfl⟩)

end DelStepIncrements

open DelStepIncrements in
/-- p.del.removal, P2:L3708–3724: the increments of a test along the prefixes of one label. -/
theorem DelStepIncrements.proof : DelStepIncrements.Stmt := by
  intro n L r hr b₁ _ hmr _ _
  have hn := hr.1
  have hr' := hr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hC, hc₀,
    hcP, -, hmB, -⟩ := hr'
  obtain ⟨Be, ce, be, hBe, hce, -, hends⟩ :=
    HistoryPrefixEndpoints.proof n hn r.Cmove r.Pmove r.cDrop r.cPath hC hc₀ hcP
  obtain ⟨Bp, cp, bp, hBp, hcp, -, hpaths⟩ :=
    lintegral_pair_le n hn r.Cmove r.Pmove r.cDrop r.cPath hC hc₀ hcP
  obtain ⟨bs, hsm⟩ := smooth_level hr
  have hC0 : 0 ≤ r.Cmove := zero_le_one.trans hC
  have hmB0 : 0 ≤ r.metricBound := zero_le_one.trans hmB
  set Cn : ℝ := Be * ((2 * r.moveRadius + 1) ^ 2 * r.Cmove) +
    Bp * r.Cmove * (r.metricBound + 1) + 1 with hCn
  have h1 : 0 ≤ Be * ((2 * r.moveRadius + 1) ^ 2 * r.Cmove) :=
    mul_nonneg hBe.le (mul_nonneg (by positivity) hC0)
  have h2 : 0 ≤ Bp * r.Cmove * (r.metricBound + 1) :=
    mul_nonneg (mul_nonneg hBp.le hC0) (by linarith)
  refine ⟨Cn, min ce cp, max 1 (max be (max bp bs)), by linarith, lt_min hce hcp,
    le_max_left _ _, fun H hH => ⟨H, le_rfl, fun β R hβ _ hs D hD K hK => ?_⟩⟩
  intro f hfm hf i
  let := (D.steps false i).order
  intro o ho
  obtain ⟨hgood, hocc, hpair, hpath⟩ := ho
  have hH1 : 1 ≤ H := (le_max_left _ _).trans hH
  have hbe : be ≤ H := (le_max_left _ _).trans ((le_max_right _ _).trans hH)
  have hbp : bp ≤ H :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hH))
  have hbs : bs ≤ H :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hH))
  have : NeZero ((r.schedule H β R).sideAt false ((0 : Fin ((r.schedule H β R).J+1)) : ℕ)) :=
    (r.schedule H β R).levelNeZero hs false 0
  have : NeZero ((r.schedule H β R).sideAt false i.castSucc) :=
    (r.schedule H β R).levelNeZero hs false i.castSucc
  obtain ⟨rp, rs, hstep, -, hpb, -⟩ := (hD.1 false).2.2.1 i
  obtain ⟨-, -, hhas, hchart, hrunning, -⟩ := hstep
  have hleg := (hD.2.2.1 false i).1
  have hcoarse : 3 ≤ ((r.schedule H β R).grid hs false i).coarse := hleg.1
  have hgu : CutoffGuards (R := ((r.schedule H β R).grid hs false i).fine) (n := n) r.t :=
    (hD.2.2.2.2.1 false i.castSucc).1
  have hHb : H ≤ D.b i.val := hD.2.2.2.1.2.2.1 i.val i.isLt.le
  have hb0 : 0 < D.b i.val := by linarith
  have hsg := (hD.2.2.2.2.2.2.1 i).1
  obtain ⟨Cf, hCf⟩ := exists_bound hf
  have hsmooth := hsm H β R hs hbs D hD K hK f hfm hf Cf hCf i.castSucc
  have hφm := measurable_projected hK.1 hK.2.1 hfm i.castSucc
  -- the running set
  have hUm : MeasurableSet
      {q : Config ((r.schedule H β R).grid hs false i).X n | Ecut r.t.rate q < 8 * r.t.T} :=
    (CompactLaws.isOpen_ecut_lt _ _).measurableSet
  have hUr : Prod.fst '' (D.steps false i).data.running ⊆
      {q : Config ((r.schedule H β R).grid hs false i).X n | Ecut r.t.rate q < 8 * r.t.T} := by
    rintro q ⟨z, hz, rfl⟩
    rw [hrunning] at hz
    have hT : 0 < r.t.T := hgu.1.2.2.2.2.2.2.2.1
    exact lt_of_le_of_lt hz.1 (by linarith)
  have homit := omitted_level (hs := hs) hr hD i
  refine step_increments (D.steps false i).data o
    (levelOmission (D.laws false) r.t D.b i.castSucc) (projected K f i.castSucc)
    (b := D.b i.val) (ce := ce) (cp := cp) (Be := Be) (Bp := Bp) (C := r.Cmove)
    (mB := r.metricBound) (radius := r.moveRadius) hb0 hBe.le hBp.le hC0 hmB0
    (min_le_left _ _) (min_le_right _ _) hmr (by linarith) (by linarith)
    ?_ ?_ ?_ (fun z => rp.overlap z) ?_
  · intro F t ht j
    have hdom := hends _ hcoarse _ _ _ (D.steps false i).data
      (by rw [hpb]; exact hbe.trans hHb) rp rs o hgood hocc hpair _ hUm hUr F t ht j
    rw [← homit, ← hpb]
    exact hdom
  · intro F t j A hA
    have hm : MeasurableSet
        {z : Config ((r.schedule H β R).grid hs false i).X n ×
          Config ((r.schedule H β R).grid hs false i).X n | agreesOff A z.1 z.2} := by
      unfold agreesOff
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ =>
        measurableSet_eq_fun ((measurable_pi_apply x).comp measurable_fst)
          ((measurable_pi_apply x).comp measurable_snd)
    refine (ae_map_iff (hpair t j).aemeasurable hm).2 ?_
    refine (ae_restrict_iff' (hocc t j)).2 (Filter.Eventually.of_forall fun z hz x hx => ?_)
    exact (HistoryPrefixMotion.proof n hn r.Cmove r.Pmove r.cDrop r.cPath hC hc₀ hcP _ hcoarse
      _ _ _ (D.steps false i).data rp rs o hgood t j z hz).1 x fun h => hx (hA x h)
  · exact hsg.1
  · intro h4
    obtain ⟨σ, hσ0, hsum, hS⟩ := level_gradient (hs := hs) hr hD i hb0 K f hsmooth
    have hflag : (D.steps false i).data.hasPaths = true := by
      rw [hhas]
      exact decide_eq_true h4
    refine ⟨σ, hσ0, hsum, fun F t ht j => ?_⟩
    have h := hpaths _ hcoarse _ _ _ (D.steps false i).data
      (by rw [hpb]; exact hbp.trans hHb) rp rs hflag o hgood hocc hpair hpath _ hUm hUr
      (projected K f i.castSucc) hφm (by
        refine hsmooth.mono fun v hv => ⟨hv.1, ?_⟩
        obtain ⟨z, hz, he⟩ := hv.2
        rw [hchart] at hz
        exact he ▸ hz) (fun x => ENNReal.ofReal (σ x)) (fun x E => by
        have h := hS x E
        rw [← homit] at h
        exact h) F t ht j
    rw [hpb] at h
    exact h

end SigmaModel
