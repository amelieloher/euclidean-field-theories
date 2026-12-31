module

public import SigmaModel.Statements.Del.Removal
public import SigmaModel.Proofs.Del.TerminalIncrements.Generic
public import SigmaModel.Proofs.Del.StepIncrements.Regular
public import SigmaModel.Proofs.Grad.ProjectionVariance.AllOmission
public import SigmaModel.Proofs.Hist.EndKernels.Closed.HistoryTerminalKernel
public import SigmaModel.Proofs.Compact.Laws.WeightSupport

/-!
# `DelTerminalIncrements` (p.del.removal, P2:L3700–3727, the last change)

Target: at the terminal step of the chain the increments of the test `f_J` along the prefixes
of one bond label are at most `exp (-c b (t-1)) M e`, where the sum of the `M e` is bounded
by the gradient cost over the strength for `n ≥ 4` and by the disk cost for `n = 3`
(P2:L3708–3719, L3724–3726).

The increments are those of `DelTerminalIncrements.exists_increment_majorants`. The omitted
inputs of the terminal step are the omitted laws of the last level (`HistoryTerminalKernel`),
the test `f_J` is smooth on the chart (`DelStepIncrements.smooth_level`) and the omitted site
gradients sum to the gradient cost (`GradAllOmissionGradients`).
-/

public section

namespace SigmaModel

open Compact Hist Stiff Grad Del MeasureTheory ProbabilityTheory DelStepIncrements
open scoped ENNReal

namespace DelTerminalIncrements

/-- The incoming energy of a terminal step is continuous on the chart: the step energy is the
incoming energy plus the chord penalty (P2:L1885–1890). -/
private theorem continuousOn_terminal_energy {R n : ℕ} [NeZero R] [LinearOrder (Bond R)]
    {p : StepData (Site R R) Empty (Site R R) (Bond R) n} {t : Tests}
    {U : Config (Site R R) n → ℝ} {a₂ : ℝ} {cut : PassProfile 1 2}
    (hstep : TerminalStep p t U a₂ cut) (hsm : SmoothOn p.energy p.chart) :
    ContinuousOn U (chart t.τ) := by
  obtain ⟨-, -, hchart, -, -, henergy, -⟩ := hstep
  have hc : ContinuousOn (p.energy ∘ splitState) (splitState ⁻¹' p.chart) :=
    HistoryObservationKernel.continuousOn_of_normalizedExtension hsm.continuousOn
  set g : Config (Site R R) n → Config (Site R R ⊕ Empty) n :=
    fun q => Sum.elim q fun e => e.elim with hg
  have hgc : Continuous g := by
    refine continuous_pi fun z => ?_
    cases z with
    | inl x => exact continuous_apply x
    | inr e => exact e.elim
  have hsplit (q : Config (Site R R) n) : splitState (g q) = spinState q := by
    refine Prod.ext rfl ?_
    funext e
    exact e.elim
  have hmem (q : Config (Site R R) n) (hq : q ∈ chart t.τ) : spinState q ∈ p.chart := by
    rw [hchart]
    exact hq
  have h1 : ContinuousOn (fun q => p.energy (spinState q)) (chart t.τ) := by
    refine (hc.comp hgc.continuousOn fun q hq => ?_).congr fun q _ => ?_
    · rw [Set.mem_preimage, hsplit]
      exact hmem q hq
    · rw [Function.comp_apply, Function.comp_apply, hsplit]
  refine (h1.sub (CompactLaws.continuous_V t).continuousOn).congr fun q hq => ?_
  change U q = p.energy (spinState q) - t.V q
  rw [henergy _ (hmem q hq)]
  exact (add_sub_cancel_right (U q) (t.V q)).symm

end DelTerminalIncrements

open DelTerminalIncrements in
theorem DelTerminalIncrements.proof : DelTerminalIncrements.Stmt := by
  intro n L r hr b₁ _ hmr _ _
  have hn := hr.1
  have ht : r.t.Valid := hr.2.2.2.2.1
  have hr' := hr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hC, hc₀,
    hcP, -, hmB, -⟩ := hr'
  obtain ⟨B, c, b₀, hB, hc, hb₀, hmaj⟩ :=
    exists_increment_majorants n hn r.Cmove r.Pmove r.cDrop r.cPath hC hc₀ hcP r.moveRadius
  obtain ⟨bs, hsm⟩ := smooth_level hr
  have hmB0 : 0 ≤ r.metricBound := zero_le_one.trans hmB
  set Cn : ℝ := B * (r.metricBound + 1) with hCn
  have hBCn : B ≤ Cn := le_mul_of_one_le_right hB.le (by linarith)
  refine ⟨Cn, c, max b₀ bs, hB.trans_le hBCn, hc, hb₀.trans (le_max_left _ _),
    fun H hH => ⟨H, le_rfl, fun β R _ _ hs D hD K hK => ?_⟩⟩
  intro f hfm hf
  dsimp only
  have : NeZero ((r.schedule H β R).sideAt false ((0 : Fin ((r.schedule H β R).J+1)) : ℕ)) :=
    (r.schedule H β R).levelNeZero hs false 0
  have htest : ∃ Cf : ℝ, ∀ q, ‖f q‖ ≤ Cf := by
    have hcf : Continuous f := by
      have h : ContinuousOn f Set.univ := by
        refine HistoryObservationKernel.continuousOn_of_normalizedExtension
          (hf.continuousOn.mono fun v hv => ⟨hv.1, Set.mem_univ _⟩)
      exact continuousOn_univ.mp h
    obtain ⟨Cf, hCf⟩ := (isCompact_range hcf.norm).bddAbove
    exact ⟨Cf, fun q => hCf ⟨q, rfl⟩⟩
  obtain ⟨Cf, hCf⟩ := htest
  have : NeZero ((r.schedule H β R).sideAt false (Fin.last (r.schedule H β R).J)) :=
    (r.schedule H β R).levelNeZero hs false (Fin.last _)
  let := (D.terminal false).order
  intro o ho
  obtain ⟨hgood, hocc, hpair, hpath⟩ := ho
  obtain ⟨rp, rs, hstep, hpb, -⟩ := (hD.1 false).2.2.2
  have hdisk := (hD.2.2.2.2.2.2.2.2).1.1
  have hside : 3 ≤ (r.schedule H β R).sideAt false (Fin.last (r.schedule H β R).J) :=
    hs.2.2.2.2.2.2.2.2.1 false _ (Nat.le_of_lt_succ (Fin.last (r.schedule H β R).J).isLt)
  have hgu : CutoffGuards
      (R := (r.schedule H β R).sideAt false (Fin.last (r.schedule H β R).J)) (n := n) r.t :=
    (hD.2.2.2.2.1 false (Fin.last _)).1
  set b := D.b (Fin.last (r.schedule H β R).J).val with hbdef
  have hHb : H ≤ b :=
    hD.2.2.2.1.2.2.1 _ (Nat.le_of_lt_succ (Fin.last (r.schedule H β R).J).isLt)
  have hpbi : (D.terminal false).data.b = b := hpb
  have hb0 : 0 < b := by
    rw [← hpbi]
    exact zero_lt_one.trans_le rp.positive.2.1
  have hb₀b : b₀ ≤ (D.terminal false).data.b := by
    rw [hpbi]
    exact ((le_max_left _ _).trans hH).trans hHb
  have hbs : bs ≤ H := (le_max_right _ _).trans hH
  -- the test of the last level
  have hsmooth : ContDiffOn ℝ (↑(⊤ : ℕ∞))
      (normalizedExtension (projected K f (Fin.last _))) (ambientChart (chart r.t.τ)) :=
    hsm H β R hs hbs D hD K hK f hfm hf Cf hCf (Fin.last _)
  have hφm : Measurable (projected K f (Fin.last (r.schedule H β R).J)) := by
    have hm (u : Config ((r.schedule H β R).LevelSite false 0) n → ℝ) (hu : Measurable u) :
        ∀ k : Fin ((r.schedule H β R).J+1), Measurable (K.test u k) := by
      intro k
      induction k using Fin.induction with
      | zero =>
        have := hK.1
        exact (hu.stronglyMeasurable.integral_kernel (κ := K.initial)).measurable
      | succ k ih =>
        have := hK.2.1 k
        exact (ih.stronglyMeasurable.integral_kernel (κ := K.steps k)).measurable
    exact (Complex.measurable_ofReal.comp (hm _ (Complex.measurable_re.comp hfm) _)).add
      (measurable_const.mul
        (Complex.measurable_ofReal.comp (hm _ (Complex.measurable_im.comp hfm) _)))
  -- the running set and the omitted inputs
  set U : Set (Config ((r.schedule H β R).LevelSite false (Fin.last (r.schedule H β R).J)) n) :=
    {q | Ecut r.t.rate q < 8 * r.t.T} with hUdef
  have hUm : MeasurableSet U := (CompactLaws.isOpen_ecut_lt _ _).measurableSet
  have hUr : Prod.fst '' (D.terminal false).data.running ⊆ U := by
    rintro q ⟨z, hz, rfl⟩
    rw [hstep.2.2.2.1] at hz
    have hT : 0 < r.t.T := hgu.1.2.2.2.2.2.2.2.1
    have h6 : Ecut r.t.rate z.1 ≤ 6 * r.t.T := hz
    change Ecut r.t.rate z.1 < 8 * r.t.T
    linarith
  set V := (D.laws false).U (Fin.last (r.schedule H β R).J) with hV
  have homit : ∀ E, (D.terminal false).data.omittedInputOn U E = omittedLaw r.t b V E := by
    intro E
    have h := (HistoryTerminalKernel.proof n hn r.t r.Cmove r.Pmove r.cDrop r.cPath hC hc₀ hcP
      _ hside hgu (D.terminal false).data rp rs V r.a₂ r.cut hstep).2.1 E
    rw [← hpbi]
    exact h
  have hlevel : (D.terminal false).data.omittedInputOn U =
      levelOmission (D.laws false) r.t D.b (Fin.last _) := by
    funext E
    refine (homit E).trans ?_
    unfold levelOmission
    split_ifs with hE
    · subst hE
      exact GradProjectionVariance.omittedLaw_empty hgu _ _
    · rfl
  obtain ⟨M, hinc, hgrad, hdsk⟩ := hmaj _ hside _ Empty (Bond _) (D.terminal false).data hb₀b
    rp rs hdisk o hgood hocc hpair hpath U hUm hUr (projected K f (Fin.last _))
  refine ⟨M, ?_, fun h4 => ?_, fun _ => ?_⟩
  · have h := hinc
    rw [hpbi] at h
    exact h
  · -- `n ≥ 4`: along the paths
    have hflag : (D.terminal false).data.hasPaths = true := by
      rw [hstep.2.1]
      exact decide_eq_true h4
    have hW := hD.2.2.2.2.2.1 (Fin.last _)
    set W := Grad.irregularWeights (r.schedule H β R) hs r.φ D.b
      (D.incoming false) (D.incoming true) (Fin.last (r.schedule H β R).J) with hWdef
    have hVc : ContinuousOn V (chart r.t.τ) := continuousOn_terminal_energy hstep rp.energy.2
    have hint : costIntegrable r.t b r.Kvel V W (projected K f (Fin.last _)) :=
      costIntegrable_of_smooth hn hside hgu hb0 hVc W (fun q hq v hv => (hW q hq v hv).1)
        hsmooth
    obtain ⟨-, -, hZ, -⟩ := CompactLawGuards.proof n _ hn hside r.t ht hgu.2.1
      hgu.2.2 b V hb0 hVc
    have hsum := GradAllOmissionGradients.proof _ n hside r.t b r.Kvel r.metricBound
      (by linarith) hgu V hZ W hW _ hsmooth hint
    set σ : (r.schedule H β R).LevelSite false (Fin.last (r.schedule H β R).J) → ℝ := fun x =>
      sSup (Set.range fun E : Finset
          ((r.schedule H β R).LevelSite false (Fin.last (r.schedule H β R).J)) =>
        ∫ q, complexSiteSq (projected K f (Fin.last _)) q x ∂omittedLaw r.t b V E) with hσ
    have hσ0 (x) : 0 ≤ σ x := Real.sSup_nonneg <| by
      rintro _ ⟨E, rfl⟩
      exact integral_nonneg fun q => GradPrefixPathCost.complexSiteSq_nonneg _ q x
    have hPc : Pcost D r.φ r.t r.Kvel K f (Fin.last _) =
        gradientCost r.t b r.Kvel V W (projected K f (Fin.last _)) := rfl
    have hP0 : 0 ≤ Pcost D r.φ r.t r.Kvel K f (Fin.last _) := by
      rw [hPc]
      have h := (Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => hσ0 x).trans hsum
      exact nonneg_of_mul_nonneg_right h (by linarith)
    refine ⟨hP0, ?_⟩
    have hS (x) (E) :
        (∫⁻ q, ENNReal.ofReal (complexSiteSq (projected K f (Fin.last _)) q x)
          ∂(D.terminal false).data.omittedInputOn U E) ≤ ENNReal.ofReal (σ x) := by
      rw [homit E]
      refine le_of_eq_of_le (ofReal_integral_eq_lintegral_ofReal (hint.2 x E)
        (Filter.Eventually.of_forall fun q =>
          GradPrefixPathCost.complexSiteSq_nonneg _ q x)).symm ?_
      exact ENNReal.ofReal_le_ofReal (le_csSup (Set.finite_range _).bddAbove ⟨E, rfl⟩)
    have hfs : ContDiffOn ℝ (↑(⊤ : ℕ∞))
        (normalizedExtension (projected K f (Fin.last _)))
        (ambientChart (Prod.fst '' (D.terminal false).data.chart)) := by
      refine hsmooth.mono fun v hv => ⟨hv.1, ?_⟩
      obtain ⟨z, hz, he⟩ := hv.2
      rw [hstep.2.2.1] at hz
      exact he ▸ hz
    refine (hgrad hflag hφm hfs (fun x => ENNReal.ofReal (σ x)) hS).trans ?_
    rw [hpbi, ← ENNReal.ofReal_sum_of_nonneg fun x _ => hσ0 x]
    refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hsum) _).trans ?_
    rw [← ENNReal.ofReal_mul (div_nonneg hB.le hb0.le)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hPc, hCn]
    exact (div_mul_eq_mul_div _ _ _).trans (congrArg (· / b) (mul_assoc _ _ _).symm)
  · -- `n = 3`: the endpoint laws
    exact (hdsk b₁ hmr).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hBCn)
      (le_of_eq (congrArg (fun μ => diskCost μ (projected K f (Fin.last _)) b₁) hlevel)))

end SigmaModel
