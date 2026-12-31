module

public import SigmaModel.Proofs.Del.Reserved
public import SigmaModel.Statements.Del.Removal
public import SigmaModel.Proofs.Del.StepRemovalSum.Runs
public import SigmaModel.Proofs.Del.StepRemovalSum.Omitted
public import SigmaModel.Proofs.Gap.GradProjected
public import SigmaModel.Proofs.Gap.GradCosts
public import SigmaModel.Proofs.Gap.ChainReverse
public import SigmaModel.Proofs.Hist.ObservationKernel.Closed.HistoryObservationKernel
public import SigmaModel.Proofs.Hist.JointLaw.Main
public import SigmaModel.Proofs.Grad.ProjectionOmissions.Omitted
public import SigmaModel.Proofs.Compact.LocalCentres.Decay

/-!
# The removal cost of a compact step is at most the sum of the majorants (P2:L3721–3723)

`of_reserved` is `DelStepRemovalSum.Stmt` with the positivity of the reserved bond penalties from
the chord `ε` on, `∀ s ≥ r.t.ε, 0 < r.t.B r.t.δ s`, as a separate hypothesis: p.cpt.omit, which the
paper uses at P2:L3723 for the supremum over omissions, needs it. Valid rules contain it
(`Del.Rules.Valid.reserved`), which gives `DelStepRemovalSum.proof`.
-/

public section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace SigmaModel.DelStepRemovalSum

open Compact Hist Stiff Grad Del

section Step

variable {n : ℕ} {g : Grid} [LinearOrder g.TestLabel]
  (h : StepData g.X g.Y g.Y g.TestLabel n) (φ : ℝ → ℝ) (t : Tests)
  (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n) (F : Config g.X n → ℂ)
  (hw : Measurable (Function.uncurry (h.weights ∅).weight))
  [SFinite (h.weights ∅).reference]

include hw

/-- A block removal form integrated against a coarse law is at most the integral of the removal
sum against the reverse joint law over it. -/
theorem ofReal_integral_removal_le (ν : Measure (Config g.Y n))
    (haem : AEMeasurable (g.reverseJoint φ t h.b U S (h.weights ∅)) ν) (u : ℝ) (y : g.Y)
    (hG : Measurable fun z => ENNReal.ofReal (GradInitialRemoval.removalTerm h u y F z))
    {A : ℝ≥0∞}
    (hA : ∫⁻ z, ENNReal.ofReal (GradInitialRemoval.removalTerm h u y F z)
      ∂ν.bind (g.reverseJoint φ t h.b U S (h.weights ∅)) ≤ A) :
    ENNReal.ofReal (∫ V, ∫ q, historyRemoval h u (some y) F (q, V)
      ∂g.conditionalFine φ t h.b U S (h.Z ∅) V ∂ν) ≤ A := by
  have h0 (r : State g.X g.Y n) : 0 ≤ historyRemoval h u (some y) F r := by
    rw [GradInitialRemoval.historyRemoval_eq]
    exact integral_nonneg fun γ => GradInitialRemoval.removalTerm_nonneg _ _ _ _ _
  refine (ofReal_integral_le _ fun V => integral_nonneg fun q => h0 _).trans ?_
  refine le_trans ?_ hA
  rw [Measure.lintegral_bind haem hG.aemeasurable]
  refine lintegral_mono fun V => ?_
  refine (ofReal_integral_le _ fun q => h0 _).trans ?_
  rw [GradProjectionOmissions.lintegral_reverse h φ t U S hw V hG]
  exact lintegral_mono fun q => ofReal_historyRemoval_le u y F (q, V)

/-- The removal cost of the block forms, from bounds of the removal sum against the joint laws
over the compact and the omitted output laws (P2:L3721–3723). -/
theorem ofReal_removalCost_le (b' : ℝ) (U' : Config g.Y n → ℝ)
    (haem : ∀ ν : Measure (Config g.Y n), (∀ᵐ V ∂ν, V ∈ chart t.τ) →
      AEMeasurable (g.reverseJoint φ t h.b U S (h.weights ∅)) ν)
    (hG : ∀ (u : ℝ) (y : g.Y),
      Measurable fun z => ENNReal.ofReal (GradInitialRemoval.removalTerm h u y F z))
    (M : g.TestLabel → ℝ≥0∞) {u Sa : ℝ} (hSa : 0 ≤ Sa)
    (hsum : ∀ j, ∑ y, GradInitialRemoval.labelWeight h u y j ≤ Sa)
    (hcomp : ∀ (v : ℝ) (y : g.Y), 0 ≤ v →
      ∫⁻ z, ENNReal.ofReal (GradInitialRemoval.removalTerm h v y F z)
        ∂(compactLaw t b' U').bind (g.reverseJoint φ t h.b U S (h.weights ∅)) ≤
      ∑ j, ENNReal.ofReal (4 * GradInitialRemoval.labelWeight h v y j) * M j)
    (homit : ∀ (D : Finset g.Y) (y : g.Y),
      ∫⁻ z, ENNReal.ofReal (GradInitialRemoval.removalTerm h u y F z)
        ∂(omittedLaw t b' U' D).bind (g.reverseJoint φ t h.b U S (h.weights ∅)) ≤
      ∑ j, ENNReal.ofReal (4 * GradInitialRemoval.labelWeight h u y j) * M j) :
    ENNReal.ofReal (removalCost t b' U' (fun o V => ∫ q, historyRemoval h u o F (q, V)
        ∂g.conditionalFine φ t h.b U S (h.Z ∅) V)) ≤
      ENNReal.ofReal (4 * (1 + Sa)) * ∑ j, M j := by
  classical
  have hnone (r : State g.X g.Y n) :
      historyRemoval h u none F r = historyRemoval h 0 (some 0) F r := by
    have he : (fun _ : h.Word => (1 : ℝ)) = spatialWeight h 0 0 := by
      funext w
      simp [spatialWeight]
    change h.form ∅ r (fun _ => 1) _ = h.form ∅ r (spatialWeight h 0 0) _
    rw [he]
  have h1 : ENNReal.ofReal (∫ V, ∫ q, historyRemoval h u none F (q, V)
        ∂g.conditionalFine φ t h.b U S (h.Z ∅) V ∂compactLaw t b' U') ≤
      ENNReal.ofReal 4 * ∑ j, M j := by
    simp only [hnone]
    refine (ofReal_integral_removal_le h φ t U S F hw _ (haem _ (Gap.compactLaw_chart _)) 0 0
      (hG 0 0) (hcomp 0 0 le_rfl)).trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [GradInitialRemoval.labelWeight]
  have h2 (y : g.Y) : ENNReal.ofReal (sSup (Set.range fun D : Finset g.Y =>
        ∫ V, ∫ q, historyRemoval h u (some y) F (q, V)
          ∂g.conditionalFine φ t h.b U S (h.Z ∅) V ∂omittedLaw t b' U' D)) ≤
      ∑ j, ENNReal.ofReal (4 * GradInitialRemoval.labelWeight h u y j) * M j := by
    obtain ⟨D, hD⟩ := (Set.range_nonempty (fun D : Finset g.Y =>
      ∫ V, ∫ q, historyRemoval h u (some y) F (q, V)
        ∂g.conditionalFine φ t h.b U S (h.Z ∅) V ∂omittedLaw t b' U' D)).csSup_mem
      (Set.finite_range _)
    rw [← hD]
    exact ofReal_integral_removal_le h φ t U S F hw _ (haem _ (Gap.omittedLaw_chart _ _)) u y
      (hG u y) (homit D y)
  have h3 : ∑ y : g.Y, ∑ j, ENNReal.ofReal (4 * GradInitialRemoval.labelWeight h u y j) * M j ≤
      ENNReal.ofReal (4 * Sa) * ∑ j, M j := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (f := fun y : g.Y =>
      4 * GradInitialRemoval.labelWeight h u y j)
      fun y _ => mul_nonneg (by norm_num) (Real.exp_pos _).le, ← Finset.mul_sum]
    exact mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hsum j) (by norm_num))) _
  have h4 (y : g.Y) : 0 ≤ sSup (Set.range fun D : Finset g.Y =>
      ∫ V, ∫ q, historyRemoval h u (some y) F (q, V)
        ∂g.conditionalFine φ t h.b U S (h.Z ∅) V ∂omittedLaw t b' U' D) := by
    refine Real.sSup_nonneg ?_
    rintro _ ⟨D, rfl⟩
    refine integral_nonneg fun V => integral_nonneg fun q => ?_
    rw [GradInitialRemoval.historyRemoval_eq]
    exact integral_nonneg fun γ => GradInitialRemoval.removalTerm_nonneg _ _ _ _ _
  unfold removalCost
  refine ENNReal.ofReal_add_le.trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun y _ => h4 y]
  refine (add_le_add h1 ((Finset.sum_le_sum fun y _ => h2 y).trans h3)).trans_eq ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (mul_nonneg (by norm_num) hSa), mul_add,
    mul_one]

end Step

private theorem siteDist_swap {R : ℕ} (x y : Site R R) : siteDist x y = siteDist y x := by
  unfold siteDist
  rw [← neg_sub y.1, ← neg_sub y.2, ZMod.natAbs_valMinAbs_neg, ZMod.natAbs_valMinAbs_neg]

/-- `DelStepRemovalSum.Stmt` for rules whose reserved bond penalties are positive from the chord
`ε` on (P2:L3721–3723, with p.cpt.omit, P2:L1894–1914). Valid rules have this property. -/
theorem of_reserved :
    ∀ (n L : ℕ) (r : Rules n L), r.Valid → (∀ s ≥ r.t.ε, 0 < r.t.B r.t.δ s) →
    ∀ u : ℝ, 0 < u → u ≤ r.α/32 → ∀ a : ℝ, 0 < a → ∀ c : ℝ, 0 < c →
    ∃ C H₀ : ℝ, 0 < C ∧ 1 ≤ H₀ ∧
    ∀ H ≥ H₀, ∃ β₀ : ℝ, H ≤ β₀ ∧
    ∀ (β : ℝ) (R : ℕ), β₀ ≤ β → a*rBeta n β ≤ R →
    ∀ hs : (r.schedule H β R).Valid,
    ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
    ∀ K : ReverseKernels (r.schedule H β R) hs false,
      ReverseIdentities D r.φ r.t K →
    letI := (r.schedule H β R).levelNeZero hs false 0
    ∀ f : Config ((r.schedule H β R).LevelSite false 0) n → ℂ,
      Measurable f → ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
    ∀ i : Fin (r.schedule H β R).J,
      letI := (D.steps false i).order
      ∀ o : PrefixOrder (D.steps false i).data, IsPrefixOrder (D.steps false i).data o →
      ∀ M : ((r.schedule H β R).grid hs false i).TestLabel → ℝ≥0∞,
        IncrementBound (D.steps false i).data o (projected K f i.castSucc) c (D.b i.val) M →
        ENNReal.ofReal (Rcost D r.φ r.t K f u i) ≤ ENNReal.ofReal C * ∑ j, M j := by
  intro n L r hr hres u hu _ a _ c hc
  have hn : 3 ≤ n := hr.1
  have hbump : IsBump r.φ := hr.2.2.2.1
  have ht : r.t.Valid := hr.2.2.2.2.1
  have hCm : 1 ≤ r.Cmove ∧ 0 < r.cDrop ∧ 0 < r.cPath := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h₁,
      h₂, h₃, _⟩ := hr
    exact ⟨h₁, h₂, h₃⟩
  obtain ⟨hC, hc₀, hcP⟩ := hCm
  obtain ⟨b₀, _, hom⟩ := exists_omitted_le n hn r.t ht hres r.Cmove r.Pmove r.cDrop r.cPath
    hC hc₀ hcP
  obtain ⟨Sa, hSa, hsumS⟩ := CompactLocalCentres.exp_siteDist_sum hu
  refine ⟨4 * (1 + Sa), max b₀ (max 1 (2 / c)), by positivity,
    (le_max_left _ _).trans (le_max_right _ _), fun H hH => ⟨H, le_rfl, ?_⟩⟩
  intro β R _ _ hs D hD K hK f hf hsm i
  let _ := (D.steps false i).order
  intro o ho M hM
  let _ := (r.schedule H β R).levelNeZero hs false 0
  let _ : NeZero ((r.schedule H β R).sideAt false i.succ) :=
    (r.schedule H β R).levelNeZero hs false i.succ
  -- the data of the step
  obtain ⟨hprop, hsmooth, hobs, _, hpb, hZ⟩ := (hD.1 false).2.2.1 i
  have hobs' := hobs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hrun, _, hpass⟩ := hobs'
  have hO := hD.2.2.1 false i
  have hleg : ((r.schedule H β R).grid hs false i).Legal := hO.1
  obtain ⟨Sstar, hcent⟩ := hO.2.2.2.2.2.2.2.2.1
  have hClock := hD.2.2.2.1
  have hbpos : 0 < D.b i.val := hClock.1.2.2.1 i.val i.isLt.le
  have hrat := hClock.1.2.2.2 i.val i.isLt
  have hHb : H ≤ D.b i.val := hClock.2.2.1 i.val i.isLt.le
  have hgf := (hD.2.2.2.2.1 false i.castSucc).1
  have hgc := (hD.2.2.2.2.1 false i.succ).1
  have hτ : 0 < r.t.τ := ht.2.2.2.2.1
  have hcoarse : 3 ≤ ((r.schedule H β R).grid hs false i).coarse := hleg.1
  have hb : max b₀ (max 1 (2 / c)) ≤ (D.steps false i).data.b := by
    rw [hpb]
    exact hH.trans hHb
  have hker := HistoryObservationKernel.proof n hn r.φ hbump r.t r.Cmove r.Pmove r.cDrop
    r.cPath hC hc₀ hcP ((r.schedule H β R).grid hs false i) hleg hgf hgc
    (D.steps false i).data hprop hsmooth ((D.laws false).U i.castSucc)
    ((D.laws false).centres i) ((r.schedule H β R).trialRatio D.b i) (D.allocation false i)
    (by exact_mod_cast hrat.1) (by exact_mod_cast hrat.2) hobs
    (GapChainReverse.centres_smooth hτ hcent.2.1)
  dsimp only at hker
  obtain ⟨_, _, _, _, hmeas, _, hjoint, homJ⟩ := hker
  have hn' : 3 ≤ (r.schedule H β R).n := hn
  obtain ⟨hwfin, _, hw, _⟩ := HistoryNormalisation.proof (r.schedule H β R).n hn' r.Cmove
    r.Pmove r.cDrop r.cPath hC hc₀ hcP _ hcoarse _ _ _ (D.steps false i).data hprop hsmooth ∅
    MeasurableSet.empty
  have := hwfin
  have hlaw := (HistoryJointLaw.proof (r.schedule H β R).n hn' r.Cmove r.Pmove r.cDrop r.cPath
    hC hc₀ hcP _ hcoarse _ _ _ (D.steps false i).data hprop hsmooth).1
  -- the test
  have hfc : Continuous f := gradContinuous_of_smooth hsm
  obtain ⟨B, hB⟩ := hfc.bounded_above_of_compact_support (HasCompactSupport.of_compactSpace f)
  have hFm := (Gap.projected_bounded hK.1 hK.2.1 hf hB i.castSucc).1
  -- the output energy of the step
  have hbθ : (D.steps false i).data.b * (r.schedule H β R).trialRatio D.b i =
      D.b (i.val + 1 : ℕ) := by
    rw [hpb]
    unfold Schedule.trialRatio
    rw [mul_div_cancel₀ _ hbpos.ne']
    push_cast
    rfl
  -- the output energy on the coarse grid of the step
  obtain ⟨U', hU'⟩ : ∃ U' : Config ((r.schedule H β R).grid hs false i).Y
      (r.schedule H β R).n → ℝ, U' = (D.laws false).U i.succ := ⟨_, rfl⟩
  have hUU : ∀ V ∈ chart r.t.τ, U' V =
      ((r.schedule H β R).grid hs false i).nextEnergy r.φ r.t (D.steps false i).data.b
        ((D.steps false i).data.b * (r.schedule H β R).trialRatio D.b i)
        ((D.laws false).U i.castSucc) ((D.laws false).centres i)
        ((D.steps false i).data.Z ∅) V := by
    intro V hV
    rw [hbθ, hZ.symm, hpb, hU']
    refine ((hD.1 false).1.2.2 i V hV).2.trans ?_
    push_cast
    rfl
  -- the runs
  have hq : Real.exp (-c * (D.steps false i).data.b) ≤ 1 / 4 := by
    have h2 : 2 ≤ c * (D.steps false i).data.b := by
      have := (div_le_iff₀' hc).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hb))
      linarith
    have h1 : 2 ≤ Real.exp 1 := by
      have := Real.add_one_le_exp 1
      linarith
    have h4 : 4 ≤ Real.exp (c * (D.steps false i).data.b) := by
      refine le_trans ?_ (Real.exp_le_exp.mpr h2)
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    rw [neg_mul, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h4
  rw [← hpb] at hM
  have hruns (v : ℝ) (hv : 0 ≤ v) (y : ((r.schedule H β R).grid hs false i).Y) :=
    lintegral_runs_le hprop ho hFm hM hq v hv y
  have hGm (v : ℝ) (y : ((r.schedule H β R).grid hs false i).Y) :=
    (GradInitialRemoval.measurable_removalTerm (D.steps false i).data hprop.normalized v y
      (projected K f i.castSucc) hFm).ennreal_ofReal
  -- the measurability of the reverse laws
  have haem (ν : Measure (Config ((r.schedule H β R).grid hs false i).Y n))
      (hν : ∀ᵐ V ∂ν, V ∈ chart r.t.τ) :
      AEMeasurable (((r.schedule H β R).grid hs false i).reverseJoint r.φ r.t
        (D.steps false i).data.b ((D.laws false).U i.castSucc) ((D.laws false).centres i)
        ((D.steps false i).data.weights ∅)) ν := by
    have h1 : AEMeasurable (((r.schedule H β R).grid hs false i).reverseJoint r.φ r.t
        (D.steps false i).data.b ((D.laws false).U i.castSucc) ((D.laws false).centres i)
        ((D.steps false i).data.weights ∅)) (ν.restrict (chart r.t.τ)) :=
      aemeasurable_restrict_of_measurable_subtype
        (CompactLaws.isOpen_chart _).measurableSet
        (Measure.measurable_of_measurable_coe _ hmeas)
    rwa [Measure.restrict_eq_self_of_ae_mem hν] at h1
  unfold Rcost
  dsimp only
  rw [← hpb, ← hU']
  refine ofReal_removalCost_le (D.steps false i).data r.φ r.t ((D.laws false).U i.castSucc)
    ((D.laws false).centres i) (projected K f i.castSucc) hw
    (D.b (i.val + 1 : ℕ)) U' haem hGm M (zero_le_one.trans hSa)
    (fun j => ?_) (fun v y hv => ?_) (fun E y => ?_)
  · obtain ⟨x, hx⟩ := (hprop.moving j).1
    refine le_trans (Finset.sum_le_sum fun y _ => ?_) (hsumS _ x)
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr hu.le))
    rw [siteDist_swap x y]
    exact_mod_cast Finset.le_sup (f := siteDist y) hx
  · rw [Gap.compactLaw_congr hUU, ← hbθ]
    refine (congrArg (fun m => lintegral m fun z => ENNReal.ofReal
      (GradInitialRemoval.removalTerm (D.steps false i).data v y (projected K f i.castSucc) z))
      (hjoint.symm.trans hlaw.symm)).trans_le ?_
    refine (lintegral_map (hGm v y)
      (HistorySiteOmission.measurable_finish hprop.normalized)).trans_le ?_
    exact hruns v hv y ∅
  · rw [Gap.omittedLaw_congr hUU, ← hbθ]
    refine (congrArg (fun m => lintegral m fun z => ENNReal.ofReal
      (GradInitialRemoval.removalTerm (D.steps false i).data u y (projected K f i.castSucc) z))
      (homJ E)).trans_le ?_
    exact hom _ hcoarse _ ((le_max_left _ _).trans hb) hprop hsmooth hrun
      (fun e q hq => hpass _ q hq) E _ (hGm u y) _ (hruns u hu.le y)

/-- P2:L3723, for all valid rules. -/
theorem proof : DelStepRemovalSum.Stmt := fun n L r hr =>
  of_reserved n L r hr hr.reserved

end SigmaModel.DelStepRemovalSum
