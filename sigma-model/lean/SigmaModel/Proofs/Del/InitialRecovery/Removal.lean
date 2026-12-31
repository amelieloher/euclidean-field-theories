module

public import SigmaModel.Proofs.Del.InitialRecovery.PathCost
public import SigmaModel.Proofs.Grad.InitialRemoval.Proof

/-!
# The removal cost at a site under every omission (e.grad.site, P2:L3633–3655)

The third conclusion of `GradInitialRemoval.Stmt` without the hypotheses `PathMaps` and
`Incoming`, which `l.del.initial` does not have. The penalties are positive from the chord `ε`
on, as p.cpt.omit needs. Adapted from `SigmaModel/Proofs/Grad/InitialRemoval/Proof.lean` of this
library.
-/

public section

namespace SigmaModel.DelInitialRecovery

open MeasureTheory Compact Grad Hist
open scoped ENNReal ContDiff

/-- The integrated site removal cost of the first change, uniformly in the omissions. -/
theorem omitted_site_cost (n : ℕ) (hn : 3 ≤ n) (tests : Tests) (hvalid : tests.Valid)
    (hres : ∀ s ≥ tests.ε, 0 < tests.B tests.δ s)
    (C c₀ cPath : ℝ) (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcP : 0 < cPath) (P : ℕ) :
    ∃ B b₀ : ℝ, 0 < B ∧ 1 ≤ b₀ ∧
    ∀ (R : ℕ), 3 ≤ R → ∀ [NeZero R] [LinearOrder (InitialLabel R)],
      CutoffGuards (R := R) (n := n) tests →
    ∀ h : StepData (Site R R) Empty (Site R R) (InitialLabel R) n, b₀ ≤ h.b →
      RuleProperties h C P c₀ cPath → RuleSmooth h C P → InitialStep h tests →
    ∀ f : Config (Site R R) n → ℂ,
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
    ∀ (u : ℝ), 0 ≤ u → ∀ (y : Site R R) (D : Finset (Site R R)),
      let U := initialEnergy h.b (fun q => h.Z ∅ (spinState q))
      Integrable (initialRemoval h u (some y) f) (omittedLaw tests h.b U D) ∧
      (∫ q, initialRemoval h u (some y) f q ∂omittedLaw tests h.b U D) ≤
        B / h.b * ∑ x, Real.exp (-u * siteDist y x) *
          ∫ q, complexSiteSq f q x ∂torusLaw h.b R R n := by
  obtain ⟨Bp, cp, b₁, hBp, hcp, hb₁, hcost⟩ :=
    prefix_path_cost n hn C c₀ cPath hC hc₀ hcP P
  obtain ⟨cOm, bOm, hcOm, -, hom⟩ :=
    historyInitialOmissionAssembly HistoryInitialKernel.proof HistorySiteOmission.proof
      CompactReservedBonds.proof n hn tests hvalid hres C P c₀ cPath hC hc₀ hcP
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  set B₁ := 4 * Bp * C with hB₁
  have hB₁0 : 0 < B₁ := by positivity
  refine ⟨B₁, max b₁ (max bOm (2 / cp)), hB₁0, hb₁.trans (le_max_left _ _), ?_⟩
  intro R hR _ _ hguard h hb rp rs hstep f hf u hu0 y D U
  have hb1 : b₁ ≤ h.b := (le_max_left _ _).trans hb
  have hbOm : bOm ≤ h.b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hb2 : 2 / cp ≤ h.b := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
  have hbpos : 0 < h.b := zero_lt_one.trans_le (hb₁.trans hb1)
  obtain ⟨-, hpaths, hch, -, -, -, hcut, -⟩ := id hstep
  have hblock : h.block = id := hstep.1
  have Fk := gradInitialFacts h HistoryNormalisation.proof hn hR hC hc₀ hcP rp rs hch
  obtain ⟨hfin, -, hw, -⟩ := HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcP R hR
    _ _ _ h rp rs ∅ MeasurableSet.empty
  obtain ⟨-, homit0, -, -, -⟩ := HistoryInitialKernel.proof n hn tests C P c₀ cPath
    hC hc₀ hcP R hR hguard h rp rs hstep
  have hfc : Continuous f := gradContinuous_of_smooth hf
  have hfm : Measurable f := hfc.measurable
  obtain ⟨M, hM⟩ := hfc.bounded_above_of_compact_support (HasCompactSupport.of_compactSpace f)
  have htfin : IsFiniteMeasure (torusLaw h.b R R n) := by
    refine ⟨lt_of_le_of_lt ?_ ENNReal.one_lt_top⟩
    unfold torusLaw normalize
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_le_one _
  set τ : Site R R → ℝ := fun x => ∫ q, complexSiteSq f q x ∂torusLaw h.b R R n with hτdef
  have hτ (x : Site R R) : 0 ≤ τ x := integral_nonneg fun q => gradSiteSq_nonneg f q x
  have hτi (x : Site R R) : Integrable (fun q => complexSiteSq f q x) (torusLaw h.b R R n) :=
    (gradSiteSq_continuous f hf x).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle (D : Finset (Site R R)) : h.omittedInputOn Set.univ D ≤ torusLaw h.b R R n :=
    (GradInitialRemoval.omittedInputOn_le h hcut D).trans homit0.le
  obtain ⟨o, hgood, hOcc, hPair, hPath, -⟩ := HistoryPrefixOrder.proof n hn C P c₀ cPath
    hC hc₀ hcP R hR _ _ _ h rp rs
  have hsingle (F : Finset (InitialLabel R × ℕ)) (t : ℕ) (ht : 1 ≤ t) (j : InitialLabel R) :
      (∫ z, ‖f z.1 - f z.2‖ ^ 2 ∂o.pairLaw h F t j) ≤
        Bp / h.b * Real.exp (-cp * h.b * (t - 1 : ℕ)) *
          ∑ x : Site R R, if h.block x ∈ (h.rules j).moving then τ x else 0 := by
    refine (hcost R hR _ _ _ h hb1 rp rs hpaths hch o hgood hOcc hPair hPath f hfm hf
      (fun x D => (hτi x).mono_measure (hle D)) F t ht j).trans ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_)
      (mul_nonneg (div_nonneg hBp.le hbpos.le) (Real.exp_pos _).le)
    split
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨D, rfl⟩
      exact integral_mono_measure (hle D) (.of_forall fun q => gradSiteSq_nonneg f q x) (hτi x)
    · exact le_rfl
  have hq : Real.exp (-cp * h.b) ≤ 1 / 4 := by
    have h2 : 2 ≤ cp * h.b := by
      have := (div_le_iff₀ hcp).mp hb2
      linarith
    have h1 : 2 ≤ Real.exp 1 := by
      have := Real.add_one_le_exp 1
      linarith
    have h4 : 4 ≤ Real.exp (cp * h.b) := by
      refine le_trans ?_ (Real.exp_le_exp.mpr h2)
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    rw [neg_mul, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h4
  set bound : ℝ := B₁ / h.b * ∑ x, Real.exp (-u * siteDist y x) * τ x with hbound
  have hbound0 : 0 ≤ bound :=
    mul_nonneg (div_nonneg hB₁0.le hbpos.le)
      (Finset.sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (hτ x))
  have hruns (F : Finset (InitialLabel R × ℕ)) :
      (∫⁻ z, ENNReal.ofReal (GradInitialRemoval.removalTerm h u y f (z.2.finish z.1))
        ∂h.runLaw F) ≤ ENNReal.ofReal bound := by
    have := (HistoryRunLaw.proof n hn C P c₀ cPath hC hc₀ hcP R hR _ _ _ h rp rs F).1
    refine (GradInitialRemoval.lintegral_removalTerm_le rp hgood hOcc hPair f hfm hM hu0 y F
      (div_nonneg hBp.le hbpos.le) hq τ hτ (hsingle F)).trans_eq (congrArg _ ?_)
    simp only [hbound, hB₁, hblock, id]
    ring
  have hmeas : Measurable (initialRemoval h u (some y) f) := by
    have := hfin
    exact (GradProjectionDirect.measurable_removal h rp.normalized hw u y f hfm).comp
      gradSpinState_measurable
  have h0 (q : Config (Site R R) n) : 0 ≤ initialRemoval h u (some y) f q :=
    gradInitialRemoval_nonneg h u (some y) f q
  have hl := GradInitialRemoval.lintegral_initialRemoval_le h Fk rp.normalized
    (omittedLaw tests h.b U D) _ hcOm.le hbpos.le (hom R hR hguard h hbOm rp rs hstep D)
    u y f hfm hruns
  refine ⟨⟨hmeas.aestronglyMeasurable, ?_⟩, ?_⟩
  · exact (hasFiniteIntegral_iff_ofReal (.of_forall h0)).2 (hl.trans_lt ENNReal.ofReal_lt_top)
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hmeas.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hbound0 hl

end SigmaModel.DelInitialRecovery
