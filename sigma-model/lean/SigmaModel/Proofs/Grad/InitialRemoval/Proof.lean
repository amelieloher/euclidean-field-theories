module

public import SigmaModel.Proofs.Grad.InitialRemoval.Runs
public import SigmaModel.Statements.Grad.InitialGradientTools
public import SigmaModel.Statements.Hist.OmissionAssembly
public import SigmaModel.Proofs.Grad.PrefixPath.Cost
public import SigmaModel.Proofs.Grad.ProjectionDirect.Removal
public import SigmaModel.Proofs.Hist.PrefixOrder.Proof
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.RunLaw.Proof
public import SigmaModel.Proofs.Hist.EndKernels.Closed.HistoryInitialKernel
public import SigmaModel.Proofs.Hist.Omission.Closed.HistorySiteOmission
public import SigmaModel.Proofs.Compact.Transfer.Reserved

/-!
# `GradInitialRemoval` (l.grad.initial, Step 2)

Target: `GradInitialRemoval.Stmt`, P2:L3617–3618 and L3640–3650: the removal forms of the
initial cutoffs are integrable, their total cost is at most `B E_f / β`, and every site cost,
with any omissions, is at most `B / β` times the exponentially weighted energy at the site.

The integral against an omitted output law is that of the history joint law, which p.cpt.omit
bounds by the runs with imposed successes (P2:L3644). Each run is bounded by the costs of the
single failures (`GradPrefixPathCost`, Step 1), whose omitted input laws are all dominated by
the torus law at the initial step. Unit weights are the weights at rate zero.
-/

public section

namespace SigmaModel

open MeasureTheory Compact Grad Hist
open scoped ENNReal

namespace GradInitialRemoval

section Terms

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (h : StepData X Y (Site R R) J n)

/-- The removal form at a block, as the integral of the removal sum. -/
theorem historyRemoval_eq (u : ℝ) (y : Site R R) (f : Config X n → ℂ) (r : State X Y n) :
    historyRemoval h u (some y) f r = ∫ γ, removalTerm h u y f (r, γ) ∂h.π ∅ r := by
  classical
  unfold historyRemoval StepData.form
  refine integral_congr_ae (.of_forall fun γ => ?_)
  change (∑ j ∈ members γ, _) = ∑ j, _
  unfold members
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases hj : γ j with a | g
  · simp [hj]
  · simp [hj, historyTest]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_removalTerm (hnorm : ∀ j, (h.rules j).Normalized) (u : ℝ) (y : Site R R)
    (f : Config X n → ℂ) (hf : Measurable f) : Measurable (removalTerm h u y f) := by
  classical
  have hT : Measurable
      (Sum.elim (fun _ : Unit => (0 : ℝ)) (spatialWeight h y u)) :=
    measurable_const.sumElim
      (HistoryInverseEnergy.bounded_spatialWeight (d := h) y u).measurable
  have hF : Measurable fun z : State X Y n × h.Collection => f (Collection.undo z.2 z.1).1 :=
    hf.comp (HistorySiteOmission.measurable_collection_undo hnorm).fst
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  refine (hT.comp ((measurable_pi_apply j).comp measurable_snd)).mul ?_
  exact ((hF.sub (hF.comp (measurable_fst.prodMk
    ((HistoryInverseEnergy.measurable_erase (d := h) j).comp measurable_snd)))).norm).pow_const 2

end Terms

section Initial

variable {R n : ℕ} [NeZero R] [LinearOrder (InitialLabel R)]
  (h : StepData (Site R R) Empty (Site R R) (InitialLabel R) n)

/-- With no omission the omitted joint law is the joint law. -/
theorem omittedJoint_initial_empty (tests : Tests) :
    h.omittedJoint (initialCutoffLabels ∅) {r | r.1 ∈ badOutput tests ∅} = h.jointLaw := by
  have he : {r : State (Site R R) Empty n | r.1 ∈ badOutput tests ∅} = Set.univ :=
    Set.eq_univ_of_forall fun r x hx => absurd hx (Finset.notMem_empty x)
  rw [he]
  unfold StepData.omittedJoint StepData.jointLaw
  classical
  simp only [initialCutoffLabels, Finset.image_empty, Finset.sdiff_empty]
  refine congrArg _ (funext fun z => congrArg ENNReal.ofReal
    (if_congr (Iff.of_eq (congrArg (z.1 ∈ ·) (Set.inter_univ _))) rfl rfl))

omit [LinearOrder (InitialLabel R)] in
/-- With unit cutoffs every omitted input law is dominated by the one without omission. -/
theorem omittedInputOn_le (hcut : ∀ z r, h.cutoff z r = 1) (D : Finset (Site R R)) :
    h.omittedInputOn Set.univ D ≤ h.omittedInputOn Set.univ ∅ := by
  classical
  unfold StepData.omittedInputOn StepData.omittedInput
  rw [Measure.restrict_univ, Measure.restrict_univ]
  refine Measure.map_mono (withDensity_mono (.of_forall fun r => ?_)) measurable_fst
  refine ENNReal.ofReal_le_ofReal ?_
  split
  · have hZ : 0 ≤ ∫ r, h.inWeight r ∂h.area := by
      refine integral_nonneg fun s => ?_
      unfold StepData.inWeight
      split
      · exact mul_nonneg (Real.exp_pos _).le
          (Finset.prod_nonneg fun z _ => by rw [hcut]; exact zero_le_one)
      · exact le_rfl
    refine div_le_div_of_nonneg_right ?_ hZ
    simp only [hcut, lt_self_iff_false, ite_false, Finset.notMem_empty, Finset.prod_const_one,
      mul_one]
    refine mul_le_of_le_one_right (Real.exp_pos _).le (Finset.prod_le_one₀ (fun x _ => ?_)
      fun x _ => ?_)
    all_goals split <;> norm_num
  · exact le_rfl

/-- The integral of a removal form against an output law with `m` omitted cutoffs. -/
theorem lintegral_initialRemoval_le (Fk : GradInitialFacts h)
    (hnorm : ∀ j, (h.rules j).Normalized)
    (ν : Measure (Config (Site R R) n)) (μ : Measure (Config (Site R R) n)) {c : ℝ} {m : ℕ}
    (hc : 0 ≤ c) (hb : 0 ≤ h.b)
    (hom : OmissionBounds h (ν.bind (gradInitialKernel h)) μ c m)
    (u : ℝ) (y : Site R R) (f : Config (Site R R) n → ℂ) (hf : Measurable f) {A : ℝ≥0∞}
    (hruns : ∀ F : Finset (InitialLabel R × ℕ),
      (∫⁻ z, ENNReal.ofReal (removalTerm h u y f (z.2.finish z.1)) ∂h.runLaw F) ≤ A) :
    (∫⁻ q, ENNReal.ofReal (initialRemoval h u (some y) f q) ∂ν) ≤ A := by
  set G : State (Site R R) Empty n × h.Collection → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (removalTerm h u y f z) with hG
  have hGm : Measurable G := (measurable_removalTerm h hnorm u y f hf).ennreal_ofReal
  have h1 : (∫⁻ q, ENNReal.ofReal (initialRemoval h u (some y) f q) ∂ν) ≤
      ∫⁻ z, G z ∂ν.bind (gradInitialKernel h) := by
    rw [Measure.lintegral_bind Fk.kernel.aemeasurable hGm.aemeasurable]
    refine lintegral_mono fun q => ?_
    have he : (∫⁻ z, G z ∂gradInitialKernel h q) =
        ∫⁻ γ, G (spinState q, γ) ∂h.π ∅ (spinState q) := by
      unfold gradInitialKernel HistoryWeights.joint
      rw [lintegral_map hGm measurable_prodMk_left]
      rfl
    rw [he]
    unfold initialRemoval
    rw [historyRemoval_eq]
    by_cases hi : Integrable (fun γ => removalTerm h u y f (spinState q, γ))
        (h.π ∅ (spinState q))
    · rw [ofReal_integral_eq_lintegral_ofReal hi
        (.of_forall fun _ => removalTerm_nonneg _ _ _ _ _)]
    · rw [integral_undef hi, ENNReal.ofReal_zero]
      exact zero_le
  have hexp : Real.exp (-c * h.b * m) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have := mul_nonneg (mul_nonneg hc hb) (Nat.cast_nonneg (α := ℝ) m)
    linarith
  refine h1.trans ((hom.1 G hGm).trans ?_)
  exact (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr hexp)).trans
    (iSup_le hruns)

end Initial

/-- P2:L3617–3618, L3640–3650. -/
theorem proof : GradInitialRemoval.Stmt := by
  intro n hn tests hres C α c₀ cPath u₀ hC _ hc₀ hcP hu _ P sStar
  by_cases hvalid : tests.Valid
  swap
  · exact ⟨1, 1, one_pos, le_rfl, fun R _ _ _ h _ hin => absurd hin.1.1 hvalid⟩
  obtain ⟨Bp, cp, b₁, hBp, hcp, hb₁, hcost⟩ :=
    GradPrefixPathCost.proof n hn C c₀ cPath hC hc₀ hcP P
  obtain ⟨cOm, bOm, hcOm, -, hom⟩ :=
    historyInitialOmissionAssembly HistoryInitialKernel.proof HistorySiteOmission.proof
      CompactReservedBonds.proof n hn tests hvalid hres C P c₀ cPath hC hc₀ hcP
  obtain ⟨K, hK, hsumK⟩ := gradTorusExpSum hu
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  set B₁ := 4 * Bp * C with hB₁
  have hB₁0 : 0 < B₁ := by positivity
  refine ⟨B₁ * (1 + K), max b₁ (max bOm (2 / cp)), by positivity,
    hb₁.trans (le_max_left _ _), ?_⟩
  intro R hR _ _ h hb hin f hf U Rcost
  obtain ⟨hguard, hstep, rp, rs, -, hmaps⟩ := hin
  have hb1 : b₁ ≤ h.b := (le_max_left _ _).trans hb
  have hbOm : bOm ≤ h.b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hb2 : 2 / cp ≤ h.b := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
  have hbpos : 0 < h.b := zero_lt_one.trans_le (hb₁.trans hb1)
  obtain ⟨-, hpaths, hch, -, -, -, hcut, -⟩ := id hstep
  have hblock : h.block = id := hstep.1
  have Fk := gradInitialFacts h HistoryNormalisation.proof hn hR hC hc₀ hcP rp rs hch
  obtain ⟨hfin, -, hw, -⟩ := HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcP R hR
    _ _ _ h rp rs ∅ MeasurableSet.empty
  obtain ⟨-, homit0, -, hbind, hlast⟩ := HistoryInitialKernel.proof n hn tests C P c₀ cPath
    hC hc₀ hcP R hR hguard h rp rs hstep
  -- the test function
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
  -- Step 1 at the initial step
  have hle (D : Finset (Site R R)) : h.omittedInputOn Set.univ D ≤ torusLaw h.b R R n :=
    (omittedInputOn_le h hcut D).trans homit0.le
  obtain ⟨o, hgood, hOcc, hPair, hPath, -⟩ := HistoryPrefixOrder.proof n hn C P c₀ cPath
    hC hc₀ hcP R hR _ _ _ h rp rs
  have hfs : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension f)
      (ambientChart (Prod.fst '' h.chart)) := by
    rw [hch, Set.image_univ_of_surjective fun q => ⟨(q, noObservation), rfl⟩]
    exact hf
  have hsingle (F : Finset (InitialLabel R × ℕ)) (t : ℕ) (ht : 1 ≤ t) (j : InitialLabel R) :
      (∫ z, ‖f z.1 - f z.2‖ ^ 2 ∂o.pairLaw h F t j) ≤
        Bp / h.b * Real.exp (-cp * h.b * (t - 1 : ℕ)) *
          ∑ x : Site R R, if h.block x ∈ (h.rules j).moving then τ x else 0 := by
    refine (hcost R hR _ _ _ h hb1 rp rs hpaths hmaps o hgood hOcc hPair hPath Set.univ
      MeasurableSet.univ (Set.subset_univ _) f hfm hfs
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
  -- the runs
  set bound : ℝ → Site R R → ℝ :=
    fun u y => B₁ / h.b * ∑ x, Real.exp (-u * siteDist y x) * τ x with hbound
  have hbound0 (u : ℝ) (y : Site R R) : 0 ≤ bound u y :=
    mul_nonneg (div_nonneg hB₁0.le hbpos.le)
      (Finset.sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (hτ x))
  have hruns (u : ℝ) (hu0 : 0 ≤ u) (y : Site R R) (F : Finset (InitialLabel R × ℕ)) :
      (∫⁻ z, ENNReal.ofReal (removalTerm h u y f (z.2.finish z.1)) ∂h.runLaw F) ≤
        ENNReal.ofReal (bound u y) := by
    have := (HistoryRunLaw.proof n hn C P c₀ cPath hC hc₀ hcP R hR _ _ _ h rp rs F).1
    refine (lintegral_removalTerm_le rp hgood hOcc hPair f hfm hM hu0 y F
      (div_nonneg hBp.le hbpos.le) hq τ hτ (hsingle F)).trans_eq (congrArg _ ?_)
    simp only [hbound, hB₁, hblock, id]
    ring
  -- every output law with omissions
  have hlaw (ν : Measure (Config (Site R R) n)) (m : ℕ)
      (hν : OmissionBounds h (ν.bind (gradInitialKernel h)) (torusLaw h.b R R n) cOm m)
      (u : ℝ) (hu0 : 0 ≤ u) (y : Site R R) :
      Integrable (initialRemoval h u (some y) f) ν ∧
        (∫ q, initialRemoval h u (some y) f q ∂ν) ≤ bound u y := by
    have hmeas : Measurable (initialRemoval h u (some y) f) := by
      have := hfin
      exact (GradProjectionDirect.measurable_removal h rp.normalized hw u y f hfm).comp
        gradSpinState_measurable
    have h0 (q : Config (Site R R) n) : 0 ≤ initialRemoval h u (some y) f q :=
      gradInitialRemoval_nonneg h u (some y) f q
    have hl := lintegral_initialRemoval_le h Fk rp.normalized ν _ hcOm.le hbpos.le hν u y f hfm
      (hruns u hu0 y)
    refine ⟨⟨hmeas.aestronglyMeasurable, ?_⟩, ?_⟩
    · exact (hasFiniteIntegral_iff_ofReal (.of_forall h0)).2
        (hl.trans_lt ENNReal.ofReal_lt_top)
    · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hmeas.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal (hbound0 u y) hl
  have homit (D : Finset (Site R R)) := hom R hR hguard h hbOm rp rs hstep D
  have hcompact : OmissionBounds h ((compactLaw tests h.b U).bind (gradInitialKernel h))
      (torusLaw h.b R R n) cOm (∅ : Finset (Site R R)).card := by
    have he : (compactLaw tests h.b U).bind (gradInitialKernel h) =
        (omittedLaw tests h.b U ∅).bind (gradInitialKernel h) := by
      have h1 : h.jointLaw = (compactLaw tests h.b U).bind (gradInitialKernel h) := hbind
      have h2 : (omittedLaw tests h.b U ∅).bind (gradInitialKernel h) =
          h.omittedJoint (initialCutoffLabels ∅) {r | r.1 ∈ badOutput tests ∅} := hlast ∅
      rw [← h1, h2, omittedJoint_initial_empty]
    rw [he]
    exact homit ∅
  have hunit : Rcost none = initialRemoval h 0 (some 0) f := by
    funext q
    have he : (fun _ : h.Word => (1 : ℝ)) = spatialWeight h 0 0 := by
      funext g
      simp [spatialWeight]
    change h.form ∅ (spinState q) (fun _ => 1) _ =
      h.form ∅ (spinState q) (spatialWeight h 0 0) _
    rw [he]
  have hsite (y : Site R R) : sSup (Set.range fun D : Finset (Site R R) =>
      ∫ q, Rcost (some y) q ∂omittedLaw tests h.b U D) ≤ bound u₀ y := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨D, rfl⟩
    exact (hlaw _ _ (homit D) u₀ hu.le y).2
  have henergy : microscopicEnergy h.b f = ∑ x, τ x :=
    integral_finsetSum _ fun x _ => hτi x
  have hsum0 : 0 ≤ ∑ x, τ x := Finset.sum_nonneg fun x _ => hτ x
  refine ⟨⟨?_, fun y D => (hlaw _ _ (homit D) u₀ hu.le y).1⟩, ?_, fun y => ?_⟩
  · rw [hunit]
    exact (hlaw _ _ hcompact 0 le_rfl 0).1
  · have hnone : (∫ q, Rcost none q ∂compactLaw tests h.b U) ≤ B₁ / h.b * ∑ x, τ x := by
      rw [hunit]
      refine (hlaw _ _ hcompact 0 le_rfl 0).2.trans_eq ?_
      simp [hbound]
    have hsites : (∑ y, sSup (Set.range fun D : Finset (Site R R) =>
        ∫ q, Rcost (some y) q ∂omittedLaw tests h.b U D)) ≤
          B₁ / h.b * (K * ∑ x, τ x) := by
      refine (Finset.sum_le_sum fun y _ => hsite y).trans ?_
      simp only [hbound]
      rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum (a := K)]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_)
        (div_nonneg hB₁0.le hbpos.le)
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hsumK R x) (hτ x)
    unfold removalCost
    refine (add_le_add hnone hsites).trans_eq ?_
    rw [henergy]
    ring
  · refine (hsite y).trans ?_
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hbpos.le)
      (Finset.sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (hτ x))
    exact le_mul_of_one_le_right hB₁0.le (by linarith)

end GradInitialRemoval

end SigmaModel
