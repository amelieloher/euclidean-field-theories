module

public import SigmaModel.Proofs.Grad.ProjectionDirect.Laws

/-!
# GradProjectionDirect: the removal forms under the coarse law
P2:L3499–3503, L3553. The removal form of the average is measurable in the coarse
field through the reverse kernel, and bounded on the support of the coarse law.
Only this is used; no measurability of the centres off the chart is needed.
-/

public section

namespace SigmaModel.GradProjectionDirect

open MeasureTheory ProbabilityTheory Set Compact Stiff Hist Grad
open SigmaModel.HistoryRegularIntegral
open scoped ENNReal

noncomputable section

variable {g : Grid} {d : ℕ} [LinearOrder g.TestLabel] {D : ConditionalData g d}
  {h : StepData g.X g.Y g.Y g.TestLabel (d+1)} {θ : ℝ} {alloc : Allocation g}
  {C α c₀ cPath : ℝ} {P sStar : ℕ}

/-- A cut energy below `3T` bounds every chord by `(8T)^(1/p)`. -/
private theorem chord_le_of_cut {R n : ℕ} [NeZero R] {t : Tests} (ht : t.Valid)
    {q : Config (Site R R) n} (hq : Ecut t.rate q < 3 * t.T) (e : Bond R) :
    chord q e ≤ (8 * t.T) ^ (1 / Compact.p) := by
  have hT : 0 < t.T := ht.2.2.2.2.2.2.2.1
  have hp : (0 : ℝ) < Compact.p := by norm_num [Compact.p]
  have h0 : bondDistance e.1 e = 0 := by simp [bondDistance, siteDist]
  have h1 : chord q e ^ Compact.p ≤ weightedEnergy t.rate q e.1 := by
    unfold weightedEnergy
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun e' _ =>
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (norm_nonneg _) _))
      (Finset.mem_univ e))
    simp only [h0, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
    rfl
  have h2 : weightedEnergy t.rate q e.1 ≤ Ecut t.rate q :=
    le_ciSup (Finite.bddAbove_range _) e.1
  have h3 : chord q e ^ Compact.p ≤ 8 * t.T := by linarith
  have hc : 0 ≤ chord q e := norm_nonneg _
  have h4 : (chord q e ^ Compact.p) ^ (1 / Compact.p) ≤ (8 * t.T) ^ (1 / Compact.p) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hc _) h3 (one_div_nonneg.2 hp.le)
  rwa [one_div, Real.rpow_rpow_inv hc hp.ne', ← one_div] at h4

/-- The removal form of one block, averaged over the residual law, is integrable under the
coarse law. -/
theorem integrable_residual_removal (hd : 2 ≤ d)
    (hin : GradObservationInput D h θ alloc C α c₀ cPath P sStar)
    (u₀ : ℝ) (hu₀ : 0 ≤ u₀) (f : Config g.X (d+1) → ℂ) (hf : Measurable f)
    (hfs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart (chart D.tests.τ)))
    (o : g.Y) :
    Integrable (fun V => residualRemoval D h u₀ (some o) f V)
      (compactLaw D.tests (D.b*θ) (D.output θ)) := by
  have F := historyFacts hd hin
  have := F.finite
  have hUs := (regularData hd hin).smoothU
  have hSs := (regularData hd hin).smoothS
  obtain ⟨-, hκm, -⟩ := observation_laws hd hin
  obtain ⟨hg, -, hθ1, -, hb, hZ, hgf, hgc, hprop, hsm, -, -, hstep, -⟩ := id hin
  obtain ⟨-, -, -, hchart, -, -, -, -, -, -, -, hmargin, -⟩ := hstep
  have : NeZero g.coarse := g.coarse_pos
  have ht : D.tests.Valid := hgf.1
  have hτ : 0 < D.tests.τ := ht.2.2.2.2.1
  have hp : (0 : ℝ) < Compact.p := by norm_num [Compact.p]
  set μ := compactLaw D.tests (D.b*θ) (D.output θ) with hμ
  set Φ : State g.X g.Y (d+1) → ℝ := fun r => historyRemoval h u₀ (some o) f r with hΦ
  have hΦm : Measurable Φ := measurable_removal h hprop.normalized F.weight u₀ o f hf
  have hΦ0 (r) : 0 ≤ Φ r := by
    change 0 ≤ historyRemoval h u₀ (some o) f r
    unfold historyRemoval StepData.form
    refine integral_nonneg fun γ => Finset.sum_nonneg fun j _ => ?_
    split
    · exact le_rfl
    · exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  -- measurability through the reverse kernel
  have hrev (V : Config g.Y (d+1)) :
      (∫⁻ y, ENNReal.ofReal (Φ y.1)
        ∂g.reverseJoint D.φ D.tests D.b D.incoming.U D.centres (h.weights ∅) V) =
      ∫⁻ q, ENNReal.ofReal (Φ (q, V)) ∂compactResidual D V := by
    have hj : Measurable (fun q => (h.weights ∅).joint (q, V)) :=
      (HistoryObservationKernel.measurable_joint (h.weights ∅) F.weight).comp
        measurable_prodMk_right
    have hm : Measurable (fun y : State g.X g.Y (d+1) × h.Collection =>
        ENNReal.ofReal (Φ y.1)) := (hΦm.comp measurable_fst).ennreal_ofReal
    have hc : g.conditionalFine D.φ D.tests D.b D.incoming.U D.centres (h.weights ∅).Z V =
        compactResidual D V := by
      unfold compactResidual
      rw [hZ]
      rfl
    unfold Grid.reverseJoint
    rw [Measure.lintegral_bind hj.aemeasurable hm.aemeasurable, hc]
    refine lintegral_congr_ae ((ae_chart_residual (D := D) V).mono fun q hq => ?_)
    have hr : ((q, V) : State g.X g.Y (d+1)) ∈ h.chart := by
      rw [hchart]
      exact hq
    have : IsProbabilityMeasure ((h.weights ∅).law (q, V)) := (F.law _ hr).2.1
    change ∫⁻ y, ENNReal.ofReal (Φ y.1)
      ∂((h.weights ∅).law (q, V)).map (fun γ => ((q, V), γ)) = ENNReal.ofReal (Φ (q, V))
    rw [lintegral_map hm measurable_prodMk_left]
    change ∫⁻ _, ENNReal.ofReal (Φ (q, V)) ∂((h.weights ∅).law (q, V)) = _
    rw [lintegral_const, measure_univ, mul_one]
  have hres (V : Config g.Y (d+1)) : residualRemoval D h u₀ (some o) f V =
      (∫⁻ q, ENNReal.ofReal (Φ (q, V)) ∂compactResidual D V).toReal :=
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun q => hΦ0 (q, V))
      (hΦm.comp measurable_prodMk_right).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun V => residualRemoval D h u₀ (some o) f V) μ := by
    have h1 : AEMeasurable (fun V => ∫⁻ y, ENNReal.ofReal (Φ y.1)
        ∂g.reverseJoint D.φ D.tests D.b D.incoming.U D.centres (h.weights ∅) V) μ :=
      (Measure.measurable_lintegral (hΦm.comp measurable_fst).ennreal_ofReal
        ).comp_aemeasurable hκm
    refine (h1.ennreal_toReal.congr (.of_forall fun V => ?_)).aestronglyMeasurable
    dsimp only
    rw [hres V, hrev V]
  -- the support of the coarse law
  set ρ : ℝ := (8 * D.tests.T) ^ (1 / Compact.p) with hρ
  have hρτ : ρ < D.tests.τ := by
    have hT : 0 < D.tests.T := ht.2.2.2.2.2.2.2.1
    have h1 := Real.rpow_lt_rpow (by positivity) hgc.2.1 (one_div_pos.2 hp)
    rwa [one_div, Real.rpow_rpow_inv hτ.le hp.ne', ← one_div] at h1
  set K' : Set (Config g.Y (d+1)) := {V | ∀ e, chord V e ≤ ρ} with hK'
  have hK'c : IsClosed K' := by
    have he : K' = ⋂ e, {V | chord V e ≤ ρ} := by
      ext V
      simp [hK']
    rw [he]
    refine isClosed_iInter fun e => isClosed_le ?_ continuous_const
    unfold chord
    exact ((continuous_subtype_val.comp (continuous_apply _)).sub
      (continuous_subtype_val.comp (continuous_apply _))).norm
  have hK's : K' ⊆ chart D.tests.τ := fun V hV e => (hV e).trans_lt hρτ
  have hSc : ContinuousOn (fun V x => (D.centres V x : Amb (d+1))) (chart D.tests.τ) := by
    have h1 : ContinuousOn (fun V : Config g.Y (d+1) => normalizedExtension
        (fun V x => (D.centres V x : Amb (d+1))) (fun y => (V y : Amb (d+1))))
        (chart D.tests.τ) :=
      hSs.continuousOn.comp (continuous_pi fun y =>
        continuous_subtype_val.comp (continuous_apply y)).continuousOn
        (fun V hV => CompactMinimumTools.chart_ambient_coe _ hV)
    exact h1.congr fun V _ => (CompactMinimumTools.normalizedExtension_coe
      (fun V x => (D.centres V x : Amb (d+1))) V).symm
  set S : Set (State g.X g.Y (d+1)) := univ ×ˢ K' with hS
  set K : Set (State g.X g.Y (d+1)) :=
    S ∩ ⋂ x : g.X, {r | r ∈ S ∧ residualChord r.1 (D.centres r.2) x ≤ 2 * D.tests.σ}
    with hK
  have hScl : IsClosed S := isClosed_univ.prod hK'c
  have hKc : IsCompact K := by
    refine (hScl.inter (isClosed_iInter fun x => ?_)).isCompact
    refine hScl.isClosed_le ?_ continuousOn_const
    unfold residualChord
    refine ContinuousOn.norm (ContinuousOn.sub ?_ ?_)
    · exact (continuous_subtype_val.comp
        ((continuous_apply x).comp continuous_fst)).continuousOn
    · exact (continuous_apply x).comp_continuousOn
        (hSc.comp continuous_snd.continuousOn fun r hr => hK's hr.2)
  have hKs : K ⊆ h.chart := by
    intro r hr
    have hV : r.2 ∈ chart D.tests.τ := hK's hr.1.2
    have h1 := (hmargin r.2 hV r.1 fun x => (mem_iInter.1 hr.2 x).2).1
    rw [hchart]
    exact fun e => (h1 e).trans (by linarith)
  have hfc : ContinuousOn f (Prod.fst '' h.chart) := by
    have h1 : ContinuousOn (fun q : Config g.X (d+1) => normalizedExtension f
        (fun x => (q x : Amb (d+1)))) (chart D.tests.τ) :=
      hfs.continuousOn.comp (continuous_pi fun x =>
        continuous_subtype_val.comp (continuous_apply x)).continuousOn
        (fun q hq => CompactMinimumTools.chart_ambient_coe _ hq)
    refine (h1.congr fun q _ => (CompactMinimumTools.normalizedExtension_coe _ q).symm).mono ?_
    rintro q ⟨r, hr, rfl⟩
    rw [hchart] at hr
    exact hr
  obtain ⟨M, hM⟩ := removal_bounded h hprop hsm (fun r hr => (F.law r hr).2) u₀ hu₀ o f hfc
    K hKc hKs
  -- the coarse law
  have hUc : ContinuousOn (D.output θ) (chart D.tests.τ) := by
    have hbθ := HistoryObservationKernel.proof_of HistoryNormalisation.proof
      HistoryJointLaw.proof HistoryRegularIntegral.proof
    obtain ⟨hC, hb1, hc₀, hcPath⟩ := hprop.positive
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hstep', -⟩ := id hin
    obtain ⟨-, hφ, hθ1', hθ2, -⟩ := id hin
    have h1 := (hbθ (d+1) (by omega) D.φ hφ D.tests C P c₀ cPath hC hc₀ hcPath g hg hgf hgc
      h hprop hsm D.incoming.U D.centres θ alloc hθ1' hθ2 hstep' hSs).2.2.2.1
    have hout : g.nextEnergy D.φ D.tests h.b (h.b*θ) D.incoming.U D.centres (h.Z ∅) =
        D.output θ := by
      unfold ConditionalData.output
      rw [hb, hZ, mul_comm θ h.b]
    rw [hout] at h1
    have h2 : ContinuousOn (fun q : Config g.Y (d+1) => normalizedExtension (D.output θ)
        (fun y => (q y : Amb (d+1)))) (chart D.tests.τ) :=
      h1.continuousOn.comp (continuous_pi fun y =>
        continuous_subtype_val.comp (continuous_apply y)).continuousOn
        (fun q hq => CompactMinimumTools.chart_ambient_coe _ hq)
    exact h2.congr fun q _ => (CompactMinimumTools.normalizedExtension_coe _ q).symm
  have hbθ : 0 < D.b*θ :=
    mul_pos (hb ▸ zero_lt_one.trans_le hprop.positive.2.1) (by linarith)
  obtain ⟨-, -, -, hprob, hμae, -⟩ := CompactLawGuards.proof (d+1) g.coarse (by omega) hg.1
    D.tests ht hgc.2.1 hgc.2.2 (D.b*θ) (D.output θ) hbθ hUc
  have : IsProbabilityMeasure μ := hprob
  refine Integrable.of_bound hmeas M (hμae.mono fun V hV => ?_)
  have hVK : V ∈ K' := fun e => chord_le_of_cut ht hV.2 e
  change ‖∫ q, Φ (q, V) ∂compactResidual D V‖ ≤ M
  rw [Real.norm_of_nonneg (integral_nonneg fun q => hΦ0 (q, V))]
  obtain ⟨-, -, hpV⟩ := residual_facts hd hin V hV.1
  have hae : ∀ᵐ q ∂compactResidual D V, Φ (q, V) ≤ M := by
    refine (ae_residual_chord hd hin V hV.1).mono fun q hq => hM _ ?_
    exact ⟨⟨mem_univ _, hVK⟩, mem_iInter.2 fun x => ⟨⟨mem_univ _, hVK⟩, hq x⟩⟩
  refine (integral_mono_of_nonneg (.of_forall fun q => hΦ0 (q, V)) (integrable_const M)
    hae).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

end

end SigmaModel.GradProjectionDirect
