module

public import SigmaModel.Proofs.Cal.ScalarRelative.Initial
public import SigmaModel.Proofs.Cal.RelativeTail.Lp
public import SigmaModel.Proofs.Hist.ObservationKernel.Tools

/-!
# History removal for CalScalarShort, P2:L5025–5029

Keep the endpoint and its undone field on one probability space. Only the first history
moment is needed for an exponential bound on the probability that an individual spin moves.
-/

public section

namespace SigmaModel.CalScalarShort

open Compact Stiff Cal Hist MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

private theorem exp_error (B c : ℝ) (hB : 0 < B) (hc : 0 < c) (p : ℝ≥0)
    (hp : 0 < p) (b : ℝ) (hb : 0 < b) :
    2*(B*Real.exp (-c*b))^(1/(p : ℝ)) ≤ (2*B^(1/(p : ℝ))*(p : ℝ)/c)/b := by
  have hp' : (0 : ℝ) < p := hp
  have hcb : 0 < c*b/(p : ℝ) := by positivity
  have he : Real.exp (-c*b)^(1/(p : ℝ)) = (Real.exp (c*b/(p : ℝ)))⁻¹ := by
    rw [← Real.exp_mul, ← Real.exp_neg]
    congr 1
    ring
  rw [Real.mul_rpow hB.le (Real.exp_nonneg _), he]
  have h := inv_le_inv₀ (Real.exp_pos (c*b/(p : ℝ))) hcb
  have h' := h.mpr ((le_add_of_nonneg_left zero_le_one : c*b/(p : ℝ) ≤ 1+c*b/(p : ℝ)).trans
    (by simpa only [add_comm] using Real.add_one_le_exp (c*b/(p : ℝ))))
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left h' (by positivity)).trans_eq ?_
  field_simp

private theorem undo_fibre_joint {g : Grid} {n : ℕ} [LinearOrder g.TestLabel]
    {d : StepData g.X g.Y g.Y g.TestLabel n} {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hn : 3 ≤ n) (hg : g.Legal) (hd : RuleProperties d C P c₀ cPath)
    (hsm : RuleSmooth d C P) (V : Config g.Y n) (ν : Measure (Config g.X n))
    [IsProbabilityMeasure ν] (hc : ∀ᵐ q ∂ν, (q,V) ∈ d.chart)
    {ε : ℝ} (hM : ∀ᵐ q ∂ν, ∀ x : g.Y, d.moment ∅ (q,V) x 1 ≤ ε) :
    let J := ν.bind fun q => (d.weights ∅).joint (q,V)
    let f := fun z : State g.X g.Y n × d.Collection => z.1.1
    let f' := fun z : State g.X g.Y n × d.Collection => (d.weights ∅).undo z.1 z.2
    Measurable f' ∧ J.map f = ν ∧ IsProbabilityMeasure J ∧
      ∀ x, J {z | f' z x ≠ f z x} ≤ ENNReal.ofReal ε := by
  intro J f f'
  have hnorm := HistoryNormalisation.proof n hn C P c₀ cPath hd.positive.1
    hd.positive.2.2.1 hd.positive.2.2.2 g.coarse hg.1 g.X g.Y g.TestLabel
    d hd hsm ∅ MeasurableSet.empty
  obtain ⟨hfin, -, hw, hu, -, hfib⟩ := hnorm
  have := hfin
  have hκ : Measurable (fun q : Config g.X n => (d.weights ∅).joint (q,V)) :=
    (HistoryObservationKernel.measurable_joint _ hw).comp measurable_prodMk_right
  have hf : Measurable f := measurable_fst.fst
  have hp : J.map f = ν := by
    ext A hA
    rw [Measure.map_apply hf hA]
    change (ν.bind _ ) (f ⁻¹' A) = _
    rw [Measure.bind_apply (hf hA) hκ.aemeasurable, ← lintegral_indicator_one hA]
    refine lintegral_congr_ae (hc.mono fun q hq => ?_)
    exact HistoryObservationKernel.joint_preimage_fst _ (q,V) (hfib (q,V) hq).2.2.1
      (measurable_fst hA)
  have hprob : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mp (hp.symm ▸ inferInstance)
  refine ⟨hu, hp, hprob, fun x => ?_⟩
  let A : Set (State g.X g.Y n × d.Collection) := {z | f' z x ≠ f z x}
  have hA : MeasurableSet A := (measurableSet_eq_fun
    ((measurable_pi_apply x).comp hu) ((measurable_pi_apply x).comp hf)).compl
  change (ν.bind _) A ≤ _
  rw [Measure.bind_apply hA hκ.aemeasurable]
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal ε) ?_).trans_eq (by simp)
  filter_upwards [hc, hM] with q hq hm
  have hS : MeasurableSet {u : Config g.X n | u x ≠ q x} :=
    (measurableSet_eq_fun (measurable_pi_apply x) measurable_const).compl
  have hEq : (d.weights ∅).joint (q,V) A =
      (d.weights ∅).reverse (q,V) {u | u x ≠ q x} := by
    unfold HistoryWeights.joint HistoryWeights.reverse
    have hu' : Measurable ((d.weights ∅).undo (q,V)) := hu.comp measurable_prodMk_left
    rw [Measure.map_apply measurable_prodMk_left hA, Measure.map_apply hu' hS]
    rfl
  rw [hEq]
  exact CalScalarRelative.reverse_moved_le hn hg.1 hd hsm (q,V) hq hm x

private theorem fibre_moments {r : Rules} (hr : r.Valid) :
    ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), r.ChainInput D →
      ∀ i : Fin s.J, b₀ ≤ D.b i.val →
      letI := (D.steps true i).order
      let d := (D.steps true i).data
      ∀ V : Level s true i.succ, ∀ q : Level s true i.castSucc, q ∈ chart r.t.τ →
        ∀ x, d.moment ∅ (q,V) x 1 ≤ B * Real.exp (-c * D.b i.val) := by
  obtain ⟨hn, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hα, -, -, -, -, -, -, -, -, -, -, -,
    -, -, hC, hc₀, hcP, -⟩ := hr
  obtain ⟨B, c, b₀, hB, hc, hb, h⟩ := HistoryMoments.proof r.n hn r.α hα r.Cmove r.Pmove
    r.cDrop r.cPath r.s₀ hC hc₀ hcP 1 le_rfl
  refine ⟨B, c, b₀, hB, hc, hb, fun s hs D hD i hbi => ?_⟩
  let g := s.grid hs true i
  let := (D.steps true i).order
  let d := (D.steps true i).data
  change ∀ V q, q ∈ chart r.t.τ → ∀ x, d.moment ∅ (q,V) x 1 ≤ _
  have he := hD.1
  rw [← he] at h
  obtain ⟨hd, hsm, hstep, -, hbs, -⟩ := (hD.2.2.2.2.2.2.1 true).2.2.1 i
  obtain ⟨rad, hi⟩ := hD.2.2.2.2.2.2.2.2.2.2.2.2
  have hR : 3 ≤ g.coarse := (hD.2.2.2.2.2.2.2.2.1 true i).1.1
  intro V q hq x
  rw [← hbs]
  exact h g.coarse hR g.X g.Y g.TestLabel d (hbs ▸ hbi) hd hsm ((hi true).2.1 i).incoming
    ∅ MeasurableSet.empty (q,V) (hstep.2.2.2.1.symm ▸ hq) x

/-- The residual and actual reverse spin fields admit a joint law with exponentially small
sitewise undoing error. Absorb that error at the inverse strength scale. -/
theorem exists_undo (r : Rules) (hr : r.Valid) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ p : ℝ≥0, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
        ∀ E : Reference D true, E.Valid r →
        ∀ i : Fin s.J, ∀ V ∈ levelSupport D r.t true i.succ,
          IsProbabilityMeasure (Cal.residual D r i V) →
          ∃ μ : Measure (Level s true i.castSucc × Level s true i.castSucc),
            IsProbabilityMeasure μ ∧ μ.map Prod.fst = Cal.residual D r i V ∧
              μ.map Prod.snd = E.reverse.steps i V ∧
              ∀ x, MemLp (fun z => (z.2 x : Amb s.n) - z.1 x) (p : ℝ≥0∞) μ ∧
                euclidLp μ p (fun z => (z.2 x : Amb s.n) - z.1 x) ≤ C/(D.b i.val) := by
  obtain ⟨B, c, H₀, hB, hc, hH, hist⟩ := fibre_moments hr
  refine ⟨H₀, hH, fun p hp => ⟨2*B^(1/(p : ℝ))*(p : ℝ)/c, by positivity, ?_⟩⟩
  intro s hs D hH₀ E hE i V hV hprob
  let g := s.grid hs true i
  let := (D.steps true i).order
  let d := (D.steps true i).data
  let ν : Measure (Config g.X s.n) := Cal.residual D r i V
  have : IsProbabilityMeasure ν := hprob
  have hn := hs.1
  obtain ⟨-, -, -, -, -, -, hhist, -, hobs, hclock, -⟩ := id hE.1
  obtain ⟨hd, hsm, hstep, -, -, hZ⟩ := (hhist true).2.2.1 i
  have hg := (hobs true i).1
  have hb := hH₀.trans (hclock.2.2.1 i.val i.isLt.le)
  have hb0 := zero_lt_one.trans_le (hH.trans hb)
  have hν : ∀ᵐ q ∂ν, q ∈ chart r.t.τ := by
    dsimp only [ν, Cal.residual, Grid.conditionalFine]
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (CalReverseMGF.measurableSet_chart _))
  have hνc : ∀ᵐ q ∂ν, (q,V) ∈ d.chart := hν.mono fun q hq => hstep.2.2.2.1.symm ▸ hq
  have hνm : ∀ᵐ q ∂ν, ∀ x : g.Y, d.moment ∅ (q,V) x 1 ≤ B * Real.exp (-c*(D.b i.val)) :=
    hν.mono fun q hq x => hist s hs D hE.1 i hb V q hq x
  obtain ⟨hu, hf, hJ, hm⟩ := undo_fibre_joint (g := g) hn hg hd hsm V ν hνc hνm
  let J := ν.bind fun q => (d.weights ∅).joint (q,V)
  let F : State g.X g.Y s.n × d.Collection → Level s true i.castSucc × Level s true i.castSucc :=
    fun z => (z.1.1, (d.weights ∅).undo z.1 z.2)
  have hF : Measurable F := measurable_fst.fst.prodMk hu
  have hra : J.map (fun z => (d.weights ∅).undo z.1 z.2) = E.reverse.steps i V := by
    rw [hE.2.2.2.2.1.2.1 i V hV]
    unfold Grid.reverseJoint J ν Cal.residual
    rw [hZ]
    rfl
  refine ⟨J.map F, (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr hJ, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hF]
    exact hf
  · rw [Measure.map_map measurable_snd hF]
    exact hra
  · intro x
    have hJ' : IsProbabilityMeasure (J.map F) :=
      (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr hJ
    have hms : Measurable (fun q : Level s true i.castSucc => q x) := measurable_pi_apply x
    let A : Set (Level s true i.castSucc × Level s true i.castSucc) := {z | z.2 x ≠ z.1 x}
    have hA : MeasurableSet A :=
      (measurableSet_eq_fun (hms.comp measurable_snd) (hms.comp measurable_fst)).compl
    have hprobA : (J.map F) A ≤ ENNReal.ofReal (B * Real.exp (-c * D.b i.val)) := by
      rw [Measure.map_apply hF hA]
      exact hm x
    have hx := measurable_subtype_coe.comp hms
    obtain ⟨hmem, hbound⟩ := CalScalarRelativeTail.euclidLp_sub_le_of_ne (μ := J.map F)
      hp (fun z => (z.2 x : Amb s.n)) (fun z => (z.1 x : Amb s.n))
      (hx.comp measurable_snd).aestronglyMeasurable (hx.comp measurable_fst).aestronglyMeasurable
      (fun _ => by simp) (fun _ => by simp) A hA (fun _ h => congrArg Subtype.val (not_not.mp h))
      (B * Real.exp (-c * D.b i.val)) (by positivity) hprobA
    exact ⟨hmem, hbound.trans (exp_error B c hB hc p (zero_lt_one.trans_le hp) _ hb0)⟩

end

end SigmaModel.CalScalarShort
