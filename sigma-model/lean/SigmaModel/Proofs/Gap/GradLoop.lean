module

public import SigmaModel.Proofs.Gap.GradChainInput

/-!
# One step and the induction over the steps of the chain
P2:L3492–3527, L3553–3602.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open Compact Stiff Gap Grad Del Hist

/-- Comparison of two means of functions bounded on a set of full measure. -/
theorem Gap.mean_mono {A : Type*} [MeasurableSpace A] {μ : Measure A} (hp : IsProbabilityMeasure μ)
    {S : Set A} (hc : ∀ᵐ q ∂μ, q ∈ S) {g g' : A → ℝ} (hm : Measurable g) {B : ℝ}
    (h : ∀ q ∈ S, 0 ≤ g' q ∧ g' q ≤ g q ∧ g q ≤ B) :
    0 ≤ ∫ q, g' q ∂μ ∧ ∫ q, g' q ∂μ ≤ ∫ q, g q ∂μ := by
  have hi : Integrable g μ := by
    refine Integrable.of_bound hm.aestronglyMeasurable B ?_
    filter_upwards [hc] with q hq
    obtain ⟨b1,b2,b3⟩ := h q hq
    rwa [Real.norm_of_nonneg (b1.trans b2)]
  constructor
  · refine integral_nonneg_of_ae ?_
    filter_upwards [hc] with q hq
    exact (h q hq).1
  · refine integral_mono_of_nonneg ?_ hi ?_
    · filter_upwards [hc] with q hq
      exact (h q hq).1
    · filter_upwards [hc] with q hq
      exact (h q hq).2.1

section Step
variable {d L : ℕ} {r : Del.Rules (d+1) L} {a H β : ℝ} {R : ℕ}
  {hs : (r.schedule H β R).Valid} {D : Chain (r.schedule H β R) hs}

/-- The new energy of the conditional data is the energy of the next level on the chart. -/
theorem Gap.stepData_output (hD : r.ChainValid D)
    (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2))
    (penCut : PassProfile (2*r.t.σ^2) (4*r.t.σ^2)) (wallCut : PassProfile 1 2)
    (i : Fin (r.schedule H β R).J) :
    let W := stepData r D trunc radial penCut wallCut i
    let θ := (r.schedule H β R).trialRatio D.b i
    W.b*θ = D.b (i.val+1 : ℕ) ∧
    ∀ V ∈ chart r.t.τ, 0 < ((r.schedule H β R).grid hs false i).regularFactor W.φ W.tests W.b
        W.incoming.U W.centres W.Z V ∧ W.output θ V = (D.laws false).U i.succ V := by
  intro W θ
  have hb : 0 < D.b i.val := (hD.1 false).1.1.2.2.1 i.val i.isLt.le
  have hθ : W.b*θ = D.b (i.val+1 : ℕ) := by
    change D.b i.val*(D.b (i.val+1)/D.b i.val) = _
    rw [mul_div_cancel₀ _ hb.ne']
    push_cast
    rfl
  have hZ := ((hD.1 false).2.2.1 i).2.2.2.2.2
  refine ⟨hθ,fun V hV => ?_⟩
  obtain ⟨h1,h2⟩ := (hD.1 false).1.2.2 i V hV
  rw [hZ] at h1 h2
  refine ⟨h1,?_⟩
  refine Eq.trans ?_ h2.symm
  unfold ConditionalData.output
  rw [mul_comm θ W.b,hθ]
  push_cast
  rfl

/-- The measurability of the histories and the reverse laws of one step. -/
theorem Gap.step_kernel (norm : HistoryNormalisation.Stmt) (ker : HistoryObservationKernel.Stmt)
    (hr : r.Valid)
    (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2))
    (penCut : PassProfile (2*r.t.σ^2) (4*r.t.σ^2)) (wallCut : PassProfile 1 2)
    (i : Fin (r.schedule H β R).J) :
    letI := (D.steps false i).order
    let h := (D.steps false i).data
    let W := stepData r D trunc radial penCut wallCut i
    GradObservationInput W h ((r.schedule H β R).trialRatio D.b i)
      (D.allocation false i) r.Cmove r.α r.cDrop r.cPath r.Pmove r.s₀ →
    IsFiniteMeasure (h.weights ∅).reference ∧ Measurable (Function.uncurry (h.weights ∅).weight) ∧
    Measurable (Function.uncurry (h.weights ∅).undo) ∧
    (∀ q ∈ chart r.t.τ, ∀ V, IsProbabilityMeasure (h.π ∅ (q,V))) ∧
    ∀ V ∈ chart r.t.τ, IsProbabilityMeasure (compactResidual W V) ∧
      IsProbabilityMeasure (((r.schedule H β R).grid hs false i).reverseJoint r.φ r.t (D.b i.val)
        ((D.laws false).U i.castSucc) ((D.laws false).centres i) (h.weights ∅) V) := by
  let := (D.steps false i).order
  intro h W hO
  obtain ⟨hleg,hφ,ht1,ht2,hb,hZ,hg1,hg2,rp,rs,-,-,hstep,hS⟩ := hO
  have hn := hr.1
  have ht := hr.2.2.2.2.1
  have hτ : 0 < r.t.τ := ht.2.2.2.2.1
  have hC : 1 ≤ r.Cmove := rp.positive.1
  have hc₀ : 0 < r.cDrop := rp.positive.2.2.1
  have hcP : 0 < r.cPath := rp.positive.2.2.2
  obtain ⟨n1,-,n3,n4,-,n6⟩ := norm (d+1) hn r.Cmove r.Pmove r.cDrop r.cPath hC hc₀ hcP _ hleg.1
    _ _ _ h rp rs ∅ MeasurableSet.empty
  have hS' : ContDiffOn ℝ ∞ (normalizedExtension (fun V x => (W.centres V x : Amb (d+1))))
      (ambientChart (chart r.t.τ)) := hS.mono (by
    rintro v ⟨h0,hv⟩
    exact ⟨h0,fun e => (hv e).trans_le (by change r.t.τ ≤ 2*r.t.τ; linarith)⟩)
  obtain ⟨-,-,k3,-⟩ := ker (d+1) hn r.φ hφ r.t r.Cmove r.Pmove r.cDrop r.cPath hC hc₀ hcP _ hleg
    hg1 hg2 h rp rs _ _ _ _ ht1 ht2 hstep hS'
  refine ⟨n1,n3,n4,fun q hq V => (n6 (q,V) ?_).2.2.1,fun V hV => ?_⟩
  · rw [hstep.2.2.2.1]
    exact hq
  · have h3 := k3 V hV
    rw [← hb] at h3
    exact ⟨h3.2.1,h3.2.2.1⟩

/-- The removal cost of a step in terms of the conditional data, and its monotonicity. -/
theorem Gap.Rcost_eq (hD : r.ChainValid D)
    (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2))
    (penCut : PassProfile (2*r.t.σ^2) (4*r.t.σ^2)) (wallCut : PassProfile 1 2)
    (K : ReverseKernels (r.schedule H β R) hs false)
    (f : Config ((r.schedule H β R).LevelSite false 0) (d+1) → ℂ) (u : ℝ)
    (i : Fin (r.schedule H β R).J) :
    letI := (D.steps false i).order
    let h := (D.steps false i).data
    let W := stepData r D trunc radial penCut wallCut i
    let θ := (r.schedule H β R).trialRatio D.b i
    removalCost r.t (W.b*θ) (W.output θ)
      (fun o => residualRemoval W h u o (projected K f i.castSucc)) = Rcost D r.φ r.t K f u i := by
  let := (D.steps false i).order
  have : NeZero ((r.schedule H β R).sideAt false i.succ) :=
    (r.schedule H β R).levelNeZero hs false i.succ
  intro h W θ
  obtain ⟨hb,hU⟩ := Gap.stepData_output hD trunc radial penCut wallCut i
  rw [hb]
  exact Gap.removalCost_congr (fun V hV => (hU V hV).2) fun o V _ => rfl

theorem Gap.residualRemoval_mono
    (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2))
    (penCut : PassProfile (2*r.t.σ^2) (4*r.t.σ^2)) (wallCut : PassProfile 1 2)
    (i : Fin (r.schedule H β R).J) :
    letI := (D.steps false i).order
    let h := (D.steps false i).data
    let W := stepData r D trunc radial penCut wallCut i
    IsFiniteMeasure (h.weights ∅).reference → Measurable (Function.uncurry (h.weights ∅).weight) →
    Measurable (Function.uncurry (h.weights ∅).undo) →
    (∀ q ∈ chart r.t.τ, ∀ V, IsProbabilityMeasure (h.π ∅ (q,V))) →
    (∀ V ∈ chart r.t.τ, IsProbabilityMeasure (compactResidual W V)) →
    ∀ (F : Config ((r.schedule H β R).grid hs false i).X (d+1) → ℂ), Measurable F →
    ∀ C : ℝ, (∀ q, ‖F q‖ ≤ C) → ∀ u u' : ℝ, 0 ≤ u → u ≤ u' →
    ∀ o, ∀ V ∈ chart r.t.τ, 0 ≤ residualRemoval W h u' o F V ∧
      residualRemoval W h u' o F V ≤ residualRemoval W h u o F V := by
  let := (D.steps false i).order
  intro h W hfin hw hu hπ hres F hF C hC u u' h0 huu o V hV
  obtain ⟨hm,B,hB⟩ := Gap.historyRemoval_facts hfin hw hu hF hC o h0 huu
  have hc : ∀ᵐ q ∂compactResidual W V, q ∈ chart r.t.τ :=
    Gap.conditionalFine_chart _ _ _ _ _ _ _ _
  exact Gap.mean_mono (hres V hV) hc (hm.comp measurable_prodMk_right)
    fun q hq => hB (q,V) (hπ q hq V)

/-- One application of the projection theorem, read on the chain. P2:L3516–3524. -/
theorem Gap.level_step (norm : HistoryNormalisation.Stmt) (ker : HistoryObservationKernel.Stmt)
    (hr : r.Valid) (hin : (calRules r a).ChainInput D) (hD : r.ChainValid D)
    {vh Ch ch b₁ M₀ : ℝ}
    (hcc : Gap.ConditionalAt d r.φ r.α vh r.Cmove r.Pmove r.cDrop r.cPath r.s₀ Ch ch b₁)
    (hb₁ : b₁ ≤ H) (hτH : (r.t.τ^2)⁻¹ ≤ H) (hM : ∀ m ≤ 8, r.M m ≤ M₀)
    (hsmall : r.Cc*(4*CompactMargins.expMass r.ac+(4*CompactMargins.expMass r.ac)^2)*r.t.τ < 1/64)
    (hσ : r.t.σ ≤ r.t.τ/128)
    {trunc : PassProfile (1/32) (1/16)} {radial : PassProfile (1/4) (1/2)}
    {penCut : PassProfile (2*r.t.σ^2) (4*r.t.σ^2)} {wallCut : PassProfile 1 2} {aW BW Ct : ℝ}
    (hw : Gap.WeightsOn D r.φ aW BW Ct) {u₀ E' B' c' b₀ : ℝ}
    (hP : Gap.ProjectAt d L r.φ r.c r.B r.aPred r.csp r.M' r.power r.Cc r.ac Ch ch vh M₀ r.Ader r.j
      r.t trunc radial penCut wallCut r.Cmove r.α r.cDrop r.cPath u₀ r.Pmove r.s₀ aW BW Ct r.Kvel
      E' B' c' b₀) (hb₀ : b₀ ≤ H)
    {K : ReverseKernels (r.schedule H β R) hs false} (hK : ReverseIdentities D r.φ r.t K)
    {f : Config ((r.schedule H β R).LevelSite false 0) (d+1) → ℂ} (hfm : Measurable f) {C : ℝ}
    (hC : ∀ q, ‖f q‖ ≤ C) (i : Fin (r.schedule H β R).J)
    (hQ : Gap.GoodLevel r D K f i.castSucc) :
    letI := (D.steps false i).order
    let h := (D.steps false i).data
    let W := stepData r D trunc radial penCut wallCut i
    let θ := (r.schedule H β R).trialRatio D.b i
    Gap.GoodLevel r D K f i.succ ∧
    removalIntegrable r.t (W.b*θ) (W.output θ)
      (fun o => residualRemoval W h u₀ o (projected K f i.castSucc)) ∧
    Pcost D r.φ r.t r.Kvel K f i.succ ≤
      multiplier (d+1) L (D.b i.val) (chainTrace D r.φ i) E' *
        Pcost D r.φ r.t r.Kvel K f i.castSucc +
      B'*Real.exp (-c'*D.b i.val)*Rcost D r.φ r.t K f u₀ i ∧
    levelVar D r.t K f i.castSucc - levelVar D r.t K f i.succ ≤
      B'*(Pcost D r.φ r.t r.Kvel K f i.castSucc/D.b i.val + Rcost D r.φ r.t K f u₀ i) := by
  let := (D.steps false i).order
  have : NeZero ((r.schedule H β R).sideAt false i.succ) :=
    (r.schedule H β R).levelNeZero hs false i.succ
  have : NeZero ((r.schedule H β R).sideAt false i.castSucc) :=
    (r.schedule H β R).levelNeZero hs false i.castSucc
  intro h W θ
  have ht := hr.2.2.2.2.1
  have hτ : 0 < r.t.τ := ht.2.2.2.2.1
  have hCc : 0 < r.Cc := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hac : 0 < r.ac := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbH : H ≤ D.b i.val := hD.2.2.2.1.2.2.1 i.val i.isLt.le
  obtain ⟨hI,hO⟩ := Gap.stepData_input hr hin hD hcc hb₁ hτH hM trunc radial penCut wallCut i
  obtain ⟨hθ,hU⟩ := Gap.stepData_output hD trunc radial penCut wallCut i
  obtain ⟨m1,m2,m3,m4,m5⟩ := Gap.step_kernel norm ker hr trunc radial penCut wallCut i hO
  obtain ⟨Sstar,hcen⟩ := (hD.2.2.1 false i).2.2.2.2.2.2.2.2.1
  have hguard : ∀ V ∈ chart r.t.τ,
      0 < ((r.schedule H β R).grid hs false i).regularFactor W.φ W.tests W.b
        W.incoming.U W.centres W.Z V ∧
      ∀ x, ‖(W.centres V x : Amb (d+1))-W.pred V x‖+2*r.t.σ < r.t.τ/32 := fun V hV =>
    ⟨(hU V hV).1,Gap.centre_guard hcen hCc hac hτ ht.2.2.2.2.2.1.le hsmall hσ hV⟩
  obtain ⟨hFm,-⟩ := Gap.projected_bounded hK.1 hK.2.1 hfm hC i.castSucc
  obtain ⟨w1,w2,w3⟩ := hw
  obtain ⟨p1,p2,p3,p4,p5,p6,p7⟩ := hP ((r.schedule H β R).grid hs false i) rfl W rfl rfl rfl rfl rfl
    HEq.rfl (hb₀.trans hbH) hI hguard h θ (D.allocation false i) hO
    (chainWeights D r.φ false i.castSucc) (chainWeights D r.φ false i.succ) (chainTrace D r.φ i)
    (w2 i).1 (w2 i).2.1 (w2 i).2.2 (w3 false i) (w1 false i.castSucc).1 (w1 false i.succ).1
    (projected K f i.castSucc) hFm hQ.1 hQ.2
  have hF : ∀ V ∈ chart r.t.τ, projectedTest W h (projected K f i.castSucc) V =
      projected K f i.succ V := fun V hV =>
    (Gap.projected_succ hK hfm hC i hV (m5 V hV).1 (m5 V hV).2 m1 m2 m3).symm
  have hU' : ∀ V ∈ chart r.t.τ, W.output θ V = (D.laws false).U i.succ V := fun V hV => (hU V hV).2
  have hR := Gap.Rcost_eq hD trunc radial penCut wallCut K f u₀ i
  have hP' : gradientCost r.t (W.b*θ) r.Kvel (W.output θ) (chainWeights D r.φ false i.succ)
      (projectedTest W h (projected K f i.castSucc)) = Pcost D r.φ r.t r.Kvel K f i.succ := by
    rw [hθ]
    exact Gap.gradientCost_congr hU' hF _ _
  have hV' : varL2 (compactLaw r.t (W.b*θ) (W.output θ))
      (projectedTest W h (projected K f i.castSucc)) = levelVar D r.t K f i.succ := by
    rw [hθ]
    exact Gap.varL2_congr hU' hF
  refine ⟨⟨p2.congr ?_,?_⟩,p4,?_,?_⟩
  · rintro v ⟨h0,hv⟩
    unfold normalizedExtension
    split_ifs
    · exact (hF _ hv).symm
    · contradiction
  · have h3 := Gap.costIntegrable_congr hU' hF _ _ p3
    rw [hθ] at h3
    exact h3
  · rw [← hP',← hR]
    exact p5
  · rw [← hV',← hR]
    exact p7

end Step

/-- The base of the induction. P2:L3612, L3659–3674. -/
theorem Gap.good_zero (norm : HistoryNormalisation.Stmt) {n L : ℕ} {r : Del.Rules n L} {a : ℝ}
    (hr : r.Valid) {H β : ℝ} {R : ℕ} {hs : (r.schedule H β R).Valid}
    {D : Chain (r.schedule H β R) hs} (hin : (calRules r a).ChainInput D) (hD : r.ChainValid D)
    {Bg cg b₂ : ℝ} (hb₂ : b₂ ≤ H)
    (grad : ∀ (R : ℕ), 3 ≤ R → ∀ [NeZero R] [LinearOrder (InitialLabel R)],
      ∀ h : StepData (Site R R) Empty (Site R R) (InitialLabel R) n, b₂ ≤ h.b →
        GradInitialInput h r.t r.Cmove r.α r.cDrop r.cPath r.Pmove r.s₀ →
      ∀ f : Config (Site R R) n → ℂ,
        ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
        let U := initialEnergy h.b (fun q => h.Z ∅ (spinState q))
        let F := initialTest h f
        Measurable F ∧ ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart (chart r.t.τ)) ∧
        costIntegrable r.t h.b r.Kvel U 1 F ∧
        gradientCost r.t h.b r.Kvel U 1 F ≤ (1+Bg*Real.exp (-cg*h.b))*microscopicEnergy h.b f)
    {K : ReverseKernels (r.schedule H β R) hs false} (hK : ReverseIdentities D r.φ r.t K)
    {f : Config ((r.schedule H β R).LevelSite false 0) n → ℂ} (hfm : Measurable f)
    (hf : letI := (r.schedule H β R).levelNeZero hs false 0
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ))
    {C : ℝ} (hC : ∀ q, ‖f q‖ ≤ C) : Gap.GoodLevel r D K f 0 := by
  let s := r.schedule H β R
  let := s.levelNeZero hs false 0
  let : NeZero (s.sideAt false 0) := s.levelNeZero hs false 0
  let : LinearOrder (InitialLabel (s.sideAt false 0)) := (D.initial false).order
  obtain ⟨hR3,hb,hHβ,hH1,hb0,hinp,hU,hpr⟩ := Gap.initial_data norm hr hin hD hK hfm hC
  obtain ⟨-,g2,g3,-⟩ := grad _ hR3 _ (by rw [hb]; exact hb₂.trans hHβ) hinp f hf
  refine ⟨g2.congr ?_,?_⟩
  · rintro v ⟨h0,hv⟩
    unfold normalizedExtension
    split_ifs
    · exact hpr _ hv
    · contradiction
  · have h3 := Gap.costIntegrable_congr (fun q hq => (hU q hq).symm)
      (fun q hq => (hpr q hq).symm) _ _ g3
    rw [hb0]
    exact h3

end SigmaModel
