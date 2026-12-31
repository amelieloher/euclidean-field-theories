module

public import SigmaModel.Statements.Cal.Forward
public import SigmaModel.Proofs.Hist.ObservationKernel.Closed.HistoryObservationKernel
public import SigmaModel.Proofs.Hist.JointLaw.Main
public import SigmaModel.Proofs.Hist.Omission.Measurable

/-!
# The reverse step carries the coarse level law to the fine level law

For the composition over the levels of `CalForwardCompose` (P2:L4642–4649): the law of a coarse
level followed by the reverse step kernel is the law of the finer level. It is read off the retained
reverse law of the histories (p.cpt.history, P2:L1809–1815, L1866–1878): undoing the collection
recovers the incoming law.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalForwardCompose

open Compact Stiff Cal Hist

theorem compactLaw_congr_chart {R n : ℕ} [NeZero R] (t : Tests) (b : ℝ)
    {U W : Config (Site R R) n → ℝ} (h : ∀ q ∈ chart t.τ, U q = W q) :
    compactLaw t b U = compactLaw t b W := by
  have e : compactWeight t b U = compactWeight t b W := by
    funext q
    unfold compactWeight
    split_ifs with hq
    · rw [h q hq]
    · rfl
  unfold compactLaw compactZ
  rw [e]

theorem ae_compactLaw_mem_chart {R n : ℕ} [NeZero R] (t : Tests) (b : ℝ)
    (U : Config (Site R R) n → ℝ) : ∀ᵐ q ∂compactLaw t b U, q ∈ chart t.τ := by
  have hm : MeasurableSet (chart t.τ : Set (Config (Site R R) n)) :=
    (CompactLaws.isOpen_chart t.τ).measurableSet
  rw [ae_iff]
  change compactLaw t b U (chart t.τ)ᶜ = 0
  unfold compactLaw
  rw [withDensity_apply _ hm.compl]
  refine (setLIntegral_congr_fun hm.compl fun q hq => ?_).trans lintegral_zero
  unfold compactWeight
  rw [ite_eq_right (Set.mem_compl_iff _ _ |>.mp hq), zero_div, ENNReal.ofReal_zero]

/-- The centres are smooth as one map on the chart. -/
private theorem centres_smooth {n : ℕ} {g : Grid} {τ : ℝ} (hτ : 0 < τ) {j : ℕ}
    {S : Config g.Y n → Config g.X n} (h : g.LocalCentres τ j S) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun V x => (S V x : Amb n)))
      (ambientChart (chart τ)) := by
  have hsub : (ambientChart (chart τ) : Set (g.Y → Amb n)) ⊆ ambientChart (chart (4 * τ)) := by
    rintro v ⟨hv, hq⟩
    exact ⟨hv, fun e => (hq e).trans (by linarith)⟩
  rw [contDiffOn_pi]
  intro x
  refine ((h.2.2 x).mono hsub).congr fun v hv => ?_
  have hv' : ∀ x, v x ≠ 0 := hv.choose
  simp [normalizedExtension, hv']

/-- The abstract step: an observation whose retained reverse law and input marginal are the
compact laws. -/
private theorem step_bind {n : ℕ} (hn : 3 ≤ n) {φ : ℝ → ℝ} (hφ : IsBump φ) {t : Tests}
    {g : Grid} (hg : g.Legal) [LinearOrder g.TestLabel]
    (d : StepData g.X g.Y g.Y g.TestLabel n) {C c₀ cPath : ℝ} {P : ℕ}
    (hd : RuleProperties d C P c₀ cPath) (hsm : RuleSmooth d C P)
    (hf : CutoffGuards (R := g.fine) (n := n) t) (hc : CutoffGuards (R := g.coarse) (n := n) t)
    {U : Config g.X n → ℝ} {W : Config g.Y n → ℝ} {S : Config g.Y n → Config g.X n} {θ b' : ℝ}
    {a : Allocation g} (hθ : 1/2 ≤ θ) (hθ' : θ ≤ 2) (hs : ObservationStep g d φ t U S θ a)
    {j : ℕ} (hS : g.LocalCentres t.τ j S) (hb : d.b * θ = b')
    (hW : ∀ V ∈ chart t.τ, W V = g.nextEnergy φ t d.b b' U S (d.Z ∅) V)
    (K : Kernel (Config g.Y n) (Config g.X n))
    (hK : ∀ᵐ V ∂compactLaw t b' W, V ∈ chart t.τ →
      K V = (g.reverseJoint φ t d.b U S (d.weights ∅) V).map
        (fun z => (Collection.undo z.2 z.1).1)) :
    K ∘ₘ compactLaw t b' W = compactLaw t d.b U := by
  have hτ : 0 < t.τ := hc.1.2.2.2.2.1
  obtain ⟨hin, -, -, -, hmeas, -, hjoint, -⟩ := HistoryObservationKernel.proof n hn φ hφ t C P
    c₀ cPath hd.positive.1 hd.positive.2.2.1 hd.positive.2.2.2 g hg hf hc d hd hsm U S θ a hθ
    hθ' hs (centres_smooth hτ hS)
  have hJ := (HistoryJointLaw.proof n hn C P c₀ cPath hd.positive.1 hd.positive.2.2.1
    hd.positive.2.2.2 g.coarse hg.1 g.X g.Y g.TestLabel d hd hsm).2.2.1
  have hμ : compactLaw t b' W
      = compactLaw t (d.b * θ) (g.nextEnergy φ t d.b (d.b * θ) U S (d.Z ∅)) := by
    rw [hb]
    exact compactLaw_congr_chart t b' hW
  have hchartae := ae_compactLaw_mem_chart (R := g.coarse) (n := n) t b' W
  rw [hμ] at hK hchartae ⊢
  set μ := compactLaw t (d.b * θ) (g.nextEnergy φ t d.b (d.b * θ) U S (d.Z ∅))
  set rev := g.reverseJoint φ t d.b U S (d.weights ∅)
  have hchart : MeasurableSet (chart t.τ : Set (Config g.Y n)) :=
    (CompactLaws.isOpen_chart t.τ).measurableSet
  have hrevm : AEMeasurable rev μ := by
    have h : AEMeasurable rev (μ.restrict (chart t.τ)) :=
      aemeasurable_restrict_of_measurable_subtype hchart
        (Measure.measurable_of_measurable_coe _ hmeas)
    rwa [Measure.restrict_eq_self_of_ae_mem hchartae] at h
  have hu : Measurable fun z : State g.X g.Y n × d.Collection => Collection.undo z.2 z.1 :=
    HistorySiteOmission.measurable_collection_undo (budget := d.budget) hd.normalized
  have hu1 : Measurable fun z : State g.X g.Y n × d.Collection =>
      (Collection.undo z.2 z.1).1 := measurable_fst.comp hu
  ext A hA
  have hset : MeasurableSet
      ((fun z : State g.X g.Y n × d.Collection => (Collection.undo z.2 z.1).1) ⁻¹' A) := hu1 hA
  rw [Measure.bind_apply hA K.measurable.aemeasurable]
  calc ∫⁻ V, K V A ∂μ
      = ∫⁻ V, rev V ((fun z : State g.X g.Y n × d.Collection =>
          (Collection.undo z.2 z.1).1) ⁻¹' A) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hK, hchartae] with V hV hV'
        rw [hV hV', Measure.map_apply (f := fun z : State g.X g.Y n × d.Collection =>
          (Collection.undo z.2 z.1).1) hu1 hA]
    _ = d.jointLaw ((fun z : State g.X g.Y n × d.Collection =>
          (Collection.undo z.2 z.1).1) ⁻¹' A) := by
        rw [hjoint, Measure.bind_apply hset hrevm]
    _ = compactLaw t d.b U A := by
        rw [← hin, ← hJ, Measure.map_map measurable_fst hu,
          Measure.map_apply (measurable_fst.comp hu) hA]
        rfl

variable {r : Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs} {ref : Bool}

/-- The law of the level `i+1` followed by the reverse step is the law of the level `i`. -/
theorem level_bind (hr : r.Valid) (hC : r.ChainInput D) (E : Reference D ref)
    (hrev : E.ReverseEquations r.φ r.t r.a₂ r.cut) (hlaw : E.LawEquations r.t)
    (hsupp : ∀ i, (E.P.map (Run.v i)) (levelSupport D r.t ref i)ᶜ = 0) (i : Fin s.J) :
    E.reverse.steps i ∘ₘ (D.laws ref).LevelLaw r.t D.b i.succ
      = (D.laws ref).LevelLaw r.t D.b i.castSucc := by
  have hn : 3 ≤ s.n := hs.1
  have hφ : IsBump r.φ := hr.2.2.2.1
  obtain ⟨-, -, -, -, -, -, hist, -, hobs, -, -, hlevel, -⟩ := hC
  obtain ⟨heq, -, hsteps, -⟩ := hist ref
  obtain ⟨hstr, -, hU⟩ := heq
  have hbpos : 0 < D.b (i.val : ℕ) := hstr.2.2.1 _ i.isLt.le
  have hθ := hstr.2.2.2 i.val i.isLt
  have : NeZero (s.grid hs ref i).fine := (s.grid hs ref i).fine_pos
  have : NeZero (s.grid hs ref i).coarse := (s.grid hs ref i).coarse_pos
  have hfine : CutoffGuards (R := (s.grid hs ref i).fine) (n := s.n) r.t :=
    (hlevel ref i.castSucc).1
  have hcoarse : CutoffGuards (R := (s.grid hs ref i).coarse) (n := s.n) r.t :=
    (hlevel ref i.succ).1
  have hsupp' : (D.laws ref).LevelLaw r.t D.b i.succ (levelSupport D r.t ref i.succ)ᶜ = 0 := by
    rw [← hlaw.2.1 i.succ]
    exact hsupp i.succ
  have hmem : ∀ᵐ V ∂(D.laws ref).LevelLaw r.t D.b i.succ,
      V ∈ levelSupport D r.t ref i.succ := by
    rw [ae_iff]
    exact hsupp'
  have hrevEq := hrev.2.1 i
  let := (D.steps ref i).order
  obtain ⟨hprop, hsm, hstep, -, hb, hZ⟩ := hsteps i
  obtain ⟨hleg, -, -, -, -, -, -, -, ⟨Sstar, hcent⟩, -⟩ := hobs ref i
  have hmul : (D.steps ref i).data.b * s.trialRatio D.b i = D.b (i.val + 1 : ℕ) := by
    rw [hb]
    unfold Schedule.trialRatio
    push_cast
    field_simp
  have hW : ∀ V ∈ chart r.t.τ, (D.laws ref).U i.succ V =
      (s.grid hs ref i).nextEnergy r.φ r.t (D.steps ref i).data.b (D.b (i.val + 1 : ℕ))
        ((D.laws ref).U i.castSucc) ((D.laws ref).centres i) ((D.steps ref i).data.Z ∅) V := by
    intro V hV
    rw [(hU i V hV).2, hZ, hb]
    push_cast
    rfl
  have hmain := step_bind (n := s.n) hn hφ hleg (D.steps ref i).data hprop hsm hfine hcoarse
    hθ.1 hθ.2 hstep hcent.2.1 hmul hW (E.reverse.steps i) (by
      change ∀ᵐ V ∂(D.laws ref).LevelLaw r.t D.b i.succ, _
      filter_upwards [hmem] with V hV _
      rw [hrevEq V hV, hb]
      rfl)
  rw [hb] at hmain
  exact hmain

end SigmaModel.CalForwardCompose
