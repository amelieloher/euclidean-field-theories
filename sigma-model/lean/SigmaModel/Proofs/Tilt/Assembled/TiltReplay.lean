module

public import SigmaModel.Proofs.Tilt.ReplayAssembly.Kernel
public import SigmaModel.Statements.Tilt.Replay
public import SigmaModel.Statements.Tilt.LargeRules

/-!
# `TiltReplay` from `TiltNoiseCoupling`, `TiltWordCoupling` and `TiltChord`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.Tilt.ReplayAsm

section step
variable {g : Grid} {n : ℕ} [LinearOrder g.TestLabel]

/-- The recurrence of the words, as a property of the draws. -/
def WordClause (d : StepData g.X g.Y g.Y g.TestLabel n) (C B : ℝ) (v v' : Config g.X n)
    (q : (Config g.Y n × Config g.Y n) ×
      ((d.Word × d.Word) × (Finset g.TestLabel → ℝ≥0∞))) : Prop :=
  ∀ y : g.Y, edist ((runState (v,q.1.1) q.2.1.1.attempts).2 y)
      ((runState (v',q.1.2) q.2.1.2.attempts).2 y) ≤
    edist (q.1.1 y) (q.1.2 y) + ∑ A ∈ connectedTouching d y,
      if A ⊆ q.2.1.1.1.failures ∪ q.2.1.2.1.failures then
        ENNReal.ofReal (C^A.card*B) * q.2.2 A * discrepancy d A (v,q.1.1) (v',q.1.2)
      else 0

theorem measurable_final (d : StepData g.X g.Y g.Y g.TestLabel n)
    (hr : ∀ j, (d.rules j).Normalized) (v : Config g.X n) (y : g.Y) :
    Measurable fun z : Config g.Y n × d.Word => (runState (v,z.1) z.2.attempts).2 y := by
  have h := measurable_runState_word (X := g.X) (Y := g.Y) (R := g.coarse)
    (J := g.TestLabel) (d := d) hr
  have hq : Measurable fun z : Config g.Y n × d.Word =>
      (((v,z.1),z.2) : State g.X g.Y n × d.Word) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have h' := Measurable.comp h hq
  exact (measurable_pi_apply y).comp (measurable_snd.comp h')

theorem measurable_discrepancy (d : StepData g.X g.Y g.Y g.TestLabel n)
    (A : Finset g.TestLabel) (v v' : Config g.X n) :
    Measurable fun p : Config g.Y n × Config g.Y n => discrepancy d A (v,p.1) (v',p.2) := by
  change Measurable fun p : Config g.Y n × Config g.Y n =>
    (∑ x ∈ componentChildren d A, edist (v x) (v' x)) +
      ∑ y ∈ componentPatch d A, edist (p.1 y) (p.2 y)
  refine Measurable.add measurable_const (Finset.measurable_sum _ fun y _ => ?_)
  have h1 : Measurable fun p : Config g.Y n × Config g.Y n => p.1 y :=
    (measurable_pi_apply y).comp measurable_fst
  have h2 : Measurable fun p : Config g.Y n × Config g.Y n => p.2 y :=
    (measurable_pi_apply y).comp measurable_snd
  exact h1.edist h2

theorem measurableSet_wordClause (d : StepData g.X g.Y g.Y g.TestLabel n)
    (hr : ∀ j, (d.rules j).Normalized) (C B : ℝ) (v v' : Config g.X n) :
    MeasurableSet {q | WordClause d C B v v' q} := by
  unfold WordClause
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun y => measurableSet_le ?_ ?_
  · have h1 := (measurable_final d hr v y).comp
      (show Measurable fun q : (Config g.Y n × Config g.Y n) ×
        ((d.Word × d.Word) × (Finset g.TestLabel → ℝ≥0∞)) => (q.1.1,q.2.1.1) by fun_prop)
    have h2 := (measurable_final d hr v' y).comp
      (show Measurable fun q : (Config g.Y n × Config g.Y n) ×
        ((d.Word × d.Word) × (Finset g.TestLabel → ℝ≥0∞)) => (q.1.2,q.2.1.2) by fun_prop)
    exact h1.edist h2
  · refine Measurable.add ?_ (Finset.measurable_sum _ fun A _ => ?_)
    · have h1 : Measurable fun q : (Config g.Y n × Config g.Y n) ×
          ((d.Word × d.Word) × (Finset g.TestLabel → ℝ≥0∞)) => q.1.1 y :=
        (measurable_pi_apply y).comp (measurable_fst.comp measurable_fst)
      have h2 : Measurable fun q : (Config g.Y n × Config g.Y n) ×
          ((d.Word × d.Word) × (Finset g.TestLabel → ℝ≥0∞)) => q.1.2 y :=
        (measurable_pi_apply y).comp (measurable_snd.comp measurable_fst)
      exact h1.edist h2
    · refine Measurable.ite ?_ ?_ measurable_const
      · have h : MeasurableSet
            {z : d.Word × d.Word | A ⊆ z.1.1.failures ∪ z.2.1.failures} := by
          convert measurableSet_failures (X := g.X) (Y := g.Y) (R := g.coarse)
            (J := g.TestLabel) (d := d) A
        have hp : Measurable fun q : (Config g.Y n × Config g.Y n) ×
            ((d.Word × d.Word) × (Finset g.TestLabel → ℝ≥0∞)) => q.2.1 :=
          measurable_fst.comp measurable_snd
        exact hp h
      · refine Measurable.mul ?_ ((measurable_discrepancy d A v v').comp measurable_fst)
        exact measurable_const.mul
          ((measurable_pi_apply A).comp (measurable_snd.comp measurable_snd))

/-- One step on its grid. -/
theorem replay_step (hNoise : TiltNoiseCoupling.Stmt) (hChord : TiltChord.Stmt)
    (hn : 3 ≤ n) {φ : ℝ → ℝ} (hφ : IsBump φ) {t : Tests} (ht : t.Valid) (hg : g.Legal)
    (d : StepData g.X g.Y g.Y g.TestLabel n) (hb : 0 < d.b)
    (hr : ∀ j, (d.rules j).Normalized) (hl : ∀ j, (d.rules j).Local)
    (hblock : d.block = g.index) (hobs : d.obsBlock = id)
    {C : ℝ} (hC : 1 ≤ C) {P : ℕ} {Cs : ℝ → ℝ}
    (κ : Kernel (State g.X g.Y n × State g.X g.Y n)
      ((d.Word × d.Word) × (Finset g.TestLabel → ℝ≥0∞))) (hκ : IsWordCoupling d C P Cs κ)
    (S : Set (Config g.X n)) (hm : ∀ v ∈ S, ∀ y, 1/2 ≤ ‖g.mean φ v y‖)
    (hS : ∀ v ∈ S, ∀ᵐ w ∂g.noiseLaw φ t d.b v, (v,w) ∈ d.inputSupport) :
    ∃ K : Kernel (Config g.X n × Config g.X n) (PairedDraw d), IsMarkovKernel K ∧
      ∀ v v', v ∈ S → v' ∈ S →
      Bg.IsCoupling (forwardDraw d φ t v) (forwardDraw d φ t v') ((K (v,v')).map Prod.fst) ∧
      (∀ A : Finset g.TestLabel, Hist.connected d.rules A →
        ∀ a : ℝ, 0 < a → a < 1 →
        (∫⁻ z, (z.2 A)^a ∂K (v,v')) ≤
          ENNReal.ofReal (Cs a * (1+Real.log d.b)^P * A.card)) ∧
      ∀ᵐ z ∂K (v,v'), NoiseClause φ v v' z.1.1.1 z.1.2.1 ∧
        ∀ y : g.Y,
          edist ((runState (v,z.1.1.1) z.1.1.2.attempts).2 y)
              ((runState (v',z.1.2.1) z.1.2.2.attempts).2 y) ≤
            ENNReal.ofReal (Real.sqrt (gain g φ v y * gain g φ v' y)) *
              (∑ x, ENNReal.ofReal (g.Q φ y x) * edist (v x) (v' x)) +
            ∑ A ∈ connectedTouching d y,
              if A ⊆ drawFailures d z then
                ENNReal.ofReal ((3*C)^A.card*d.b^P) * z.2 A *
                  ∑ x ∈ componentChildren d A, edist (v x) (v' x)
              else 0 := by
  obtain ⟨N, hN, hNoise⟩ := hNoise n hn φ hφ t ht g hg d.b hb
  obtain ⟨hκM, hκ⟩ := hκ
  refine ⟨stepKernel N κ, inferInstance, fun v v' hv hv' => ?_⟩
  obtain ⟨hNc, hNO⟩ := hNoise v v' fun y => ⟨hm v hv y, hm v' hv' y⟩
  have hNO : ∀ᵐ p ∂N (v,v'), NoiseClause φ v v' p.1 p.2 := hNO
  -- the inputs lie in the input support
  have hs1 : ∀ᵐ p ∂N (v,v'), (v,p.1) ∈ d.inputSupport :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [hNc.1]; exact hS v hv)
  have hs2 : ∀ᵐ p ∂N (v,v'), (v',p.2) ∈ d.inputSupport :=
    ae_of_ae_map measurable_snd.aemeasurable (by rw [hNc.2]; exact hS v' hv')
  have hp1 : IsProbabilityMeasure (g.noiseLaw φ t d.b v) := by
    rw [← hNc.1]; exact ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ]; simp⟩
  have hp2 : IsProbabilityMeasure (g.noiseLaw φ t d.b v') := by
    rw [← hNc.2]; exact ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ]; simp⟩
  refine ⟨?_, fun A hA a ha0 ha1 => ?_, ?_⟩
  · refine stepKernel_marginal N κ v v' _ _ hNc.1 hNc.2 (fun w => wordDraw d (v,w))
      (fun w => wordDraw d (v',w)) _ _ (forwardDraw_apply hr φ t v) (forwardDraw_apply hr φ t v')
      ?_ ?_ ?_
    · exact measurable_wordDraw (X := g.X) (Y := g.Y) (R := g.coarse) (J := g.TestLabel) hr v
    · exact measurable_wordDraw (X := g.X) (Y := g.Y) (R := g.coarse) (J := g.TestLabel) hr v'
    · filter_upwards [hs1, hs2] with p h1 h2 using (hκ _ _ h1 h2).1
  · refine stepKernel_moment N κ v v' (f := fun M : Finset g.TestLabel → ℝ≥0∞ => (M A)^a)
      ((measurable_pi_apply A).pow_const a) ?_
    filter_upwards [hs1, hs2] with p h1 h2 using (hκ _ _ h1 h2).2.1 A hA a ha0 ha1
  · refine stepKernel_ae N κ v v' hNO (measurableSet_wordClause d hr C (d.b^P) v v') ?_ ?_
    · filter_upwards [hs1, hs2] with p h1 h2 using (hκ _ _ h1 h2).2.2
    · intro q h1 h2
      refine ⟨h1, fun y => ?_⟩
      exact recurrence hφ d hC (by positivity) (fun y => ⟨hm v hv y, hm v' hv' y⟩)
        (chord_initial hChord hn hφ hg d hblock hobs hl
          (fun y => ⟨hm v hv y, hm v' hv' y⟩) h1) _ _ _ _ y (h2 y)

end step

theorem half_le_mean (r : Cal.Rules) {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    (hD : r.ChainInput D) (i : Fin s.J)
    (v : Cal.Level s true i.castSucc) (hv : v ∈ Cal.levelSupport D r.t true i.castSucc)
    (y : (s.grid hs true i).Y) : 1/2 ≤ ‖(s.grid hs true i).mean r.φ v y‖ := by
  let := (D.steps true i).order
  have hmean := ((hD.2.2.2.2.2.2.1 true).2.2.1 i).2.2.1.2.2.2.2.2.2.2.1
  have hc : Continuous fun q : Config (s.grid hs true i).X s.n =>
        ‖(s.grid hs true i).mean r.φ q y‖ := by
    unfold Grid.mean; fun_prop
  have hcl : IsClosed {q : Config (s.grid hs true i).X s.n |
      1/2 ≤ ‖(s.grid hs true i).mean r.φ q y‖} := isClosed_le continuous_const hc
  have hsub : Cal.levelSupport D r.t true i.castSucc ⊆
      {q : Config (s.grid hs true i).X s.n | 1/2 ≤ ‖(s.grid hs true i).mean r.φ q y‖} := by
    unfold Cal.levelSupport
    refine closure_minimal ?_ hcl
    intro q hq
    refine (hmean q ?_ y).le
    by_contra hcon
    simp only [Set.mem_ofPred_eq, compactWeight] at hq
    split_ifs at hq with h
    · exact hcon h
    · exact lt_irrefl _ hq
  exact hsub hv

end SigmaModel.Tilt.ReplayAsm

namespace SigmaModel
open Tilt.ReplayAsm

/-- u.tilt.component and u.tilt.marginmoment (P2:L5668–5693) from the couplings of the
observations and of the words. -/
theorem TiltReplay.proof_of (hNoise : TiltNoiseCoupling.Stmt) (hWord : TiltWordCoupling.Stmt)
    (hChord : TiltChord.Stmt) : TiltReplay.Stmt := by
  refine Tilt.forLargeRules_mono (P := fun _ => True) (fun r hv _ => ?_)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨2, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ⟨1, one_pos, fun _ _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩)
  unfold Cal.Rules.Valid at hv
  obtain ⟨hn, -, -, hφ, ht, hv⟩ := hv
  have hC : 1 ≤ r.Cmove ∧ 0 < r.cDrop ∧ 0 < r.cPath := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, h2,
      h3, -⟩ := hv
    exact ⟨h1, h2, h3⟩
  obtain ⟨C, P, Cs, hC1, hCs, hWord⟩ :=
    hWord r.n hn r.Cmove r.Pmove r.cDrop r.cPath hC.1 hC.2.1 hC.2.2
  refine ⟨1, 3*C, P, Cs, le_rfl, by linarith, hCs, fun s hs D _ hD i => ?_⟩
  rw [← hD.1] at hWord hn
  let g := s.grid hs true i
  let := (D.steps true i).order
  have hg : g.Legal := (hD.2.2.2.2.2.2.2.2.1 true i).1
  obtain ⟨h1, h2, h3, -⟩ := (hD.2.2.2.2.2.2.1 true).2.2.1 i
  obtain ⟨κ, hκ⟩ := hWord g hg (D.steps true i).data h1 h2 h3.1 h3.2.1
  have hm := fun v (hv : v ∈ Cal.levelSupport D r.t true i.castSucc) => half_le_mean r hD i v hv
  obtain ⟨K, hK, h⟩ := replay_step hNoise hChord hn hφ ht hg (D.steps true i).data
    (lt_of_lt_of_le one_pos h1.positive.2.1) h1.normalized h1.locality h3.1 h3.2.1 hC1 κ hκ
    (Cal.levelSupport D r.t true i.castSucc) hm
    (fun v hv => noise_support h3 _ v hv (hm v hv))
  exact ⟨K, hK, h⟩

end SigmaModel
