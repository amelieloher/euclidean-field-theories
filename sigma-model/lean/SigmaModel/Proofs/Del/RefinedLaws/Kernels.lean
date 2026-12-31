module

public import SigmaModel.Proofs.Del.RefinedLaws.Step
public import SigmaModel.Proofs.Del.LevelTests.Proof
public import SigmaModel.Proofs.Del.CombinedCost.FixedTests
public import SigmaModel.Proofs.Hist.JointLaw.Main
import SigmaModel.Proofs.Del.ReverseCost

/-!
# DelRefinedLaws: the paired reverse kernel of every level of a chain
`DelPairedReverse` on the levels of a valid chain, written with the reverse kernels of the chain,
the projected tests and the biases of `DelRefinedLaws`. P2:L4402-4405, L4521-4528.
-/

public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.DelRefinedLaws

variable {L : ℕ} {r : Rules 3 L} {H β : ℝ} {R : ℕ} {hs : (r.schedule H β R).Valid}

/-- The integrand of `Del.reverseBias`. -/
@[expose] noncomputable def biasAt (D : Chain (r.schedule H β R) hs) (u c : ℝ)
    (K : ReverseKernels (r.schedule H β R) hs false)
    (f : Config ((r.schedule H β R).LevelSite false 0) 3 → ℂ)
    (l : Fin (r.schedule H β R).J) (o : (r.schedule H β R).LevelSite false l.succ)
    (V : Config ((r.schedule H β R).grid hs false l).Y 3) : ℝ :=
  letI := (D.steps false l).order
  let p := (D.steps false l).data
  let g := (r.schedule H β R).grid hs false l
  let F : Config g.X 3 → ℂ := projected K f l.castSucc
  let res := fun V => g.conditionalFine r.φ r.t (D.b l.val) ((D.laws false).U l.castSucc)
    ((D.laws false).centres l) ((D.laws false).Zstep l) V
  (∫ q, ∫ γ, ∑ x, Real.exp (-u*siteDist (t := g.coarse) (w := g.coarse) o (g.index x)) *
      complexSiteSq (X := g.X) F (Collection.undo γ (q,V)).1 x ∂p.π ∅ (q,V) ∂res V) +
    Real.exp (-c*D.b l.val) * ∫ q, historyRemoval p u (some o) F (q,V) ∂res V

theorem reverseBias_eq (D : Chain (r.schedule H β R) hs) (u c : ℝ)
    (K : ReverseKernels (r.schedule H β R) hs false)
    (f : Config ((r.schedule H β R).LevelSite false 0) 3 → ℂ)
    (l : Fin (r.schedule H β R).J) (o : (r.schedule H β R).LevelSite false l.succ) :
    reverseBias D u c K f l o = ⨆ E : Finset ((r.schedule H β R).LevelSite false l.succ),
      ∫⁻ V, ENNReal.ofReal (biasAt D u c K f l o V)
        ∂levelOmission (D.laws false) r.t D.b l.succ E :=
  rfl

/-- **The paired reverse kernels of the levels**, from `DelPairedReverse`. All constants precede
`H`; the minimum `S` is measurable and is the minimum of the level on the chart. -/
theorem exists_level_kernel (hPR : DelPairedReverse.Stmt) (hr : r.Valid) :
    ∃ uMax cMax C₀ t₀ : ℝ, 0 < uMax ∧ 0 < cMax ∧ 0 < C₀ ∧ 0 < t₀ ∧
    ∀ u c : ℝ, 0 < u → u ≤ uMax → 0 < c → c ≤ cMax →
    ∀ eps acc : ℝ, 0 < eps → eps < 1 → 0 < acc → acc ≤ t₀ →
    ∀ radius : ℕ, ∃ C H₀ : ℝ, 0 < C ∧ 1 ≤ H₀ ∧
    ∀ (H β : ℝ) (R : ℕ) (hs : (r.schedule H β R).Valid), H₀ ≤ H →
    ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D → DelThreeControls r D →
    ∀ K : ReverseKernels (r.schedule H β R) hs false, ReverseIdentities D r.φ r.t K →
    letI := (r.schedule H β R).levelNeZero hs false 0
    ∀ f : Config ((r.schedule H β R).LevelSite false 0) 3 → ℂ,
      Measurable f → ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart Set.univ) →
    ∀ l : Fin (r.schedule H β R).J,
      letI := (r.schedule H β R).levelNeZero hs false l.castSucc
      letI := (r.schedule H β R).levelNeZero hs false l.succ
      let g := (r.schedule H β R).grid hs false l
      Measurable (projected K f l.castSucc) ∧
      (∀ o (E : Finset ((r.schedule H β R).LevelSite false l.succ)),
        AEMeasurable (biasAt D u c K f l o) (levelOmission (D.laws false) r.t D.b l.succ E)) ∧
      ∃ S : Config g.Y 3 → Config g.X 3, Measurable S ∧
        (∃ Sstar, g.MinimumFamily r.φ (D.b l.val) r.t.τ (D.incoming false l) Sstar ∧
          ∀ V ∈ chart r.t.τ, S V = Sstar V) ∧
        ∀ (o : g.Y) (A W : Finset g.Y), o ∈ A → A ∪ W ⊆ Compact.ball o radius →
          ∃ κ : Kernel (Config g.Y 3 × Config g.Y 3) (Config g.X 3 × Config g.X 3),
            StepKernel κ (K.steps l) r.t A W (reverseWidth C₀ eps acc A) acc C
              (Real.exp (eps*D.b l.val)) S (projected K f l.succ) (projected K f l.castSucc)
              (biasAt D u c K f l o) := by
  have hr' := hr
  obtain ⟨-,hL10,-,-,ht,-,-,hcsp,hrη,hα,-,-,-,-,-,-,-,-,-,-,hrc,hrB,hrp,-,hrac,-,hCm,hcD,
    hcP,hKv,hmb,-,-,hrch,hrvh,hrC,hrct,hrat,-⟩ := hr'
  obtain ⟨u₀,c₀,C₀,t₀,hu₀,hc₀,hC₀,ht₀,-,hPR⟩ := hPR L hL10 r.t ht r.c r.B r.aPred r.csp r.M'
    r.power r.Cc r.ac r.Ch r.ch r.vh r.η r.Cmove r.cDrop r.cPath r.α r.Ctail r.ctail r.atail
    r.M r.Ader r.j r.s₀ r.Pmove hrc hrB hrp hcsp hrac hrch hrvh hrη hCm hcD hcP hα hrC hrct hrat
  refine ⟨min u₀ (r.α/16),c₀,C₀,t₀,lt_min hu₀ (by linarith),hc₀,hC₀,ht₀,?_⟩
  intro u c hu hu' hc hc' eps acc heps heps1 hacc hacct radius
  obtain ⟨Cp,c₁,Hp,hCp,hc₁,hHp,hPR⟩ :=
    hPR u c hu (hu'.trans (min_le_left _ _)) hc hc' eps acc heps heps1 hacc hacct radius
  obtain ⟨Ht,hHt,hT⟩ := DelLevelTests.proof L r hr
  obtain ⟨Cm,Hm,-,hHm,hfix⟩ := DelCombinedCost.of_fixed_tests L r.Cmove r.α r.cDrop r.cPath u c
    r.Kvel r.metricBound hL10 hCm hα hcD hcP hu (hu'.trans (min_le_right _ _)) hc hKv
    (by linarith) r.t (DelDiskChange.reserved hr) r.Pmove r.s₀
  refine ⟨Cp,max Hp (max Ht Hm),hCp,hHp.trans (le_max_left _ _),?_⟩
  intro H β R hs hH D hD hDT K hK f hf1 hf2 l
  simp only [max_le_iff] at hH
  obtain ⟨hH1,hH2,hH3⟩ := hH
  let _ := (r.schedule H β R).levelNeZero hs false 0
  let _ := (r.schedule H β R).levelNeZero hs false l.castSucc
  let _ := (r.schedule H β R).levelNeZero hs false l.succ
  let _ := (D.steps false l).order
  intro g
  let p₀ := (D.steps false l).data
  obtain ⟨W,w1,w2,w3,w4,w5,w6,hWin,Sstar,hSs,hRC⟩ := hDT l
  obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14⟩ :=
    DelDiskChange.observation_input hr hD l W w1 w2 w3 w4 w5 w6 ⟨Sstar,hSs⟩
  have hin := DelDiskChange.observation_input hr hD l W w1 w2 w3 w4 w5 w6 ⟨Sstar,hSs⟩
  obtain ⟨hKform,-,hproj⟩ := DelInsertion.level_facts HistoryNormalisation.proof
    HistoryJointLaw.proof HistoryObservationKernel.proof hr hD hK l W w1 w2 w3 w4 w5 w6
    ⟨Sstar,hSs⟩
  obtain ⟨F1,F2,F3,F4⟩ := hT H β R hH2 hs D hD hDT K hK f hf1 hf2 l.castSucc
  have hbj : H ≤ D.b l.val := hD.2.2.2.1.2.2.1 _ l.isLt.le
  have hH1' : 1 ≤ H := hs.2.2.2.2.1
  have hguard : CutoffGuards (R := (r.schedule H β R).sideAt false l.succ) (n := 3) r.t :=
    (hD.2.2.2.2.1 false l.succ).1
  have hchart : ∀ V : Config g.Y 3, Ecut r.t.rate V < 8*r.t.T → V ∈ chart r.t.τ :=
    fun V hV => DelPairedReverse.chart_of_Ecut ht hguard.2.1 hV
  refine ⟨F1,?_,?_⟩
  · -- measurability of the bias, from its integrability
    intro o E
    have key := hfix g W p₀ ((r.schedule H β R).trialRatio D.b l) (D.allocation false l) rfl
      (by rw [w3]; exact hH3.trans hbj) w2 hin
      (irregularWeights (r.schedule H β R) hs r.φ D.b (D.incoming false) (D.incoming true)
        l.castSucc) (by rw [w2]; exact hD.2.2.2.2.2.1 l.castSucc) (projected K f l.castSucc) F1
      (by rw [w2]; exact F3) (by rw [w2,w3,w4]; exact F4)
    have hpos : 0 < D.b l.val := hD.2.2.2.1.1.2.2.1 l.val l.isLt.le
    have hbθ : W.b*(r.schedule H β R).trialRatio D.b l = D.b (l.val+1 : ℕ) := by
      rw [w3]; unfold Schedule.trialRatio
      rw [mul_div_cancel₀ _ hpos.ne']; push_cast; rfl
    have hUU : ∀ V ∈ chart r.t.τ, W.output ((r.schedule H β R).trialRatio D.b l) V =
        (D.laws false).U l.succ V := by
      intro V hV
      rw [((hD.1 false).1.2.2 l V hV).2]
      unfold ConditionalData.output
      rw [mul_comm,hbθ,w1,w2,w3,w4,w5,w6]
      push_cast
      rfl
    have hμ : omittedLaw W.tests (W.b*(r.schedule H β R).trialRatio D.b l)
        (W.output ((r.schedule H β R).trialRatio D.b l)) E =
          omittedLaw r.t (D.b (l.val+1 : ℕ)) ((D.laws false).U l.succ) E := by
      rw [w2,hbθ]
      exact DelDiskChange.omitted_congr r.t _ hUU E
    have hlev : levelOmission (D.laws false) r.t D.b l.succ E =
        omittedLaw r.t (D.b (l.val+1 : ℕ)) ((D.laws false).U l.succ) E := by
      unfold levelOmission
      split
      · next h =>
          rw [h]
          exact (DelDiskChange.omitted_empty hguard _ _).symm
      · rfl
    have hi := key.1 o E
    rw [hμ] at hi
    rw [hlev]
    refine hi.aemeasurable.congr (Filter.Eventually.of_forall fun V => ?_)
    exact delReverseCost_eq D l u c (projected K f l.castSucc) o V W w1 w2 w3 w4 w5 w6
  -- the minimum, made measurable
  have hτ : 0 < r.t.τ := ht.2.2.2.2.1
  have hchm : MeasurableSet (chart r.t.τ : Set (Config g.Y 3)) :=
    (CompactLocalCentres.isOpen_chart _).measurableSet
  have hsub : (chart r.t.τ : Set (Config g.Y 3)) ⊆ chart (8*r.t.τ) :=
    fun V hV e => (hV e).trans (by linarith)
  have hcont : ContinuousOn Sstar (chart r.t.τ) := by
    have h := hRC.1
    rw [w2] at h
    exact continuousOn_pi.2 fun x => (h x).mono hsub
  classical
  have hne : Nonempty (Sph 3) := ⟨⟨EuclideanSpace.single 0 1,by simp⟩⟩
  let q₀ : Config g.X 3 := fun _ => Classical.choice hne
  refine ⟨Set.piecewise (chart r.t.τ) Sstar (fun _ => q₀),
    hcont.measurable_piecewise continuousOn_const hchm,
    ⟨Sstar,by rw [← w3,← w4]; exact hSs.1,fun V hV => Set.piecewise_eq_of_mem _ _ _ hV⟩,?_⟩
  intro o A Wn hoA hsubset
  have hinc : IncrementMatch true r.t.τ 1 r.η r.s₀ W.incoming.U W.incoming.U := by
    rw [w4]; exact ((hD.2.1 l.castSucc).1 false).2
  obtain ⟨κ,hκm,hκ⟩ := hPR g rfl W p₀ ((r.schedule H β R).trialRatio D.b l)
    (D.allocation false l) w2 q5 (by rw [w3]; exact hH1.trans hbj) (by rw [← w2]; exact q7)
    (by rw [← w2]; exact q8) hWin hinc q6.symm q9 q10 q11 (by rw [← w2]; exact q13) q12 q3 q4
    Sstar (by rw [w1]; exact hSs) hRC o A Wn hoA hsubset
  refine ⟨κ,hκm,?_,?_,?_,?_⟩
  · intro V V' h1 h2 h3
    obtain ⟨x1,-⟩ := hκ V V' h1 h2 h3
    refine x1.mono fun z hz => ⟨hz.1,fun x hx => ?_⟩
    rw [Set.piecewise_eq_of_mem _ _ _ (hchart V h1),Set.piecewise_eq_of_mem _ _ _ (hchart V' h2)]
    exact hz.2 x hx
  · intro V V' h1 h2 h3
    obtain ⟨-,x2,-⟩ := hκ V V' h1 h2 h3
    have hle : 1+Cp*Real.exp (-c₁*W.b) ≤ 1+Cp := by
      have hb : 0 ≤ W.b := by rw [w3]; linarith
      have h : Real.exp (-c₁*W.b) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith
      nlinarith
    have hsmul : ∀ m : Measure (Config g.X 3),
        ENNReal.ofReal (1+Cp*Real.exp (-c₁*W.b)) • m ≤ ENNReal.ofReal (1+Cp) • m :=
      fun m => Measure.le_intro fun s _ _ => by
        simp only [Measure.smul_apply,smul_eq_mul]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) _
    refine (x2.trans (hsmul _)).trans_eq ?_
    exact congrArg (fun m : Measure (Config g.X 3) => ENNReal.ofReal (1+Cp) • m)
      (hKform V (hchart V h1)).symm
  · intro V V' h1 h2 h3
    obtain ⟨-,-,x3,-⟩ := hκ V V' h1 h2 h3
    refine x3.trans_eq ?_
    rw [w3]
    exact congrArg (fun m : Measure (Config g.X 3) =>
      ENNReal.ofReal (Real.exp (eps*D.b l.val)) • m) (hKform V' (hchart V' h2)).symm
  · intro V V' h1 h2 h3
    obtain ⟨-,-,-,x4⟩ := hκ V V' h1 h2 h3
    have := hκm
    have hfb : ∃ C, ∀ q, ‖f q‖ ≤ C := by
      obtain ⟨Cf,-,h⟩ := DelDiskChange.bounded_smooth hf2
      exact ⟨Cf,h⟩
    have key := x4 (projected K f l.castSucc) F1 F2 (w2.symm ▸ F3)
    have e1 : projected K f l.succ V = projectedTest W p₀ (projected K f l.castSucc) V :=
      hproj f hf1 hfb V (hchart V h1)
    have e2 : projected K f l.succ V' = projectedTest W p₀ (projected K f l.castSucc) V' :=
      hproj f hf1 hfb V' (hchart V' h2)
    have b1 : DelReverseCost W p₀ u c (projected K f l.castSucc) o V = biasAt D u c K f l o V :=
      delReverseCost_eq D l u c (projected K f l.castSucc) o V W w1 w2 w3 w4 w5 w6
    have b2 : DelReverseCost W p₀ u c (projected K f l.castSucc) o V' =
        biasAt D u c K f l o V' :=
      delReverseCost_eq D l u c (projected K f l.castSucc) o V' W w1 w2 w3 w4 w5 w6
    rw [e1,e2]
    refine cost_of_bias (κ (V,V')) F1 hCp.le (Real.exp_pos _).le
      ((DelDiskChange.reverseCost_nonneg W p₀ u c (projected K f l.castSucc) o V).trans_eq b1)
      ((DelDiskChange.reverseCost_nonneg W p₀ u c (projected K f l.castSucc) o V').trans_eq b2)
      (key.trans_eq ?_)
    rw [w3,b1,b2]

end SigmaModel.DelRefinedLaws
