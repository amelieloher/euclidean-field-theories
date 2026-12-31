module

public import SigmaModel.Proofs.Del.DiskChange.Overlap
public import SigmaModel.Proofs.Del.PairedReverse.Main
public import SigmaModel.Statements.Del.Combined
import SigmaModel.Proofs.Del.ReverseCost

/-!
# Assembly of p.del.disk
The biases of `DelRefinedLaws` are bounded by `Ucost`: `DelCombinedCost` on the chain.
P2:L3731-3739, L4524-4528.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory
open scoped ENNReal ContDiff

namespace SigmaModel.DelDiskChange

theorem omitted_congr {R n : ℕ} [NeZero R] (t : Tests) (b : ℝ)
    {U U' : Config (Site R R) n → ℝ} (h : ∀ q ∈ chart t.τ, U q = U' q)
    (E : Finset (Site R R)) : omittedLaw t b U E = omittedLaw t b U' E := by
  have hw : compactWeight t b U = compactWeight t b U' := by
    funext q; unfold compactWeight; split_ifs with hq
    · rw [h q hq]
    · rfl
  have ho : omittedWeight t b U E = omittedWeight t b U' E := by
    funext q; unfold omittedWeight; split_ifs with hq
    · rw [h q hq.1]
    · rfl
  unfold omittedLaw compactZ
  rw [hw,ho]

theorem compact_congr {R n : ℕ} [NeZero R] (t : Tests) (b : ℝ)
    {U U' : Config (Site R R) n → ℝ} (h : ∀ q ∈ chart t.τ, U q = U' q) :
    compactLaw t b U = compactLaw t b U' := by
  have hw : compactWeight t b U = compactWeight t b U' := by
    funext q; unfold compactWeight; split_ifs with hq
    · rw [h q hq]
    · rfl
  unfold compactLaw compactZ
  rw [hw]

/-- P2:L926-927. All cutoffs positive implies the bound on the cutoff energy. -/
theorem omitted_empty {R n : ℕ} [NeZero R] {t : Tests}
    (hg : CutoffGuards (R := R) (n := n) t) (b : ℝ) (U : Config (Site R R) n → ℝ) :
    omittedLaw t b U ∅ = compactLaw t b U := by
  have hT : 0 < t.T := hg.1.2.2.2.2.2.2.2.1
  have h : omittedWeight t b U ∅ = compactWeight t b U := by
    funext q
    unfold omittedWeight compactWeight
    by_cases hq : q ∈ chart t.τ
    · by_cases hE : Ecut t.rate q < 8*t.T
      · simp [hq,hE]
      · have h0 : ∃ x, t.χ q x = 0 := by
          by_contra hne
          push Not at hne
          apply hE
          have h1 : ∀ x, weightedEnergy t.rate q x ≤ 3*t.T := by
            intro x
            have h2 : t.Ezero q x/t.T < 2 := by
              by_contra h3
              exact hne x (t.cut.zero _ (not_lt.1 h3))
            rw [div_lt_iff₀ hT] at h2
            have h3 := (hg.2.2 q x).2
            linarith
          have h2 : Ecut t.rate q ≤ 3*t.T := ciSup_le h1
          linarith
        obtain ⟨x,hx⟩ := h0
        simp only [hq,hE,and_false,ite_false,ite_true]
        rw [Finset.prod_eq_zero (Finset.mem_univ x) hx,mul_zero]
    · simp [hq]
  unfold omittedLaw compactLaw
  rw [h]

variable {L : ℕ} {r : Rules 3 L} {H β : ℝ} {R : ℕ} {hs : (r.schedule H β R).Valid}

/-- The reserved penalties are positive from ε on. P2:L1477–1480. -/
theorem reserved (hr : r.Valid) : ∀ s ≥ r.t.ε, 0 < r.t.B r.t.δ s := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,
    -,-,-,-,-,-,-,-,-,-,-,-,h⟩ := hr
  exact h

theorem observation_input (hr : r.Valid) {D : Chain (r.schedule H β R) hs}
    (hD : r.ChainValid D) (l : Fin (r.schedule H β R).J) :
    letI := (D.steps false l).order
    let g := (r.schedule H β R).grid hs false l
    let p := (D.steps false l).data
    ∀ W : ConditionalData g 2, W.φ = r.φ → W.tests = r.t → W.b = D.b l.val →
      W.incoming = D.incoming false l → W.centres = (D.laws false).centres l →
      W.Z = (D.laws false).Zstep l →
      (∃ Sstar, CompactCentreEstimates g r.φ W.incoming W.b r.t.τ r.t.kpen
        r.t.δ r.t.σ r.Cc r.ac r.Ader r.j Sstar W.centres) →
      GradObservationInput W p ((r.schedule H β R).trialRatio D.b l) (D.allocation false l)
        r.Cmove r.α r.cDrop r.cPath r.Pmove r.s₀ := by
  intro g p W h1 h2 h3 h4 h5 h6 hS
  obtain ⟨hH,hL,hO,hC,hG,hM,hI,-,-⟩ := hD
  obtain ⟨hE,-,hstep,-⟩ := hH false
  obtain ⟨a1,a2,a3,a4,a5,a6⟩ := hstep l
  obtain ⟨-,-,hpos,hrat⟩ := hC.1
  have hτ : 0 < r.t.τ := hr.2.2.2.2.1.2.2.2.2.1
  have hra := hrat l.val l.isLt
  refine ⟨(hO false l).1,?_,?_,?_,?_,?_,?_,?_,a1,a2,?_,a4,?_,?_⟩
  · rw [h1]; exact hr.2.2.2.1
  · exact_mod_cast hra.1
  · exact_mod_cast hra.2
  · rw [h3]; exact a5.symm
  · rw [h6]; exact a6
  · rw [h2]; exact (hG false l.castSucc).1
  · rw [h2]; exact (hG false l.succ).1
  · exact (hI l).2.1
  · rw [h1,h2,h4,h5]; exact a3
  · obtain ⟨Sstar,hS⟩ := hS
    have h7 := DelPairedReverse.centres_smooth (g := g) (τ := 2*r.t.τ) (j := r.j) (S := W.centres)
    have h8 := hS.2.1
    rw [h2]
    have he : normalizedExtension (fun V x => (W.centres V x : Amb 3)) =
        fun v x => normalizedExtension (fun V => (W.centres V x : Amb 3)) v := by
      funext v x
      unfold normalizedExtension
      split <;> rfl
    rw [he,contDiffOn_pi]
    intro x
    refine (h8.2.2 x).mono ?_
    rintro v ⟨hv,h⟩
    exact ⟨hv,fun e => (h e).trans (by linarith)⟩

theorem siteSq_nonneg {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (f : Config X n → ℂ)
    (q : Config X n) (x : X) : 0 ≤ complexSiteSq f q x := by
  unfold complexSiteSq siteDerivativeSq
  positivity

theorem removal_nonneg {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
    (h : StepData X Y (Site R R) J n) (u₀ : ℝ) (o : Site R R)
    (f : Config X n → ℂ) (r : State X Y n) : 0 ≤ historyRemoval h u₀ (some o) f r := by
  unfold historyRemoval StepData.form
  refine integral_nonneg fun γ => Finset.sum_nonneg fun j _ => ?_
  split
  · exact le_rfl
  · unfold spatialWeight; positivity

theorem reverseCost_nonneg {g : Grid} [LinearOrder g.TestLabel]
    (D : ConditionalData g 2) (p : StepData g.X g.Y g.Y g.TestLabel 3)
    (u c : ℝ) (f : Config g.X 3 → ℂ) (o : g.Y) (V : Config g.Y 3) :
    0 ≤ DelReverseCost D p u c f o V := by
  unfold DelReverseCost residualRemoval
  refine add_nonneg ?_ (mul_nonneg (Real.exp_pos _).le ?_)
  · exact integral_nonneg fun q => integral_nonneg fun γ => Finset.sum_nonneg fun x _ =>
      mul_nonneg (Real.exp_pos _).le (siteSq_nonneg _ _ _)
  · exact integral_nonneg fun q => removal_nonneg p u o f (q,V)

/-- The supremum over omissions of extended integrals is that of real integrals. -/
theorem iSup_lintegral_le {R n : ℕ} [NeZero R]
    (μ : Finset (Site R R) → Measure (Config (Site R R) n)) (X : Config (Site R R) n → ℝ)
    (h0 : ∀ V, 0 ≤ X V) (hi : ∀ E, Integrable X (μ E)) :
    ⨆ E, ∫⁻ V, ENNReal.ofReal (X V) ∂μ E ≤
      ENNReal.ofReal (sSup (Set.range fun E => ∫ V, X V ∂μ E)) := by
  refine iSup_le fun E => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hi E) (Filter.Eventually.of_forall h0)]
  exact ENNReal.ofReal_le_ofReal
    (le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self E))

theorem bias_sum (hC : DelCombinedCost.Stmt) (r : Rules 3 L) (hr : r.Valid) (u c : ℝ)
    (hu : 0 < u) (hua : u ≤ r.α/16) (hc : 0 < c) :
    ∃ C' H₀ : ℝ, 0 < C' ∧ 1 ≤ H₀ ∧
    ∀ (H β : ℝ) (R : ℕ) (hs : (r.schedule H β R).Valid), H₀ ≤ H →
    ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D → DelThreeControls r D →
    ∀ K : ReverseKernels (r.schedule H β R) hs false,
    ∀ (f : Config ((r.schedule H β R).LevelSite false 0) 3 → ℂ)
      (l : Fin (r.schedule H β R).J),
      letI := (r.schedule H β R).levelNeZero hs false l.castSucc
      letI := (r.schedule H β R).levelNeZero hs false l.succ
      Measurable (projected K f l.castSucc) →
      ContDiffOn ℝ ∞ (normalizedExtension (projected K f l.castSucc))
        (ambientChart (chart r.t.τ)) →
      costIntegrable r.t (D.b l.val) r.Kvel ((D.laws false).U l.castSucc)
        (irregularWeights (r.schedule H β R) hs r.φ D.b (D.incoming false) (D.incoming true)
          l.castSucc) (projected K f l.castSucc) →
      ∑ o, reverseBias D u c K f l o ≤
        ENNReal.ofReal C' * ENNReal.ofReal (Ucost D r.φ r.t r.Kvel u c K f l) := by
  have hr' := hr
  obtain ⟨-,hL,-,-,-,-,-,-,-,hα,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,hCm,hcD,hcP,hKv,hmb,-⟩ := hr'
  obtain ⟨C',b₀,hC',hb₀,hC⟩ := hC L r.Cmove r.α r.cDrop r.cPath u c r.Kvel r.metricBound hL hCm
    hα hcD hcP hu hua hc hKv (by linarith) r.t (reserved hr) r.Pmove r.s₀
  refine ⟨C',b₀,hC',hb₀,?_⟩
  intro H β R hs hH D hD hT K f l hFm hFs hFi
  let _ := (r.schedule H β R).levelNeZero hs false l.castSucc
  let _ := (r.schedule H β R).levelNeZero hs false l.succ
  let _ := (D.steps false l).order
  obtain ⟨W,w1,w2,w3,w4,w5,w6,-,Sstar,hS,-⟩ := hT l
  have hin := observation_input hr hD l W w1 w2 w3 w4 w5 w6 ⟨Sstar,hS⟩
  have hbH : H ≤ D.b l.val := hD.2.2.2.1.2.2.1 l.val l.isLt.le
  have hmet := hD.2.2.2.2.2.1 l.castSucc
  have hguard := hD.2.2.2.2.1 false l.succ
  have key := hC ((r.schedule H β R).grid hs false l) W (D.steps false l).data
    ((r.schedule H β R).trialRatio D.b l) (D.allocation false l) rfl
    (by rw [w3]; exact hH.trans hbH) w2 hin
    (irregularWeights (r.schedule H β R) hs r.φ D.b (D.incoming false) (D.incoming true)
      l.castSucc) (by rw [w2]; exact hmet) (projected K f l.castSucc) hFm
    (by rw [w2]; exact hFs) (by rw [w2,w3,w4]; exact hFi)
  -- identification of the outgoing laws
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
  have hμ : ∀ E, omittedLaw W.tests (W.b*(r.schedule H β R).trialRatio D.b l)
      (W.output ((r.schedule H β R).trialRatio D.b l)) E =
        omittedLaw r.t (D.b (l.val+1 : ℕ)) ((D.laws false).U l.succ) E := by
    intro E
    rw [w2,hbθ]
    exact omitted_congr r.t _ hUU E
  have hμ₀ : compactLaw W.tests (W.b*(r.schedule H β R).trialRatio D.b l)
      (W.output ((r.schedule H β R).trialRatio D.b l)) =
        compactLaw r.t (D.b (l.val+1 : ℕ)) ((D.laws false).U l.succ) := by
    rw [w2,hbθ]
    exact compact_congr r.t _ hUU
  have hlev : ∀ E, levelOmission (D.laws false) r.t D.b l.succ E =
      omittedLaw r.t (D.b (l.val+1 : ℕ)) ((D.laws false).U l.succ) E := by
    intro E
    unfold levelOmission
    split
    · next h =>
        rw [h]
        exact (omitted_empty hguard.1 _ _).symm
    · rfl
  simp only [hμ,hμ₀,removalCost] at key
  obtain ⟨k1,k2⟩ := key
  have one : ∀ o, reverseBias D u c K f l o ≤ ENNReal.ofReal (sSup (Set.range fun E =>
      ∫ V, DelReverseCost W (D.steps false l).data u c (projected K f l.castSucc) o V
        ∂omittedLaw r.t (D.b (l.val+1 : ℕ)) ((D.laws false).U l.succ) E)) := by
    intro o
    have h := iSup_lintegral_le (fun E => omittedLaw r.t (D.b (l.val+1 : ℕ))
      ((D.laws false).U l.succ) E) (DelReverseCost W (D.steps false l).data u c
        (projected K f l.castSucc) o) (fun V => reverseCost_nonneg W _ u c _ o V) (k1 o)
    refine le_trans (le_of_eq ?_) h
    unfold reverseBias
    refine iSup_congr fun E => ?_
    rw [hlev]
    refine lintegral_congr fun V => ?_
    rw [delReverseCost_eq D l u c (projected K f l.castSucc) o V W w1 w2 w3 w4 w5 w6]
  have hres : ∀ (o : Option _) V, residualRemoval W (D.steps false l).data u o
      (projected K f l.castSucc) V =
        ∫ q, historyRemoval (D.steps false l).data u o (projected K f l.castSucc) (q,V)
          ∂((r.schedule H β R).grid hs false l).conditionalFine r.φ r.t (D.b l.val)
            ((D.laws false).U l.castSucc) ((D.laws false).centres l)
              ((D.steps false l).data.Z ∅) V := by
    intro o V
    unfold residualRemoval compactResidual
    rw [w1,w2,w3,w4,w5,w6,((hD.1 false).2.2.1 l).2.2.2.2.2]
    rfl
  calc ∑ o, reverseBias D u c K f l o ≤ ∑ o, ENNReal.ofReal _ :=
        Finset.sum_le_sum fun o _ => one o
    _ = ENNReal.ofReal (∑ o, _) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro o _
        refine Real.sSup_nonneg ?_
        rintro _ ⟨E,rfl⟩
        exact integral_nonneg fun V => reverseCost_nonneg W _ u c _ o V
    _ ≤ ENNReal.ofReal (C'*Ucost D r.φ r.t r.Kvel u c K f l) := by
        refine ENNReal.ofReal_le_ofReal (k2.trans (le_of_eq ?_))
        simp only [hres]
        rw [w2,w3,w4]
        rfl
    _ = _ := ENNReal.ofReal_mul hC'.le

end SigmaModel.DelDiskChange
