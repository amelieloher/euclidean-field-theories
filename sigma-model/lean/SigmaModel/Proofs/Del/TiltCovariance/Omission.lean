module

public import SigmaModel.Proofs.Del.Reserved
public import SigmaModel.Statements.Del.Finiteness
public import SigmaModel.Statements.Hist.OmissionAssembly
public import SigmaModel.Proofs.Del.CombinedCost.Reverse
public import SigmaModel.Proofs.Gap.ChainReverse
public import SigmaModel.Proofs.Gap.GradCosts
public import SigmaModel.Proofs.Grad.ProjectionVariance.Basic
public import SigmaModel.Proofs.Hist.EndKernels.Closed.HistoryInitialKernel
public import SigmaModel.Proofs.Hist.ObservationKernel.Closed.HistoryObservationKernel
public import SigmaModel.Proofs.Hist.Omission.Closed.HistorySiteOmission
public import SigmaModel.Proofs.Compact.Transfer.Reserved

/-!
# `DelOmissionL2` with the positivity of the reserved bond penalty (P2:L6292–6297)

`DelOmissionL2.proof_of_reserved` is the statement `DelOmissionL2.Stmt` with the positivity of the
reserved bond penalty, `∀ u ≥ r.t.ε, 0 < r.t.B r.t.δ u`, as a separate hypothesis. The paper takes
it from the choice `C₁ √δ < ε` (P2:L1477–1480) and the omission bounds `p.cpt.omit` use it. Valid
rules contain it (`Del.Rules.Valid.reserved`), which gives `DelOmissionL2.proof`.

At each reverse step Jensen's inequality moves the square inside the kernel. The input marginal
bound of `p.cpt.omit` then dominates the image of an omitted law by the law of the level below
without omissions, and at level zero by the law of the torus.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open Compact Hist Stiff Grad Del

namespace DelOmissionL2

/-- Jensen's inequality for the square, with no integrability assumption. -/
private theorem ofReal_sq_integral_le {A : Type*} [MeasurableSpace A] (κ : Measure A)
    [IsProbabilityMeasure κ] {g : A → ℝ} (hg : Measurable g) :
    ENNReal.ofReal ((∫ x, g x ∂κ) ^ 2) ≤ ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂κ := by
  by_cases h2 : Integrable (fun x => g x ^ 2) κ
  · have h1 : Integrable g κ :=
      ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 h2).integrable (by norm_num)
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (.of_forall fun _ => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    set c := ∫ x, g x ∂κ with hc
    have h0 : 0 ≤ ∫ x, (g x - c) ^ 2 ∂κ := integral_nonneg fun _ => sq_nonneg _
    have h3 : Integrable (fun x => g x ^ 2 - 2 * c * g x) κ := h2.sub (h1.const_mul _)
    have he : (fun x => (g x - c) ^ 2) = fun x => (g x ^ 2 - 2 * c * g x) + c ^ 2 := by
      funext x
      ring
    rw [he, integral_add h3 (integrable_const _), integral_sub h2 (h1.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul, ← hc] at h0
    linarith only [h0]
  · have htop : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂κ = ⊤ := by
      by_contra h
      exact h2 ((lintegral_ofReal_ne_top_iff_integrable
        (hg.pow_const 2).aestronglyMeasurable (.of_forall fun _ => sq_nonneg _)).1 h)
    rw [htop]
    exact le_top

/-- Iterated integration against images of a family of laws. -/
private theorem lintegral_lintegral_map {S A B : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace B] (μ : Measure S) {κ : S → Measure A} (hκ : AEMeasurable κ μ)
    {u : A → B} (hu : Measurable u) {G : B → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ s, ∫⁻ x, G x ∂(κ s).map u ∂μ = ∫⁻ x, G x ∂(μ.bind κ).map u := by
  have hGu : AEMeasurable (fun a => G (u a)) (μ.bind κ) := (hG.comp hu).aemeasurable
  rw [lintegral_map hG hu, Measure.lintegral_bind hκ hGu]
  simp only [lintegral_map hG hu]

/-- The first stage: the reverse laws of the omitted laws are dominated by the torus law,
P2:L1895–1899 at `i = -1`. -/
private theorem initial_step {n : ℕ} (hn : 3 ≤ n) (t : Tests) (ht : t.Valid)
    (hres : ∀ u ≥ t.ε, 0 < t.B t.δ u) (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (hC : 1 ≤ C)
    (hc₀ : 0 < c₀) (hcPath : 0 < cPath) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R] [LinearOrder (InitialLabel R)],
      CutoffGuards (R := R) (n := n) t →
    ∀ d : StepData (Site R R) Empty (Site R R) (InitialLabel R) n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → InitialStep d t →
    ∀ (E : Finset (Site R R)) (G : Config (Site R R) n → ℝ≥0∞), Measurable G →
      ∫⁻ q, ∫⁻ x, G x ∂(d.weights ∅).reverse (spinState q)
          ∂omittedLaw t d.b (initialEnergy d.b fun q => d.Z ∅ (spinState q)) E ≤
        ∫⁻ x, G x ∂torusLaw d.b R R n := by
  obtain ⟨c, b₀, hc, hb₀, hom⟩ := historyInitialOmissionAssembly HistoryInitialKernel.proof
    HistorySiteOmission.proof CompactReservedBonds.proof n hn t ht hres C P c₀ cPath hC hc₀ hcPath
  refine ⟨b₀, hb₀, ?_⟩
  intro R hR _ _ hg d hb hd hs hstep E G hG
  obtain ⟨n1, -, n3, n4, -, -⟩ := HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcPath
    R hR _ _ _ d hd hs ∅ MeasurableSet.empty
  have := n1
  have hu : Measurable (fun z : State (Site R R) Empty n × d.Collection =>
      (Collection.undo z.2 z.1).1) := n4
  have hbound := (hom R hR hg d hb hd hs hstep E).2.1
  set μ := omittedLaw t d.b (initialEnergy d.b fun q => d.Z ∅ (spinState q)) E
  have hjoint : Measurable (fun q : Config (Site R R) n => (d.weights ∅).joint (spinState q)) :=
    (HistoryObservationKernel.measurable_joint _ n3).comp GapChainReverse.measurable_spinState
  have hrev (q : Config (Site R R) n) : (d.weights ∅).reverse (spinState q) =
      ((d.weights ∅).joint (spinState q)).map (fun z => (Collection.undo z.2 z.1).1) := by
    unfold HistoryWeights.joint
    rw [Measure.map_map hu measurable_prodMk_left]
    rfl
  simp only [hrev]
  rw [lintegral_lintegral_map μ hjoint.aemeasurable hu hG]
  refine lintegral_mono' (hbound.trans (Measure.le_iff'.mpr fun A => ?_)) le_rfl
  rw [Measure.smul_apply, smul_eq_mul]
  refine mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_))
  have h1 : 0 ≤ c * d.b * E.card :=
    mul_nonneg (mul_nonneg hc.le (zero_le_one.trans (hb₀.trans hb))) (Nat.cast_nonneg _)
  linarith only [h1]

/-- An observation step: the reverse laws of the omitted laws are dominated by the incoming
compact law, P2:L1895–1899 at `0 ≤ i < J`. -/
private theorem observation_step {n : ℕ} (hn : 3 ≤ n) (t : Tests) (ht : t.Valid)
    (hres : ∀ u ≥ t.ε, 0 < t.B t.δ u) {φ : ℝ → ℝ} (hφ : IsBump φ) (C : ℝ) (P : ℕ)
    (c₀ cPath : ℝ) (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcPath : 0 < cPath) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ (g : Grid), g.Legal → ∀ [LinearOrder g.TestLabel],
      CutoffGuards (R := g.fine) (n := n) t → CutoffGuards (R := g.coarse) (n := n) t →
    ∀ d : StepData g.X g.Y g.Y g.TestLabel n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    ∀ (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n) (θ : ℝ) (a : Allocation g),
      1 / 2 ≤ θ → θ ≤ 2 → ObservationStep g d φ t U S θ a →
    ∀ j : ℕ, g.LocalCentres t.τ j S →
    ∀ (E : Finset g.Y) (G : Config g.X n → ℝ≥0∞), Measurable G →
      ∫⁻ V, ∫⁻ x, G x ∂(g.reverseJoint φ t d.b U S (d.weights ∅) V).map
            (fun z => (Collection.undo z.2 z.1).1)
          ∂omittedLaw t (d.b * θ) (g.nextEnergy φ t d.b (d.b * θ) U S (d.Z ∅)) E ≤
        ∫⁻ x, G x ∂compactLaw t d.b U := by
  obtain ⟨c, b₀, hc, hb₀, hom⟩ := historyObservationOmissionAssembly HistoryObservationKernel.proof
    HistorySiteOmission.proof CompactReservedBonds.proof n hn φ hφ t ht hres C P c₀ cPath hC hc₀
    hcPath
  refine ⟨b₀, hb₀, ?_⟩
  intro g hgl _ hg hg' d hb hd hs U S θ a hθ hθ' hstep j hS E G hG
  have hτ : 0 < t.τ := ht.2.2.2.2.1
  have hsmooth := GapChainReverse.centres_smooth hτ hS
  obtain ⟨-, -, -, -, hmeas, -⟩ := HistoryObservationKernel.proof n hn φ hφ t C P
    c₀ cPath hC hc₀ hcPath g hgl hg hg' d hd hs U S θ a hθ hθ' hstep hsmooth
  obtain ⟨-, -, -, n4, -, -⟩ := HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcPath
    g.coarse hgl.1 _ _ _ d hd hs ∅ MeasurableSet.empty
  have hu : Measurable (fun z : State g.X g.Y n × d.Collection =>
      (Collection.undo z.2 z.1).1) := n4
  have hbound := (hom g hgl hg hg' d hb hd hs U S θ a hθ hθ' hstep hsmooth E).2.1
  set μ := omittedLaw t (d.b * θ) (g.nextEnergy φ t d.b (d.b * θ) U S (d.Z ∅)) E
  have hchart : ∀ᵐ V ∂μ, V ∈ chart t.τ := DelCombinedCost.ae_omittedLaw_chart _ _ _ _
  have hrev : AEMeasurable (g.reverseJoint φ t d.b U S (d.weights ∅)) μ := by
    have hm : MeasurableSet (chart t.τ : Set (Config g.Y n)) :=
      (CompactLaws.isOpen_chart _).measurableSet
    rw [← Measure.restrict_eq_self_of_ae_mem hchart,
      aemeasurable_restrict_iff_comap_subtype hm]
    exact (Measure.measurable_of_measurable_coe
      (fun V : (chart t.τ : Set (Config g.Y n)) =>
        g.reverseJoint φ t d.b U S (d.weights ∅) V) hmeas).aemeasurable
  rw [lintegral_lintegral_map μ hrev hu hG]
  refine lintegral_mono' (hbound.trans (Measure.le_iff'.mpr fun A => ?_)) le_rfl
  rw [Measure.smul_apply, smul_eq_mul]
  refine mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_))
  have h1 : 0 ≤ c * d.b * E.card :=
    mul_nonneg (mul_nonneg hc.le (zero_le_one.trans (hb₀.trans hb))) (Nat.cast_nonneg _)
  linarith only [h1]

end DelOmissionL2

open DelOmissionL2 in
/-- `DelOmissionL2.Stmt` under the positivity of the reserved bond penalty. -/
theorem DelOmissionL2.proof_of_reserved :
    ∀ (n L : ℕ) (r : Rules n L), r.Valid → (∀ u ≥ r.t.ε, 0 < r.t.B r.t.δ u) →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (H β : ℝ) (R : ℕ), H₀ ≤ H → ∀ hs : (r.schedule H β R).Valid,
    ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
    ∀ K : ReverseKernels (r.schedule H β R) hs false,
      ReverseIdentities D r.φ r.t K →
    ∀ f : Config ((r.schedule H β R).LevelSite false 0) n → ℂ,
      Measurable f → ∀ i, Measurable (projected K f i) ∧
      ∀ E, (∫⁻ q, ENNReal.ofReal (‖projected K f i q‖^2)
        ∂levelOmission (D.laws false) r.t D.b i E) ≤
        (letI : NeZero ((r.schedule H β R).sideAt false 0) :=
           (r.schedule H β R).levelNeZero hs false 0
         ∫⁻ q, ENNReal.ofReal (‖f q‖^2) ∂torusLaw β
           ((r.schedule H β R).sideAt false 0) ((r.schedule H β R).sideAt false 0) n) := by
  intro n L r hr hres
  have hr' := hr
  obtain ⟨hn, -, -, hφ, ht, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCm,
    hcD, hcP, -⟩ := hr'
  obtain ⟨b₁, hb₁, hinit⟩ := initial_step hn r.t ht hres r.Cmove r.Pmove r.cDrop r.cPath
    hCm hcD hcP
  obtain ⟨b₂, -, hobs⟩ := observation_step hn r.t ht hres hφ r.Cmove r.Pmove r.cDrop r.cPath
    hCm hcD hcP
  refine ⟨max b₁ b₂, hb₁.trans (le_max_left _ _), ?_⟩
  intro H β R hH hs D hD K hK f hf
  obtain ⟨hK0, hKs, -, -, hKi, hKstep⟩ := hK
  let s := r.schedule H β R
  have hside := hs.2.2.2.2.2.2.2.2.1 false
  obtain ⟨hhist, -, hobsB, hclock, hguard, -⟩ := hD
  obtain ⟨hlaw, h0, h1, -⟩ := hhist false
  obtain ⟨⟨-, hb0, hbpos, hbratio⟩, -, hbH, -⟩ := hclock
  have hlevel (i : Fin (s.J + 1)) (E : Finset (s.LevelSite false i)) :
      letI := s.levelNeZero hs false i
      levelOmission (D.laws false) r.t D.b i E =
        omittedLaw r.t (D.b i.val) ((D.laws false).U i) E := by
    let := s.levelNeZero hs false i
    unfold levelOmission
    split
    · next h =>
      rw [h]
      exact (GradProjectionVariance.omittedLaw_empty (hguard false i).1 _ _).symm
    · rfl
  have hbig (i : ℕ) (hi : i ≤ s.J) : max b₁ b₂ ≤ D.b i := hH.trans (hbH i hi)
  -- The bound for one real test, at all levels and for all omissions.
  have main (g : Config (s.LevelSite false 0) s.n → ℝ) (hg : Measurable g) :
      letI : NeZero (s.sideAt false 0) := s.levelNeZero hs false 0
      ∀ i : Fin (s.J + 1), Measurable (K.test g i) ∧
        ∀ E, ∫⁻ q, ENNReal.ofReal (K.test g i q ^ 2)
            ∂levelOmission (D.laws false) r.t D.b i E ≤
          ∫⁻ q, ENNReal.ofReal (g q ^ 2)
            ∂torusLaw β (s.sideAt false 0) (s.sideAt false 0) n := by
    intro i
    induction i using Fin.induction with
    | zero =>
      let := s.levelNeZero hs false 0
      let : NeZero (s.sideAt false 0) := s.levelNeZero hs false 0
      let : LinearOrder (InitialLabel (s.sideAt false 0)) := (D.initial false).order
      have := hK0
      have hm : Measurable (K.test g 0) :=
        (hg.stronglyMeasurable.integral_kernel (κ := K.initial)).measurable
      refine ⟨hm, fun E => ?_⟩
      obtain ⟨rp, rs, hstep, hpb, hZi⟩ := h0
      have hpb' : (D.initial false).data.b = β := hpb
      have hb0' : D.b 0 = β := hb0
      have hb : b₁ ≤ (D.initial false).data.b := by
        rw [hpb', ← hb0']
        exact (le_max_left _ _).trans (hbig 0 (Nat.zero_le _))
      have h := hinit (s.sideAt false 0) (hside 0 (Nat.zero_le _)) (hguard false 0).1
        (D.initial false).data hb rp rs hstep E (fun x => ENNReal.ofReal (g x ^ 2))
        (hg.pow_const 2).ennreal_ofReal
      have hlawE : levelOmission (D.laws false) r.t D.b 0 E =
          omittedLaw r.t (D.initial false).data.b
            (initialEnergy (D.initial false).data.b
              fun q => (D.initial false).data.Z ∅ (spinState q)) E := by
        have hbb : D.b ((0 : Fin (s.J + 1)).val : ℤ) = (D.initial false).data.b := by
          rw [hpb']
          exact hb0
        refine (hlevel 0 E).trans ?_
        rw [hbb]
        refine Gap.omittedLaw_congr (fun q hq => ?_) E
        rw [(hlaw.2.1 q hq).2, hZi, hpb']
        rfl
      rw [hlawE]
      refine le_trans (lintegral_mono_ae ?_) (h.trans_eq (by rw [hpb']))
      filter_upwards [DelCombinedCost.ae_omittedLaw_chart r.t _ _ E] with q hq
      have hKq : K.initial q = ((D.initial false).data.weights ∅).reverse (spinState q) :=
        hKi q hq
      have : IsProbabilityMeasure (K.initial q) := hK0.isProbabilityMeasure q
      exact (ofReal_sq_integral_le (K.initial q) hg).trans_eq
        (congrArg (fun μ => ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ) hKq)
    | succ i ih =>
      have := hKs i
      have hm : Measurable (K.test g i.succ) :=
        (ih.1.stronglyMeasurable.integral_kernel (κ := K.steps i)).measurable
      refine ⟨hm, fun E => ?_⟩
      let := s.levelNeZero hs false i.castSucc
      let := s.levelNeZero hs false i.succ
      let := (D.steps false i).order
      obtain ⟨rp, rs, hstep, -, hpb, hZ⟩ := h1 i
      obtain ⟨hleg, -, -, -, -, -, -, -, ⟨Sstar, hcen⟩, -⟩ := hobsB false i
      have hθ := hbratio i.val i.isLt
      have hbi : 0 < D.b i.val := hbpos i.val i.isLt.le
      have hmul : (D.steps false i).data.b * s.trialRatio D.b i = D.b (i.val + 1 : ℕ) := by
        rw [hpb]
        change D.b i.val * (D.b (i.val + 1) / D.b i.val) = D.b (i.val + 1 : ℕ)
        rw [mul_div_cancel₀ _ hbi.ne']
        push_cast
        rfl
      have hb : b₂ ≤ (D.steps false i).data.b := by
        rw [hpb]
        exact (le_max_right _ _).trans (hbig i.val i.isLt.le)
      have h := hobs (s.grid hs false i) hleg (hguard false i.castSucc).1
        (hguard false i.succ).1 (D.steps false i).data hb rp rs _ _ _ _ hθ.1 hθ.2 hstep _
        hcen.2.1 E (fun x => ENNReal.ofReal (K.test g i.castSucc x ^ 2))
        (ih.1.pow_const 2).ennreal_ofReal
      have hlawE : levelOmission (D.laws false) r.t D.b i.succ E =
          omittedLaw r.t ((D.steps false i).data.b * s.trialRatio D.b i)
            ((s.grid hs false i).nextEnergy r.φ r.t (D.steps false i).data.b
              ((D.steps false i).data.b * s.trialRatio D.b i) ((D.laws false).U i.castSucc)
              ((D.laws false).centres i) ((D.steps false i).data.Z ∅)) E := by
        refine (hlevel i.succ E).trans ?_
        rw [hmul]
        refine Gap.omittedLaw_congr (fun V hV => ?_) E
        rw [(hlaw.2.2 i V hV).2, hZ, hpb]
        rfl
      have hprev : compactLaw r.t (D.steps false i).data.b ((D.laws false).U i.castSucc) =
          levelOmission (D.laws false) r.t D.b i.castSucc ∅ := by
        rw [hlevel i.castSucc ∅, hpb]
        exact (GradProjectionVariance.omittedLaw_empty (hguard false i.castSucc).1 _ _).symm
      rw [hlawE]
      refine le_trans (lintegral_mono_ae ?_) (h.trans ?_)
      · filter_upwards [DelCombinedCost.ae_omittedLaw_chart r.t _ _ E] with V hV
        have hKV : K.steps i V = ((s.grid hs false i).reverseJoint r.φ r.t
            (D.steps false i).data.b ((D.laws false).U i.castSucc) ((D.laws false).centres i)
            ((D.steps false i).data.weights ∅) V).map
              (fun z => (Collection.undo z.2 z.1).1) := by
          rw [hpb]
          exact hKstep i V hV
        have : IsProbabilityMeasure (K.steps i V) := (hKs i).isProbabilityMeasure V
        exact (ofReal_sq_integral_le (K.steps i V) ih.1).trans_eq
          (congrArg (fun μ => ∫⁻ x, ENNReal.ofReal (K.test g i.castSucc x ^ 2) ∂μ) hKV)
      · exact le_of_eq_of_le
          (congrArg (fun μ => ∫⁻ x, ENNReal.ofReal (K.test g i.castSucc x ^ 2) ∂μ) hprev)
          (ih.2 ∅)
  intro i
  obtain ⟨m1, b1⟩ := main (fun q => (f q).re) (Complex.measurable_re.comp hf) i
  obtain ⟨m2, b2⟩ := main (fun q => (f q).im) (Complex.measurable_im.comp hf) i
  refine ⟨(Complex.measurable_ofReal.comp m1).add
    (measurable_const.mul (Complex.measurable_ofReal.comp m2)), fun E => ?_⟩
  have hsq (z : ℂ) : ENNReal.ofReal (‖z‖ ^ 2) =
      ENNReal.ofReal (z.re ^ 2) + ENNReal.ofReal (z.im ^ 2) := by
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), Complex.sq_norm,
      Complex.normSq_apply, sq, sq]
  have hre (q) : (projected K f i q).re = K.test (fun q => (f q).re) i q := by simp [projected]
  have him (q) : (projected K f i q).im = K.test (fun q => (f q).im) i q := by simp [projected]
  simp only [hsq, hre, him]
  have h2 : Measurable (fun q => ENNReal.ofReal ((f q).re ^ 2)) :=
    ((Complex.measurable_re.comp hf).pow_const 2).ennreal_ofReal
  rw [lintegral_add_left (m1.pow_const 2).ennreal_ofReal]
  exact (add_le_add (b1 E) (b2 E)).trans_eq (lintegral_add_left h2 _).symm

/-- P2:L6292–6294, for all valid rules. -/
theorem DelOmissionL2.proof : DelOmissionL2.Stmt := fun n L r hr =>
  DelOmissionL2.proof_of_reserved n L r hr hr.reserved

end SigmaModel
