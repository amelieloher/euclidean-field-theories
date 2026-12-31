module

public import SigmaModel.Proofs.Del.StepIncrements.Step
public import SigmaModel.Statements.Grad.InitialAssembly
public import SigmaModel.Proofs.Grad.HistoryBlock.Main
public import SigmaModel.Proofs.Grad.ProjectionVariance.Basic
public import SigmaModel.Proofs.Grad.Metric.Equivalence
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.ObservationKernel.Closed.HistoryObservationKernel

/-!
# The test of every level of the chain is smooth on the chart (P2:L3492–3527, L3606)

`DelStepIncrements`: the increments at `n ≥ 4` differentiate the test `f_i` along the move
paths. The first history (`GradHistoryBlock`) and the projection of one step
(`GradProjectedRegularity`) give smoothness on the chart at every level. Only the hypotheses
of `Del.Rules.ChainValid` are used. Smoothness gives finite gradient costs.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.DelStepIncrements

open Compact Hist Stiff Grad Del

section Torus

variable {R n : ℕ} [NeZero R]

/-- The dual square along a continuous family of covectors. -/
private theorem continuousOn_dualSq_along {τ Kvel : ℝ} (W : Matrix (Site R R) (Site R R) ℝ)
    (d : Config (Site R R) n → ((Site R R → Amb n) →L[ℝ] ℝ)) (hd : ContinuousOn d (chart τ))
    (h2 : ContinuousOn (fun p : Config (Site R R) n × ((Site R R → Amb n) →L[ℝ] ℝ) =>
      dualSq p.1 (metric Kvel W p.1) p.2.toLinearMap) ((chart τ) ×ˢ Set.univ)) :
    ContinuousOn (fun q => dualSq q (metric Kvel W q) (d q).toLinearMap) (chart τ) := by
  have h3 : ContinuousOn (fun q => (q, d q)) (chart τ) := continuousOn_id.prodMk hd
  have h4 : Set.MapsTo (fun q => (q, d q)) (chart τ) ((chart τ) ×ˢ Set.univ) :=
    fun q hq => ⟨hq, Set.mem_univ _⟩
  have h5 := h2.comp h3 h4
  exact h5

/-- The dual square of the derivative of a test smooth on the chart is continuous there. -/
private theorem continuousOn_dualDerivative {τ Kvel : ℝ} (W : Matrix (Site R R) (Site R R) ℝ)
    (hW : ∀ q : Config (Site R R) n, q ∈ chart τ → ∀ v, Tangent q v →
      (1 / 2 : ℝ) * countSq v ≤ metric Kvel W q v)
    {F : Config (Site R R) n → ℝ}
    (hF : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension F) (ambientChart (chart τ))) :
    ContinuousOn (fun q => dualSq q (metric Kvel W q) (derivative F q).toLinearMap)
      (chart τ) := by
  have hamb : Continuous (Bg.ambientConfig : Config (Site R R) n → Site R R → Amb n) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have hd : ContinuousOn (fun q => derivative F q) (chart τ) :=
    (hF.continuousOn_fderiv_of_isOpen (CompactLocalCentres.isOpen_ambientChart _
      (CompactLaws.isOpen_chart τ)) (by simp)).comp hamb.continuousOn fun q hq =>
        CompactLocalCentres.ambientChart_coe _ q hq
  exact continuousOn_dualSq_along W (derivative F) hd
    (GradMetricDual.proof R n τ Kvel (1 / 2) (by norm_num) W hW).2

/-- The squared dual gradient of a test smooth on the chart is continuous there. -/
theorem continuousOn_complexDual {τ Kvel : ℝ} (W : Matrix (Site R R) (Site R R) ℝ)
    (hW : ∀ q : Config (Site R R) n, q ∈ chart τ → ∀ v, Tangent q v →
      countSq v / 2 ≤ metric Kvel W q v)
    {f : Config (Site R R) n → ℂ}
    (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension f) (ambientChart (chart τ))) :
    ContinuousOn (complexDualSq Kvel W f) (chart τ) := by
  have hW' : ∀ q : Config (Site R R) n, q ∈ chart τ → ∀ v, Tangent q v →
      (1 / 2 : ℝ) * countSq v ≤ metric Kvel W q v := fun q hq v hv => by
    linarith [hW q hq v hv]
  have hA (A : ℂ →L[ℝ] ℝ) : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension fun q => A (f q))
      (ambientChart (chart τ)) := by
    refine (A.contDiff.comp_contDiffOn hf).congr fun v _ => ?_
    unfold normalizedExtension
    simp only [Function.comp_apply]
    split_ifs <;> simp
  exact (continuousOn_dualDerivative W hW' (hA Complex.reCLM)).add
    (continuousOn_dualDerivative W hW' (hA Complex.imCLM))

/-- A function continuous on the chart is integrable for a finite measure which lives where
the cutoff energy is below `8 T`. -/
theorem integrable_of_ae_ecut {t : Tests} (hg : CutoffGuards (R := R) (n := n) t)
    {μ : Measure (Config (Site R R) n)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ q ∂μ, Ecut t.rate q < 8 * t.T) {F : Config (Site R R) n → ℝ}
    (hF : ContinuousOn F (chart t.τ)) : Integrable F μ := by
  set K : Set (Config (Site R R) n) := {q | ∀ e, chord q e ^ Compact.p ≤ 8 * t.T} with hK
  have hclosed : IsClosed K := by
    rw [show K = ⋂ e : Bond R, {q | chord q e ^ Compact.p ≤ 8 * t.T} by
      ext q
      simp [hK]]
    refine isClosed_iInter fun e => isClosed_le ?_ continuous_const
    refine Continuous.rpow_const ?_ fun _ => Or.inr (by norm_num [Compact.p])
    unfold chord
    fun_prop
  have hcompact : IsCompact K := by
    have : CompactSpace (Sph n) := inferInstance
    exact hclosed.isCompact
  have hsub : K ⊆ chart t.τ := by
    intro q hq e
    have hτ : 0 < t.τ := hg.1.2.2.2.2.1
    by_contra h
    exact (hg.2.1.trans_le (Real.rpow_le_rpow hτ.le (not_lt.mp h)
      (by norm_num [Compact.p]))).not_ge (hq e)
  have h := (hF.mono hsub).integrableOn_compact (μ := μ) hcompact
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem] at h
  exact hμ.mono fun q hq e => (CompactLaws.chord_rpow_le_ecut t.rate q e).trans hq.le

/-- A test which is smooth on the chart has finite gradient costs. -/
theorem costIntegrable_of_smooth (hn : 3 ≤ n) (hR : 3 ≤ R) {t : Tests}
    (hg : CutoffGuards (R := R) (n := n) t) {b Kvel : ℝ} (hb : 0 < b)
    {U : Config (Site R R) n → ℝ} (hU : ContinuousOn U (chart t.τ))
    (W : Matrix (Site R R) (Site R R) ℝ)
    (hW : ∀ q : Config (Site R R) n, q ∈ chart t.τ → ∀ v, Tangent q v →
      countSq v / 2 ≤ metric Kvel W q v)
    {f : Config (Site R R) n → ℂ}
    (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension f) (ambientChart (chart t.τ))) :
    costIntegrable t b Kvel U W f := by
  obtain ⟨-, -, -, hprob, hae, -, hom⟩ := CompactLawGuards.proof n R hn hR t hg.1 hg.2.1 hg.2.2
    b U hb hU
  have := hprob
  have hT : 0 < t.T := hg.1.2.2.2.2.2.2.2.1
  refine ⟨integrable_of_ae_ecut hg (hae.mono fun q hq => hq.2.trans_le (by linarith))
    (continuousOn_complexDual W hW hf), fun x D => ?_⟩
  have : IsFiniteMeasure (omittedLaw t b U D) := (hom D).2.2
  refine integrable_of_ae_ecut hg ?_ (GradProjectionVariance.continuousOn_siteSq hf x)
  refine (ae_withDensity_iff ((hom D).1.div_const _).ennreal_ofReal).2
    (Filter.Eventually.of_forall fun q hq => ?_)
  have h0 : omittedWeight t b U D q ≠ 0 := fun h0 => hq (by simp [h0])
  unfold omittedWeight at h0
  split_ifs at h0 with hc
  · exact hc.2
  · exact (h0 rfl).elim

end Torus

section Chain

variable {n L : ℕ} {r : Del.Rules n L} {H β : ℝ} {R : ℕ} {hs : (r.schedule H β R).Valid}
  {D : Chain (r.schedule H β R) hs}

/-- The incoming energy of a step of a valid chain is continuous on the chart. -/
theorem continuousOn_level (hr : r.Valid) (hD : r.ChainValid D) (i : Fin (r.schedule H β R).J) :
    letI := (r.schedule H β R).levelNeZero hs false i.castSucc
    ContinuousOn ((D.laws false).U i.castSucc) (chart r.t.τ) := by
  let := (D.steps false i).order
  let := (r.schedule H β R).levelNeZero hs false i.castSucc
  have : NeZero ((r.schedule H β R).sideAt false i.castSucc) :=
    (r.schedule H β R).levelNeZero hs false i.castSucc
  obtain ⟨rp, -, hstep, -, -, -⟩ := (hD.1 false).2.2.1 i
  obtain ⟨-, -, -, hchart, -, -, henergy, hmean, -⟩ := hstep
  have hleg := (hD.2.2.1 false i).1
  have hfine : 3 ≤ ((r.schedule H β R).grid hs false i).fine := by
    obtain ⟨h3, hL, hle, -⟩ := hleg
    exact h3.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hle)
  exact HistoryObservationKernel.continuousOn_of_normalizedExtension
    (HistoryObservationKernel.smooth_incoming hr.1 hfine r.φ r.t hr.2.2.2.2.1 _ _ hchart henergy
      rp.energy.2 hmean).continuousOn

/-- The test of the first level is smooth on the chart, at large strength. -/
theorem smooth_zero (hr : r.Valid) :
    ∃ b₀ : ℝ, ∀ (H β : ℝ) (R : ℕ) (hs : (r.schedule H β R).Valid), b₀ ≤ H →
    ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
    ∀ K : ReverseKernels (r.schedule H β R) hs false, ReverseIdentities D r.φ r.t K →
    letI := (r.schedule H β R).levelNeZero hs false 0
    ∀ f : Config ((r.schedule H β R).LevelSite false 0) n → ℂ, Measurable f →
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension f) (ambientChart Set.univ) →
      ∀ C : ℝ, (∀ q, ‖f q‖ ≤ C) →
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension (projected K f 0))
        (ambientChart (chart r.t.τ)) := by
  have hn := hr.1
  have hr' := hr
  obtain ⟨-, -, -, -, -, -, -, -, -, hα, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCm, hcD,
    hcP, -⟩ := hr'
  obtain ⟨B, c, b₀, -, -, -, blk⟩ := GradHistoryBlock.proof n hn r.Cmove r.α r.cDrop r.cPath
    (r.α/16) hCm hα hcD hcP (by positivity) le_rfl r.Pmove r.s₀
  refine ⟨b₀, fun H β R hs hH D hD K hK f hfm hf C hC => ?_⟩
  let s := r.schedule H β R
  let := s.levelNeZero hs false 0
  let : NeZero (s.sideAt false 0) := s.levelNeZero hs false 0
  let : LinearOrder (InitialLabel (s.sideAt false 0)) := (D.initial false).order
  let : LinearOrder (InitialLabel (s.sideAt false ((0 : Fin (s.J+1)) : ℕ))) :=
    (D.initial false).order
  let h : StepData (Site (s.sideAt false 0) (s.sideAt false 0)) Empty
    (Site (s.sideAt false 0) (s.sideAt false 0)) (InitialLabel (s.sideAt false 0)) n :=
    (D.initial false).data
  obtain ⟨rp, rs, hstep, hhb, -⟩ := (hD.1 false).2.1
  have hinc : Hist.Incoming h r.Cmove r.Pmove r.α r.s₀ := (hD.2.2.2.2.2.2.2.1).2
  have hb : h.b = β := hhb
  have hR3 : 3 ≤ s.sideAt false 0 := hs.2.2.2.2.2.2.2.2.1 false 0 (Nat.zero_le _)
  have hch : h.chart = Set.univ := hstep.2.2.1
  have hF := gradInitialFacts h HistoryNormalisation.proof hr.1 hR3 rp.positive.1
    rp.positive.2.2.1 rp.positive.2.2.2 rp rs hch
  have hfh : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension f)
      (ambientChart (Prod.fst '' h.chart)) := by
    refine hf.mono ?_
    rintro v ⟨h0, -⟩
    exact ⟨h0, Set.mem_univ _⟩
  -- smoothness of the mean over the first history
  have hmean : ContDiffOn ℝ (↑(⊤ : ℕ∞))
      (normalizedExtension (historyMean h f ∘ splitState))
      (ambientChart (splitState ⁻¹' h.chart)) := by
    have hmem : ∃ q : State (Site (s.sideAt false 0) (s.sideAt false 0)) Empty n, q ∈ h.chart := by
      obtain ⟨u, hu⟩ : ∃ u : Amb n, ‖u‖ = 1 :=
        ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
      refine ⟨spinState fun _ => ⟨u, by simpa using hu⟩, ?_⟩
      rw [hch]
      exact Set.mem_univ _
    obtain ⟨q, hq⟩ := hmem
    exact (blk _ hR3 _ _ _ h (by rw [hb]; exact hH.trans hs.2.2.2.2.2.1) rp rs hinc f hfm hfh
      q hq).2.1
  -- forgetting the empty field
  let E : (Site (s.sideAt false 0) (s.sideAt false 0) → Amb n) →
      (Site (s.sideAt false 0) (s.sideAt false 0) ⊕ Empty → Amb n) :=
    fun v => Sum.elim v fun e => e.elim
  have hE : ContDiff ℝ (↑(⊤ : ℕ∞)) E := by
    refine contDiff_pi.mpr fun z => ?_
    cases z with
    | inl x => exact contDiff_apply ℝ (Amb n) x
    | inr e => exact e.elim
  have hne (v : Site (s.sideAt false 0) (s.sideAt false 0) → Amb n) (h0 : ∀ x, v x ≠ 0) :
      ∀ z, E v z ≠ 0 := by
    intro z
    cases z with
    | inl x => exact h0 x
    | inr e => exact e.elim
  have hmaps : Set.MapsTo E (ambientChart (chart r.t.τ))
      (ambientChart (splitState ⁻¹' h.chart)) := by
    rintro v ⟨h0, -⟩
    refine ⟨hne v h0, ?_⟩
    rw [Set.mem_preimage, hch]
    exact Set.mem_univ _
  refine (hmean.comp hE.contDiffOn hmaps).congr ?_
  rintro v ⟨h0, hv⟩
  set q : Config (Site (s.sideAt false 0) (s.sideAt false 0)) n :=
    fun x => unitSpin (v x) (h0 x) with hq
  have hsplit : splitState (fun z => unitSpin (E v z) (hne v h0 z)) =
      spinState q := by
    refine Prod.ext rfl ?_
    funext e
    exact e.elim
  have hproj : projected K f 0 q = initialTest h f q := by
    have hKq := hK.2.2.2.2.1 q hv
    have := hF.prob q
    have hu := gradUndo_measurable_right hF q
    have hm := reverse_mean (μ := h.π ∅ (spinState q)) hu hfm hC
    unfold projected
    change ((∫ x, (f x).re ∂K.initial q : ℝ) : ℂ) +
      Complex.I * ((∫ x, (f x).im ∂K.initial q : ℝ) : ℂ) = _
    rw [hKq]
    exact hm
  refine (CompactMinimumTools.normalizedExtension_apply _ v h0).trans ?_
  rw [Function.comp_apply]
  refine Eq.trans ?_
    (CompactMinimumTools.normalizedExtension_apply _ (E v) (hne v h0)).symm
  rw [Function.comp_apply, hsplit]
  exact hproj

/-- The test of every level is smooth on the chart, at large strength. -/
theorem smooth_level (hr : r.Valid) :
    ∃ b₀ : ℝ, ∀ (H β : ℝ) (R : ℕ) (hs : (r.schedule H β R).Valid), b₀ ≤ H →
    ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
    ∀ K : ReverseKernels (r.schedule H β R) hs false, ReverseIdentities D r.φ r.t K →
    letI := (r.schedule H β R).levelNeZero hs false 0
    ∀ f : Config ((r.schedule H β R).LevelSite false 0) n → ℂ, Measurable f →
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension f) (ambientChart Set.univ) →
      ∀ C : ℝ, (∀ q, ‖f q‖ ≤ C) → ∀ i : Fin ((r.schedule H β R).J+1),
      letI := (r.schedule H β R).levelNeZero hs false i
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension (projected K f i))
        (ambientChart (chart r.t.τ)) := by
  obtain ⟨b₀, h0⟩ := smooth_zero hr
  refine ⟨b₀, fun H β R hs hH D hD K hK f hfm hf C hC i => ?_⟩
  induction i using Fin.induction with
  | zero => exact h0 H β R hs hH D hD K hK f hfm hf C hC
  | succ i ih => exact smooth_succ hr hD hK hfm hC i ih

end Chain

end SigmaModel.DelStepIncrements
