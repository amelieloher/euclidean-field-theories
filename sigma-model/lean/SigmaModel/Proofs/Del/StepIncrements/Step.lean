module

public import SigmaModel.Defs.Del.Chain
public import SigmaModel.Statements.Grad.Projection
public import SigmaModel.Proofs.Grad.ProjectedRegularity.Proof
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.ObservationKernel.Closed.HistoryObservationKernel
public import SigmaModel.Proofs.Compact.Profiles.PassProfile

/-!
# `DelStepIncrements`: one step keeps the test smooth (P2:L935–938, L3492–3503)

With the identities of the reverse kernels, the test of level `i+1` is the mean over the
residual and history laws of the test of level `i`.  `GradProjectedRegularity` then gives
its smoothness on the chart from the smoothness at level `i` (`smooth_succ`).

The private facts about the levels and the conditional data of a step repeat those of
`Proofs/Gap/GradProjected`, `GradLoop` and `GradStepData`, so that this target does not
depend on the files of that part.
-/

public section

namespace SigmaModel.DelStepIncrements

open Compact Hist Stiff Grad Del MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Real and imaginary parts of a mean of a bounded test over an image law. -/
theorem reverse_mean {Γ X : Type*} [MeasurableSpace Γ] [MeasurableSpace X] {μ : Measure Γ}
    [IsFiniteMeasure μ] {u : Γ → X} (hu : Measurable u) {f : X → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) :
    ((∫ x, (f x).re ∂μ.map u : ℝ) : ℂ) + Complex.I * ((∫ x, (f x).im ∂μ.map u : ℝ) : ℂ) =
      ∫ γ, f (u γ) ∂μ := by
  have hi : Integrable (fun γ => f (u γ)) μ :=
    Integrable.of_bound (hf.comp hu).aestronglyMeasurable C (.of_forall fun _ => hC _)
  have h1 := integral_map (μ := μ) hu.aemeasurable
    (Complex.measurable_re.comp hf).aestronglyMeasurable
  have h2 := integral_map (μ := μ) hu.aemeasurable
    (Complex.measurable_im.comp hf).aestronglyMeasurable
  simp only [Function.comp_apply] at h1 h2
  have h := integral_re_add_im hi
  simp only [RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, RCLike.I_to_complex,
    Complex.coe_algebraMap] at h
  rw [h1, h2, mul_comm]
  exact h

section Levels

variable {s : Schedule} {hs : s.Valid}

/-- The real tests of all levels are measurable with the bound of the first test. -/
private theorem test_bounded {K : ReverseKernels s hs false} (h₀ : IsMarkovKernel K.initial)
    (h₁ : ∀ i, IsMarkovKernel (K.steps i)) {f : Config (s.LevelSite false 0) s.n → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ q, ‖f q‖ ≤ C) :
    ∀ i : Fin (s.J+1), Measurable (K.test f i) ∧ ∀ q, ‖K.test f i q‖ ≤ C := by
  have hm : ∀ {A B : Type} [MeasurableSpace A] [MeasurableSpace B] (κ : Kernel A B)
      (_ : IsMarkovKernel κ) {g : B → ℝ}, Measurable g → (∀ q, ‖g q‖ ≤ C) →
      Measurable (fun a => ∫ x, g x ∂κ a) ∧ ∀ a, ‖∫ x, g x ∂κ a‖ ≤ C := by
    intro A B _ _ κ _ g hg hgC
    refine ⟨(hg.stronglyMeasurable.integral_kernel (κ := κ)).measurable, fun a => ?_⟩
    refine (norm_integral_le_of_norm_le_const (.of_forall hgC)).trans_eq ?_
    rw [probReal_univ, mul_one]
  intro i
  induction i using Fin.induction with
  | zero => exact hm K.initial h₀ hf hC
  | succ i ih => exact hm (K.steps i) (h₁ i) ih.1 ih.2

/-- The projected tests of all levels are measurable and bounded. -/
private theorem projected_bounded {K : ReverseKernels s hs false}
    (h₀ : IsMarkovKernel K.initial) (h₁ : ∀ i, IsMarkovKernel (K.steps i))
    {f : Config (s.LevelSite false 0) s.n → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ q, ‖f q‖ ≤ C) (i : Fin (s.J+1)) :
    Measurable (projected K f i) ∧ ∀ q, ‖projected K f i q‖ ≤ C+C := by
  obtain ⟨m1, b1⟩ := test_bounded h₀ h₁ (Complex.measurable_re.comp hf)
    (fun q => (Complex.abs_re_le_norm _).trans (hC q)) i
  obtain ⟨m2, b2⟩ := test_bounded h₀ h₁ (Complex.measurable_im.comp hf)
    (fun q => (Complex.abs_im_le_norm _).trans (hC q)) i
  refine ⟨(Complex.measurable_ofReal.comp m1).add
    (measurable_const.mul (Complex.measurable_ofReal.comp m2)), fun q => ?_⟩
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_real]
    exact b1 q
  · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    exact b2 q

/-- One step of the projected test. -/
private theorem projected_succ {D : Chain s hs} {φ : ℝ → ℝ} {t : Tests}
    {K : ReverseKernels s hs false} (hK : ReverseIdentities D φ t K)
    {f : Config (s.LevelSite false 0) s.n → ℂ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ q, ‖f q‖ ≤ C) (i : Fin s.J) {V : Config (s.grid hs false i).Y s.n}
    (hV : V ∈ chart t.τ) :
    letI := (D.steps false i).order
    let g := s.grid hs false i
    let h := (D.steps false i).data
    let μ := g.conditionalFine φ t (D.b i.val) ((D.laws false).U i.castSucc)
      ((D.laws false).centres i) (h.Z ∅) V
    IsProbabilityMeasure μ →
    IsProbabilityMeasure (g.reverseJoint φ t (D.b i.val) ((D.laws false).U i.castSucc)
      ((D.laws false).centres i) (h.weights ∅) V) →
    IsFiniteMeasure (h.weights ∅).reference →
    Measurable (Function.uncurry (h.weights ∅).weight) →
    Measurable (Function.uncurry (h.weights ∅).undo) →
    projected K f i.succ V = ∫ q, historyMean h (projected K f i.castSucc) (q,V) ∂μ := by
  let := (D.steps false i).order
  intro g h μ hμ hj hfin hw hu
  obtain ⟨h₀, h₁, -, -, -, hst⟩ := hK
  obtain ⟨hm, hb⟩ := projected_bounded h₀ h₁ hf hC i.castSucc
  have hst := hst i V hV
  have hu' : Measurable (fun z : State g.X g.Y s.n × h.Collection =>
      (Collection.undo z.2 z.1).1) := hu
  have h1 := reverse_mean (μ := g.reverseJoint φ t (D.b i.val) ((D.laws false).U i.castSucc)
      ((D.laws false).centres i) (h.weights ∅) V) hu' hm hb
  have hre : ∀ q, (projected K f i.castSucc q).re = K.test (fun x => (f x).re) i.castSucc q := by
    intro q
    simp [projected]
  have him : ∀ q, (projected K f i.castSucc q).im = K.test (fun x => (f x).im) i.castSucc q := by
    intro q
    simp [projected]
  have h2 : ∀ W : Config (s.LevelSite false i.succ) s.n, projected K f i.succ W =
      ((∫ x, (projected K f i.castSucc x).re ∂K.steps i W : ℝ) : ℂ) +
        Complex.I * ((∫ x, (projected K f i.castSucc x).im ∂K.steps i W : ℝ) : ℂ) := by
    intro W
    exact congrArg₂ (fun A B : Config (s.LevelSite false i.castSucc) s.n → ℝ =>
      ((∫ x, A x ∂K.steps i W : ℝ) : ℂ) + Complex.I * ((∫ x, B x ∂K.steps i W : ℝ) : ℂ))
      (funext hre).symm (funext him).symm
  refine (h2 V).trans ?_
  rw [hst]
  refine h1.trans ?_
  have hκ : Measurable (fun q : Config g.X s.n => (h.weights ∅).joint (q,V)) :=
    (HistoryObservationKernel.measurable_joint _ hw).comp measurable_prodMk_right
  have hF : Measurable (fun z : State g.X g.Y s.n × h.Collection =>
      projected K f i.castSucc (Collection.undo z.2 z.1).1) := hm.comp hu'
  have : IsFiniteMeasure (μ.bind fun q => (h.weights ∅).joint (q,V)) := by
    have := hj
    change IsFiniteMeasure (g.reverseJoint φ t (D.b i.val) ((D.laws false).U i.castSucc)
      ((D.laws false).centres i) (h.weights ∅) V)
    infer_instance
  have hi : Integrable (fun z : State g.X g.Y s.n × h.Collection =>
      projected K f i.castSucc (Collection.undo z.2 z.1).1)
      (μ.bind fun q => (h.weights ∅).joint (q,V)) :=
    Integrable.of_bound hF.aestronglyMeasurable _ (.of_forall fun z => hb _)
  have hbind := Kernel.integral_comp (κ := Kernel.const Unit μ)
    (η := ⟨fun q => (h.weights ∅).joint (q,V), hκ⟩) (a := ()) hi
  refine hbind.trans ?_
  refine integral_congr_ae (.of_forall fun q => ?_)
  exact integral_map measurable_prodMk_left.aemeasurable hF.aestronglyMeasurable

end Levels

section Chain

variable {d L : ℕ} {r : Del.Rules (d+1) L} {H β : ℝ} {R : ℕ}
  {hs : (r.schedule H β R).Valid} {D : Chain (r.schedule H β R) hs}

/-- The conditional data of a step of the chain. -/
private noncomputable def stepData (D : Chain (r.schedule H β R) hs)
    (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2))
    (penCut : PassProfile (2*r.t.σ^2) (4*r.t.σ^2)) (wallCut : PassProfile 1 2)
    (i : Fin (r.schedule H β R).J) :
    ConditionalData ((r.schedule H β R).grid hs false i) d :=
  letI := (D.steps false i).order
  ⟨r.φ, r.t, D.b i.val, D.incoming false i, (D.laws false).centres i,
    (D.steps false i).data.Z ∅, trunc, radial, penCut, wallCut⟩

/-- The hypotheses of the projection of one step, from a valid chain. -/
private theorem observation_input (hr : r.Valid) (hD : r.ChainValid D)
    (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2))
    (penCut : PassProfile (2*r.t.σ^2) (4*r.t.σ^2)) (wallCut : PassProfile 1 2)
    (i : Fin (r.schedule H β R).J) :
    letI := (D.steps false i).order
    GradObservationInput (stepData D trunc radial penCut wallCut i) (D.steps false i).data
      ((r.schedule H β R).trialRatio D.b i) (D.allocation false i)
      r.Cmove r.α r.cDrop r.cPath r.Pmove r.s₀ := by
  let := (D.steps false i).order
  have hφ := hr.2.2.2.1
  have hτ : 0 < r.t.τ := hr.2.2.2.2.1.2.2.2.2.1
  obtain ⟨hhist, -, hobs, -, hgu, -, hst, -, -⟩ := hD
  obtain ⟨rp, rs, hstep, hall, hpb, -⟩ := (hhist false).2.2.1 i
  obtain ⟨hleg, -, -, -, -, -, -, -, hcen, -⟩ := hobs false i
  have hts := (hhist false).1.1.2.2.2 i.val i.isLt
  refine ⟨hleg, hφ, hts.1, hts.2, hpb.symm, rfl, (hgu false i.castSucc).1,
    (hgu false i.succ).1, rp, rs, (hst i).2.1, hall, hstep, ?_⟩
  obtain ⟨Sstar, hcen⟩ := hcen
  refine contDiffOn_pi.mpr fun x => ?_
  refine ((hcen.2.1.2.2 x).mono ?_).congr fun v hv => ?_
  · rintro v ⟨h0, hv⟩
    exact ⟨h0, fun e => (hv e).trans_le (by change 2*r.t.τ ≤ 4*r.t.τ; linarith)⟩
  · obtain ⟨h0, -⟩ := hv
    unfold normalizedExtension
    split_ifs
    · rfl
    · contradiction

/-- The measurability of the histories and the reverse laws of one step. -/
private theorem step_kernel (hr : r.Valid)
    (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2))
    (penCut : PassProfile (2*r.t.σ^2) (4*r.t.σ^2)) (wallCut : PassProfile 1 2)
    (i : Fin (r.schedule H β R).J) :
    letI := (D.steps false i).order
    let h := (D.steps false i).data
    let W := stepData D trunc radial penCut wallCut i
    GradObservationInput W h ((r.schedule H β R).trialRatio D.b i)
      (D.allocation false i) r.Cmove r.α r.cDrop r.cPath r.Pmove r.s₀ →
    IsFiniteMeasure (h.weights ∅).reference ∧ Measurable (Function.uncurry (h.weights ∅).weight) ∧
    Measurable (Function.uncurry (h.weights ∅).undo) ∧
    ∀ V ∈ chart r.t.τ, IsProbabilityMeasure (compactResidual W V) ∧
      IsProbabilityMeasure (((r.schedule H β R).grid hs false i).reverseJoint r.φ r.t (D.b i.val)
        ((D.laws false).U i.castSucc) ((D.laws false).centres i) (h.weights ∅) V) := by
  let := (D.steps false i).order
  intro h W hO
  obtain ⟨hleg, hφ, ht1, ht2, hb, -, hg1, hg2, rp, rs, -, -, hstep, hS⟩ := hO
  have hn := hr.1
  have ht := hr.2.2.2.2.1
  have hτ : 0 < r.t.τ := ht.2.2.2.2.1
  have hC : 1 ≤ r.Cmove := rp.positive.1
  have hc₀ : 0 < r.cDrop := rp.positive.2.2.1
  have hcP : 0 < r.cPath := rp.positive.2.2.2
  obtain ⟨n1, -, n3, n4, -, -⟩ := HistoryNormalisation.proof (d+1) hn r.Cmove r.Pmove r.cDrop
    r.cPath hC hc₀ hcP _ hleg.1 _ _ _ h rp rs ∅ MeasurableSet.empty
  have hS' : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension
      (fun V x => (W.centres V x : Amb (d+1)))) (ambientChart (chart r.t.τ)) := hS.mono (by
    rintro v ⟨h0, hv⟩
    exact ⟨h0, fun e => (hv e).trans_le (by change r.t.τ ≤ 2*r.t.τ; linarith)⟩)
  obtain ⟨-, -, k3, -⟩ := HistoryObservationKernel.proof (d+1) hn r.φ hφ r.t r.Cmove r.Pmove
    r.cDrop r.cPath hC hc₀ hcP _ hleg hg1 hg2 h rp rs _ _ _ _ ht1 ht2 hstep hS'
  refine ⟨n1, n3, n4, fun V hV => ?_⟩
  have h3 := k3 V hV
  rw [← hb] at h3
  exact ⟨h3.2.1, h3.2.2.1⟩

end Chain

/-- One step of the chain keeps the test smooth on the chart. -/
theorem smooth_succ {n L : ℕ} {r : Del.Rules n L} {H β : ℝ} {R : ℕ}
    {hs : (r.schedule H β R).Valid} {D : Chain (r.schedule H β R) hs}
    (hr : r.Valid) (hD : r.ChainValid D)
    {K : ReverseKernels (r.schedule H β R) hs false} (hK : ReverseIdentities D r.φ r.t K)
    {f : Config ((r.schedule H β R).LevelSite false 0) n → ℂ} (hfm : Measurable f) {C : ℝ}
    (hC : ∀ q, ‖f q‖ ≤ C) (i : Fin (r.schedule H β R).J)
    (hsm : letI := (r.schedule H β R).levelNeZero hs false i.castSucc
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension (projected K f i.castSucc))
        (ambientChart (chart r.t.τ))) :
    letI := (r.schedule H β R).levelNeZero hs false i.succ
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (normalizedExtension (projected K f i.succ))
      (ambientChart (chart r.t.τ)) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d+1 := ⟨n-1, by have := hr.1; omega⟩
  have hd : 2 ≤ d := by have := hr.1; omega
  have hσ : 0 < r.t.σ := hr.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨trunc⟩ := CompactPassProfileExists.proof (1/32) (1/16) (by norm_num)
  obtain ⟨radial⟩ := CompactPassProfileExists.proof (1/4) (1/2) (by norm_num)
  obtain ⟨penCut⟩ := CompactPassProfileExists.proof (2*r.t.σ^2) (4*r.t.σ^2)
    (by nlinarith [sq_pos_of_pos hσ])
  obtain ⟨wallCut⟩ := CompactPassProfileExists.proof 1 2 (by norm_num)
  let := (D.steps false i).order
  have : NeZero ((r.schedule H β R).sideAt false i.succ) :=
    (r.schedule H β R).levelNeZero hs false i.succ
  have : NeZero ((r.schedule H β R).sideAt false i.castSucc) :=
    (r.schedule H β R).levelNeZero hs false i.castSucc
  have hO := observation_input hr hD trunc radial penCut wallCut i
  obtain ⟨m1, m2, m3, m5⟩ := step_kernel hr trunc radial penCut wallCut i hO
  obtain ⟨hFm, -⟩ := projected_bounded hK.1 hK.2.1 hfm hC i.castSucc
  obtain ⟨-, -, h, -⟩ := GradProjectedRegularity.repaired d hd _ _ _ _ _ _ _ _ _ _ _ hO
    (projected K f i.castSucc) hFm hsm
  refine h.congr ?_
  rintro v ⟨h0, hv⟩
  unfold normalizedExtension
  split_ifs
  · exact projected_succ hK hfm hC i hv (m5 _ hv).1 (m5 _ hv).2 m1 m2 m3
  · contradiction

end SigmaModel.DelStepIncrements
