module

public import SigmaModel.Statements.Gap.SplitGrad
public import SigmaModel.Statements.Grad.InitialAssembly
public import SigmaModel.Proofs.Gap.GradCosts
public import SigmaModel.Proofs.Gap.GradProjected

/-!
# The first step of the chain readout from `GradInitialGradient` and `GradInitialVariance`
P2:L3606–3675.
-/

public section

open MeasureTheory
open scoped ENNReal ContDiff

namespace SigmaModel

open Compact Stiff Gap Grad Del Hist

/-- A continuous test on a finite product of spheres is bounded. -/
theorem Gap.bounded_of_continuous {X : Type*} [Fintype X] {n : ℕ} {f : Config X n → ℂ}
    (hf : Continuous f) : ∃ C, ∀ q, ‖f q‖ ≤ C := by
  have : CompactSpace (Sph n) := inferInstance
  obtain ⟨C,hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
  exact ⟨C,fun q => hC _ ⟨q,rfl⟩⟩

/-- The first stage of the actual chain satisfies the hypotheses of the first-step estimates; on
the chart, the energy and the test of level zero are those of these estimates.
P2:L2993, L3606–3618. -/
theorem Gap.initial_data (norm : HistoryNormalisation.Stmt) {n L : ℕ} {r : Del.Rules n L} {a : ℝ}
    (hr : r.Valid) {H β : ℝ} {R : ℕ} {hs : (r.schedule H β R).Valid}
    {D : Chain (r.schedule H β R) hs} (hin : (calRules r a).ChainInput D) (hD : r.ChainValid D)
    {K : ReverseKernels (r.schedule H β R) hs false} (hK : ReverseIdentities D r.φ r.t K)
    {f : Config ((r.schedule H β R).LevelSite false 0) n → ℂ} (hfm : Measurable f)
    {C : ℝ} (hC : ∀ q, ‖f q‖ ≤ C) :
    letI : NeZero ((r.schedule H β R).sideAt false 0) := (r.schedule H β R).levelNeZero hs false 0
    letI : LinearOrder (InitialLabel ((r.schedule H β R).sideAt false 0)) := (D.initial false).order
    let h : StepData (Site ((r.schedule H β R).sideAt false 0) ((r.schedule H β R).sideAt false 0))
      Empty (Site ((r.schedule H β R).sideAt false 0) ((r.schedule H β R).sideAt false 0))
      (InitialLabel ((r.schedule H β R).sideAt false 0)) n := (D.initial false).data
    3 ≤ (r.schedule H β R).sideAt false 0 ∧ h.b = β ∧ H ≤ β ∧ 1 ≤ H ∧
    D.b ((0 : Fin ((r.schedule H β R).J+1)).val : ℤ) = h.b ∧
    GradInitialInput h r.t r.Cmove r.α r.cDrop r.cPath r.Pmove r.s₀ ∧
    (∀ q ∈ chart r.t.τ, (D.laws false).U 0 q =
      initialEnergy h.b (fun q => h.Z ∅ (spinState q)) q) ∧
    ∀ q ∈ chart r.t.τ, projected K f 0 q = initialTest h f q := by
  let s := r.schedule H β R
  let := s.levelNeZero hs false 0
  let : NeZero (s.sideAt false 0) := s.levelNeZero hs false 0
  let : LinearOrder (InitialLabel (s.sideAt false 0)) := (D.initial false).order
  let : LinearOrder (InitialLabel (s.sideAt false ((0 : Fin (s.J+1)) : ℕ))) :=
    (D.initial false).order
  intro h
  obtain ⟨rp,rs,hstep,hhb,hZ⟩ := (hD.1 false).2.1
  have hUeq := (hD.1 false).1.2.1
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,radius,hin⟩ := hin
  have hI := (hin false).1
  have hinp : GradInitialInput h r.t r.Cmove r.α r.cDrop r.cPath r.Pmove r.s₀ :=
    ⟨(hD.2.2.2.2.1 false 0).1,hstep,rp,rs,hI.incoming,hI.pathMaps rfl⟩
  have hb : h.b = β := hhb
  have hR3 : 3 ≤ s.sideAt false 0 := hs.2.2.2.2.2.2.2.2.1 false 0 (Nat.zero_le _)
  have hF := gradInitialFacts h norm hr.1 hR3 rp.positive.1 rp.positive.2.2.1 rp.positive.2.2.2
    rp rs hstep.2.2.1
  refine ⟨hR3,hb,hs.2.2.2.2.2.1,hs.2.2.2.2.1,?_,hinp,fun q hq => ?_,fun q hq => ?_⟩
  · rw [hb]
    exact (hD.1 false).1.1.2.1
  · rw [(hUeq q hq).2,hZ,hb]
    rfl
  · have hKq := hK.2.2.2.2.1 q hq
    have := hF.prob q
    have hu := gradUndo_measurable_right hF q
    have hm := Gap.reverse_mean (μ := h.π ∅ (spinState q)) hu hfm hC
    unfold projected
    change ((∫ x, (f x).re ∂K.initial q : ℝ) : ℂ) +
      Complex.I * ((∫ x, (f x).im ∂K.initial q : ℝ) : ℂ) = _
    rw [hKq]
    exact hm

/-- (S6) The first step of the chain. P2:L3606–3675. -/
theorem GapChainInitial.proof_of (norm : HistoryNormalisation.Stmt)
    (var : GradInitialVariance.Stmt) (grad : GradInitialGradient.Stmt) :
    GapChainInitial.Stmt := by
  intro n L r a hr hcr
  have hn := hr.1
  have hr' := hr
  obtain ⟨-,-,-,-,-,-,-,-,-,hα,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,hCm,hcD,hcP,hKv,-⟩ := hr'
  have hres : ∀ u ≥ r.t.ε, 0 < r.t.B r.t.δ u := by
    obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,h⟩ := hcr
    exact h
  obtain ⟨Bv,b₁,hBv,hb₁,var⟩ := var n hn r.t hres r.Cmove r.α r.cDrop r.cPath (r.α/16) hCm hα
    hcD hcP (by positivity) le_rfl r.Pmove r.s₀
  obtain ⟨Bg,cg,b₂,hBg,hcg,hb₂,grad⟩ := grad n hn r.t hres r.Cmove r.α r.cDrop r.cPath (r.α/16)
    r.Kvel hCm hα hcD hcP (by positivity) le_rfl hKv r.Pmove r.s₀
  refine ⟨max (1+Bg) Bv,max b₁ b₂,(by linarith : (1:ℝ) ≤ 1+Bg).trans (le_max_left _ _),
    hb₁.trans (le_max_left _ _),?_⟩
  intro H hH β R hs D hin hD K hK f hfm hf
  let s := r.schedule H β R
  let := s.levelNeZero hs false 0
  let : NeZero (s.sideAt false 0) := s.levelNeZero hs false 0
  let : LinearOrder (InitialLabel (s.sideAt false 0)) := (D.initial false).order
  let h : StepData (Site (s.sideAt false 0) (s.sideAt false 0)) Empty
    (Site (s.sideAt false 0) (s.sideAt false 0)) (InitialLabel (s.sideAt false 0)) n :=
    (D.initial false).data
  obtain ⟨C,hC⟩ := Gap.bounded_of_continuous (gradContinuous_of_smooth hf)
  obtain ⟨hR3,hb,hHβ,hH1,hb0,hinp,hU,hpr⟩ := Gap.initial_data norm hr hin hD hK hfm hC
  change h.b = β at hb
  have hβ : 0 < β := by linarith
  have hHb : H ≤ h.b := by rw [hb]; exact hHβ
  obtain ⟨-,v2,v3⟩ := var _ hR3 h (((le_max_left _ _).trans hH).trans hHb) hinp f hf
  obtain ⟨-,-,-,g4⟩ := grad _ hR3 h (((le_max_right _ _).trans hH).trans hHb) hinp f hf
  have hE : 0 ≤ Ecost hs f := by
    refine integral_nonneg fun q => Finset.sum_nonneg fun x _ => ?_
    unfold complexSiteSq siteDerivativeSq
    positivity
  have hP : Pcost D r.φ r.t r.Kvel K f 0 = gradientCost r.t h.b r.Kvel
      (initialEnergy h.b (fun q => h.Z ∅ (spinState q))) 1 (initialTest h f) := by
    unfold Pcost
    rw [hb0]
    exact Gap.gradientCost_congr hU hpr _ _
  have hV : levelVar D r.t K f 0 = varL2 (compactLaw r.t h.b
      (initialEnergy h.b (fun q => h.Z ∅ (spinState q)))) (initialTest h f) := by
    unfold levelVar LawData.LevelLaw
    rw [hb0]
    exact Gap.varL2_congr hU hpr
  have hE' : microscopicEnergy h.b f = Ecost hs f := by rw [hb]; rfl
  refine ⟨hE,?_,?_⟩
  · rw [hP]
    refine (g4.trans_eq (congrArg _ hE')).trans ?_
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_left _ _)) hE
    have : Real.exp (-cg*h.b) ≤ 1 := by
      rw [hb]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  · rw [hV]
    have hvv := (v2.trans v3).trans_eq (congrArg (fun x => Bv*x/h.b) hE')
    refine le_trans (le_of_eq ?_) (hvv.trans ?_)
    · rw [hb]
    · rw [hb]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hE) hβ.le

end SigmaModel
