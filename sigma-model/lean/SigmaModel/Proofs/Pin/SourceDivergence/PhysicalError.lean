module

public import SigmaModel.Proofs.Pin.SourceDivergence.UncutBracket
public import SigmaModel.Proofs.Pin.SourceDivergence.ErrorJets
public import SigmaModel.Proofs.Lift.JointDivergence.Data

/-! PinSourceDivergence, L4438–L4457. A fixed-output reference value of the
one-rotation joint divergence and its first-jet error. -/

public section

namespace SigmaModel.PinSourceDivergenceProof

open Bg Filter Set Metric LiftUncutSmoothProof LiftPushforward LiftFlatScore
open scoped Matrix Topology RealInnerProductSpace

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

@[expose] def jointDefect (α : LiftLabel (Coarse D) n)
    (q : Config (Fine D) n) (V : Config (Coarse D) n) : ℝ :=
  liftJointDiv (fun q V => D.chart.action q + D.chart.cost q V) D.uncut (pinBasis α) q V

@[expose] def outputDefect (α : LiftLabel (Coarse D) n) (V : Config (Coarse D) n) : ℝ :=
  jointDefect D α (V ∘ D.chart.parent) V

@[expose] def physicalError (α : LiftLabel (Coarse D) n)
    (q : Config (Fine D) n) (V : Config (Coarse D) n) : ℝ :=
  jointDefect D α q V - outputDefect D α V

@[expose] def commonError (e : Sph n) (α : LiftLabel (Coarse D) n) (p : D.CommonCoords) : ℝ :=
  physicalError D α (D.commonRead e p).1 (D.commonRead e p).2

theorem read_zero (S : ChartScale D.chart) (V : Config (Coarse D) n) :
    D.chart.read V 0 = V ∘ D.chart.parent := by
  have hproj (x : Fine D) : spinChartProject (pole D.chart V x) 0 x = 0 := by
    rw [chartProject_eq, map_zero, map_zero]
  funext x
  apply Subtype.ext
  rw [read_open_eq D.chart V S 0 (fun x => by rw [hproj]; simp; positivity) x]
  rw [LiftChart.openRead, hproj, smul_zero, spinGraphChart]
  simp

theorem jointDefect_jet (S : ChartScale D.chart) (e : Sph n) (α : LiftLabel (Coarse D) n)
    (out : Config (Coarse D) n → ℝ) (K : ℝ)
    (h : LiftJetLe 1 (D.commonBox 55) K (fun p =>
      jointDefect D α (D.commonRead e p).1 (D.commonRead e p).2 -
        out (D.commonRead e p).2)) :
    LiftJetLe 1 (D.commonBox 55) (2*K) (commonError D e α) := by
  let s := Real.log D.strength
  have he : D.commonBox 55 = Metric.closedBall 0 (s^45) ×ˢ
      Metric.closedBall 0 (s^(55:ℝ)) := by
    ext p
    simp [LiftStepData.commonBox, Metric.mem_closedBall, dist_zero_right, s]
  rw [he] at h ⊢
  have hR : 0 < s^45 := by positivity [S.log_pos]
  have hT : 0 < s^(55:ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans S.log_pos) _
  have hj := zero_input_difference_jet hR hT _ h
  have hzero (w : D.OutputCoord → ℝ) :
      D.commonRead e (w,0) =
        ((D.chart.outputAt e w) ∘ D.chart.parent,D.chart.outputAt e w) := by
    change (D.chart.read (D.chart.outputAt e w)
      (D.chart.commonFrame e (D.chart.outputAt e w) *ᵥ 0), D.chart.outputAt e w) = _
    rw [Matrix.mulVec_zero, read_zero D S]
  apply LiftJointDivergenceProof.closed_first_jet_congr
    (isClosed_closedBall.prod isClosed_closedBall)
    ((convex_closedBall _ _).prod (convex_closedBall _ _)) _ hj
  · intro p _
    simp only [commonError, physicalError, outputDefect, hzero]
    change jointDefect D α (D.commonRead e p).1 (D.chart.outputAt e p.1) -
      out (D.chart.outputAt e p.1) -
      (jointDefect D α (D.chart.outputAt e p.1 ∘ D.chart.parent) (D.chart.outputAt e p.1) -
        out (D.chart.outputAt e p.1)) = _
    change _ = jointDefect D α (D.commonRead e p).1 (D.chart.outputAt e p.1) -
      jointDefect D α (D.chart.outputAt e p.1 ∘ D.chart.parent) (D.chart.outputAt e p.1)
    ring
  · rw [interior_prod_eq]
    refine ⟨(0,0), ?_, ?_⟩
    · exact interior_mono Metric.ball_subset_closedBall (by
        rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self hR)
    · exact interior_mono Metric.ball_subset_closedBall (by
        rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self hT)

theorem parent_coherent (e : Sph n) (V : Config (Coarse D) n)
    (hV : D.chart.IsCoherent e V) :
    LiftCoherentPair D e (V ∘ D.chart.parent) V := by
  refine ⟨hV, fun x => ?_, ?_⟩
  · simp
  · have he : D.chart.coordinates (V ∘ D.chart.parent) V = 0 := by
      funext ⟨x,i⟩
      simp [LiftChart.coordinates, spinProj]
    rw [he, norm_zero]
    change 0 ≤ 2 * Real.log D.strength ^ 60
    positivity

theorem physicalError_germ (hn : 3 ≤ n) (hr : ChartReady D)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ}
    {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (hl : D.IsLocal φ A F σpoly Bpoly d Cjet)
    (hupper : D.upper = C) (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (e : Sph n) (q : Config (Fine D) n) (V : Config (Coarse D) n)
    (hp : LiftCoherentPair D e q V) (α : LiftLabel (Coarse D) n) :
    ∃ g : ((Fine D → Amb n) × (Coarse D → Amb n)) → ℝ, ContDiff ℝ (⊤ : ENat) g ∧
      (fun v : Config (Fine D) n × Config (Coarse D) n =>
        g (ambientConfig v.1, ambientConfig v.2)) =ᶠ[𝓝 (q,V)]
      Function.uncurry (physicalError D α) := by
  obtain ⟨g,hg,he⟩ := uncut_div_germ D hn hr hc hcC hl hupper hspec e q V hp (pinBasis α)
  obtain ⟨f,hf,hf'⟩ := uncut_div_germ D hn hr hc hcC hl hupper hspec e
    (V ∘ D.chart.parent) V (parent_coherent D e V hp.1) (pinBasis α)
  let P : (Coarse D → Amb n) →L[ℝ] (Fine D → Amb n) :=
    ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (D.chart.parent x)
  let T (v : (Fine D → Amb n) × (Coarse D → Amb n)) := (P v.2,v.2)
  have hT : ContDiff ℝ (⊤ : ENat) T := (P.contDiff.comp contDiff_snd).prodMk contDiff_snd
  refine ⟨fun v => g v - f (T v), hg.sub (hf.comp hT), ?_⟩
  have hc : Continuous (fun v : Config (Fine D) n × Config (Coarse D) n =>
      (v.2 ∘ D.chart.parent,v.2)) := by
    exact (continuous_pi fun x => (continuous_apply (D.chart.parent x)).comp continuous_snd)
      |>.prodMk continuous_snd
  filter_upwards [he, hf'.comp_tendsto hc.continuousAt.tendsto] with v hv hv'
  change _ - _ = jointDefect D α v.1 v.2 - jointDefect D α (v.2 ∘ D.chart.parent) v.2
  rw [show g (ambientConfig v.1, ambientConfig v.2) = jointDefect D α v.1 v.2 from hv,
    show f (T (ambientConfig v.1, ambientConfig v.2)) =
      jointDefect D α (v.2 ∘ D.chart.parent) v.2 from hv']

theorem outputDefect_germ (hn : 3 ≤ n) (hr : ChartReady D)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ}
    {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (hl : D.IsLocal φ A F σpoly Bpoly d Cjet)
    (hupper : D.upper = C) (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (e : Sph n) (V : Config (Coarse D) n)
    (hp : D.chart.IsCoherent e V) (α : LiftLabel (Coarse D) n) :
    ∃ g : (Coarse D → Amb n) → ℝ, ContDiff ℝ (⊤ : ENat) g ∧
      (fun v => g (ambientConfig v)) =ᶠ[𝓝 V] outputDefect D α := by
  obtain ⟨f,hf,he⟩ := uncut_div_germ D hn hr hc hcC hl hupper hspec e
    (V ∘ D.chart.parent) V (parent_coherent D e V hp) (pinBasis α)
  let P : (Coarse D → Amb n) →L[ℝ] (Fine D → Amb n) :=
    ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (D.chart.parent x)
  have hT : Continuous (fun v : Config (Coarse D) n => (v ∘ D.chart.parent,v)) :=
    (continuous_pi fun x => continuous_apply (D.chart.parent x)).prodMk continuous_id
  refine ⟨fun u => f (P u,u), hf.comp (P.contDiff.prodMk contDiff_id), ?_⟩
  exact he.comp_tendsto hT.continuousAt.tendsto

theorem commonError_smooth (hn : 3 ≤ n) (hr : ChartReady D)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ}
    {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (hl : D.IsLocal φ A F σpoly Bpoly d Cjet)
    (hupper : D.upper = C) (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (e : Sph n) (p : D.CommonCoords) (hw : ‖p.1‖ ≤ Real.log D.strength ^ 45)
    (hp : LiftCoherentPair D e (D.commonRead e p).1 (D.commonRead e p).2)
    (α : LiftLabel (Coarse D) n) : ContDiffAt ℝ 1 (commonError D e α) p := by
  obtain ⟨g,hg,he⟩ := physicalError_germ D hn hr hc hcC hl hupper hspec e
    (D.commonRead e p).1 (D.commonRead e p).2 hp α
  have hscale := LiftJointDivergenceProof.ready_scales hr
  have hwide := small_norm_lt_radius D hr hw
  have hQ : ContDiffAt ℝ (⊤ : ENat)
      (fun v => ambientConfig (D.commonRead e v).1) p := by
    apply contDiffAt_pi.mpr
    intro x
    exact LiftJointDivergenceProof.commonRead_smooth_at D e
      (by linarith [hr.log_ge]) (hscale.1.trans (by norm_num)) hscale.2 hwide x
  have hV : ContDiffAt ℝ (⊤ : ENat)
      (fun v => ambientConfig (D.commonRead e v).2) p := by
    apply contDiffAt_pi.mpr
    intro x
    exact (LiftInverseSource.output_smooth_at D.chart e
      (LiftInverseSource.outputDomain_of_norm D.chart e hwide.le hscale.2) x).comp p
      contDiffAt_fst
  have ht : ContinuousAt (D.commonRead e) p := by
    apply ContinuousAt.prodMk
    · apply continuousAt_pi.mpr
      intro x
      exact tendsto_subtype_rng.mpr ((continuous_apply x).continuousAt.comp
        hQ.continuousAt).tendsto
    · apply continuousAt_pi.mpr
      intro x
      exact tendsto_subtype_rng.mpr ((continuous_apply x).continuousAt.comp
        hV.continuousAt).tendsto
  have hcomp := hg.contDiffAt.comp p (hQ.prodMk hV)
  exact (hcomp.of_le (by simp)).congr_of_eventuallyEq (he.comp_tendsto ht.tendsto).symm

end

end SigmaModel.PinSourceDivergenceProof


