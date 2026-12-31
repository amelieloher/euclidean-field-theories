module

public import SigmaModel.Proofs.Pin.TensorResidual.CubeDivergence
public import SigmaModel.Proofs.Pin.SourceDivergence.ErrorJets

/-! The output-only joint-divergence reference and its first-jet error on the
original output cube, L4438–L4457. -/

public section

open scoped Matrix RealInnerProductSpace Topology
namespace SigmaModel.PinTensorResidual

open Bg Filter LiftUncutSmoothProof LiftPushforward LiftFlatScore Set Metric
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
  have hs : 1 < s := S.log_pos
  have hT : 0 < s^(55:ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hj := PinSourceDivergenceProof.zero_input_difference_jet hR hT _ h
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

section

variable (hn : 3 ≤ n) (hr : ChartReady D)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ}
    {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (hl : D.IsLocal φ A F σpoly Bpoly d Cjet)
    (hupper : D.upper = C) (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (hns : (n:ℝ) ≤ Real.log D.strength)
    (e : Sph n) (w : D.OutputCoord → ℝ) (hw : ‖w‖ ≤ Real.log D.strength ^ 45)

include hn hr hc hcC hl hupper hspec hns hw

theorem outputDefect_germ (α : LiftLabel (Coarse D) n) :
    let V := D.chart.outputAt e w
    ∃ f : (Coarse D → Amb n) → ℝ, ContDiff ℝ (⊤ : ENat) f ∧
      (fun V => f (ambientConfig V)) =ᶠ[𝓝 V] outputDefect D α := by
  intro V
  have hp := cube_read_germ_pair D e hr hns w hw 0
  change GermPair D e (Sum.elim (D.chart.read V 0) V) at hp
  rw [read_zero D (chart_scale D hr)] at hp
  obtain ⟨g,hg,he⟩ := cube_div_germ D e hn hr hc hcC hl hupper hspec
    (V ∘ D.chart.parent) V hp (pinBasis α)
  let P : (Coarse D → Amb n) →L[ℝ] (Fine D → Amb n) :=
    ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (D.chart.parent x)
  have hT : ContDiff ℝ (⊤ : ENat) (fun v => (P v,v)) := P.contDiff.prodMk contDiff_id
  refine ⟨fun v => g (P v,v), hg.comp hT, ?_⟩
  have hcont : Continuous (fun V' : Config (Coarse D) n => (V' ∘ D.chart.parent,V')) :=
    (continuous_pi fun x => continuous_apply (D.chart.parent x)).prodMk continuous_id
  filter_upwards [hcont.continuousAt.tendsto.eventually he] with V' hV'
  exact hV'

theorem physicalError_germ (z : D.InputCoord → ℝ) (α : LiftLabel (Coarse D) n) :
    let V := D.chart.outputAt e w
    let q := D.chart.read V z
    ∃ g : ((Fine D → Amb n) × (Coarse D → Amb n)) → ℝ, ContDiff ℝ (⊤ : ENat) g ∧
      (fun v : Config (Fine D) n × Config (Coarse D) n =>
        g (ambientConfig v.1, ambientConfig v.2)) =ᶠ[𝓝 (q,V)]
      Function.uncurry (physicalError D α) := by
  intro V q
  obtain ⟨g,hg,he⟩ := cube_div_germ D e hn hr hc hcC hl hupper hspec q V
    (cube_read_germ_pair D e hr hns w hw z) (pinBasis α)
  obtain ⟨f,hf,hf'⟩ := outputDefect_germ D hn hr hc hcC hl hupper hspec hns e w hw α
  refine ⟨fun v => g v - f v.2, hg.sub (hf.comp contDiff_snd), ?_⟩
  filter_upwards [he, hf'.comp_tendsto continuous_snd.continuousAt.tendsto] with v hv hv'
  change g (ambientConfig v.1,ambientConfig v.2) - f (ambientConfig v.2) =
    jointDefect D α v.1 v.2 - outputDefect D α v.2
  rw [show g (ambientConfig v.1,ambientConfig v.2) = jointDefect D α v.1 v.2 from hv,
    show f (ambientConfig v.2) = outputDefect D α v.2 from hv']

theorem commonError_smooth (p : D.CommonCoords) (hp : p.1 = w)
    (α : LiftLabel (Coarse D) n) : ContDiffAt ℝ 1 (commonError D e α) p := by
  have hp' : ‖p.1‖ ≤ radius D := by rw [hp]; exact (small_norm_lt_radius D hr hw).le
  obtain ⟨A₀,_,hread⟩ := joint_read_jet n 1
  have hread' := (hread L D hr e p hp').smooth
  have hcont : ContinuousAt (D.commonRead e) p := by
    apply ContinuousAt.prodMk
    · apply continuousAt_pi.mpr
      intro x
      exact tendsto_subtype_rng.mpr
        ((continuous_apply x).continuousAt.comp hread'.continuousAt.fst).tendsto
    · apply continuousAt_pi.mpr
      intro x
      exact tendsto_subtype_rng.mpr
        ((continuous_apply x).continuousAt.comp hread'.continuousAt.snd).tendsto
  have hpoint : D.commonRead e p =
      (D.chart.read (D.chart.outputAt e w)
        (D.chart.commonFrame e (D.chart.outputAt e w) *ᵥ p.2), D.chart.outputAt e w) := by
    change (D.chart.read (D.chart.outputAt e p.1)
        (D.chart.commonFrame e (D.chart.outputAt e p.1) *ᵥ p.2), D.chart.outputAt e p.1) = _
    rw [hp]
  -- The germ uses the parent coordinate corresponding to the input representation.
  let z := D.chart.commonFrame e (D.chart.outputAt e w) *ᵥ p.2
  obtain ⟨G,hG,hG'⟩ := physicalError_germ D hn hr hc hcC hl hupper hspec hns e w hw z α
  have hnear : (fun p' => G (commonAmbient D e p')) =ᶠ[𝓝 p] commonError D e α := by
    rw [← hpoint] at hG'
    filter_upwards [hcont.tendsto.eventually hG'] with p' h
    exact h
  exact (((hG.of_le (by simp)).contDiffAt.comp p hread').congr_of_eventuallyEq hnear.symm)

end
end
end SigmaModel.PinTensorResidual
