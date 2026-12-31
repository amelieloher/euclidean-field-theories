module

public import SigmaModel.Proofs.Pin.SourceDivergence.ChartDivergence
public import SigmaModel.Proofs.Pin.SourceDivergence.UncutBracket

/-! PinSourceDivergence, L4436–L4445. Equality of the coordinate divergence
(including the area correction) and the physical source divergence. -/

public section

namespace SigmaModel.PinSourceDivergenceProof

open Bg Filter LiftUncutSmoothProof LiftPushforward LiftFlatScore
open scoped Matrix Topology RealInnerProductSpace

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

private theorem coordDiv_germ {I : Type} [Fintype I] [DecidableEq I]
    (s : (I → ℝ) → I → ℝ) {F G : (I → ℝ) → I → ℝ} {z : I → ℝ}
    (he : F =ᶠ[𝓝 z] G) : coordDiv s F z = coordDiv s G z := by
  unfold coordDiv
  rw [he.eq_of_nhds]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (fun y => F y i) =ᶠ[𝓝 z] (fun y => G y i) :=
    he.mono fun y hy => congrFun hy i
  unfold coordDeriv
  rw [hi.fderiv_eq]

theorem pinSource_germ {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    {U U' : LiftKernel X Y n} {p : Config X n × Config Y n}
    (hU : Function.uncurry U =ᶠ[𝓝 p] Function.uncurry U') (S : PinSource Y n) :
    Function.uncurry (fun q V => pinSource U q V S) =ᶠ[𝓝 p]
      Function.uncurry (fun q V => pinSource U' q V S) := by
  cases S with
  | inl a =>
    filter_upwards [hU] with v hv
    change U v.1 v.2 *ᵥ _ = U' v.1 v.2 *ᵥ _
    rw [show U v.1 v.2 = U' v.1 v.2 from hv]
  | inr ab =>
    obtain ⟨a,b⟩ := ab
    exact bracket_germ hU (pinBasis a) (pinBasis b)

private theorem read_continuousAt (V : Config (Coarse D) n) (hr : ChartScale D.chart)
    (z : D.InputCoord → ℝ)
    (hz : ∀ x, ‖spinChartProject (pole D.chart V x) z x‖ < LiftPushforward.scale D.chart ^ 60) :
    ContinuousAt (D.chart.read V) z := by
  have h := (read_differentiable D.chart V hr z hz).continuousAt
  apply continuousAt_pi.mpr
  intro x
  exact tendsto_subtype_rng.mpr ((continuous_apply x).continuousAt.comp h).tendsto

open Classical in
theorem source_chart_divergence (hn : 3 ≤ n) (hr : ChartReady D)
    (scaleReady : ChartScale D.chart)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ}
    {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (hl : D.IsLocal φ A F σpoly Bpoly d Cjet)
    (hupper : D.upper = C) (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (e : Sph n) (V : Config (Coarse D) n) (z : D.InputCoord → ℝ)
    (hz : ∀ x, ‖spinChartProject (pole D.chart V x) z x‖ < LiftPushforward.scale D.chart ^ 60)
    (hp : LiftCoherentPair D e (D.chart.read V z) V)
    (S : PinSource (Coarse D) n) :
    coordDiv (fun y i => coordDeriv i (D.pinChartAction V) y) (D.pinChartSource V S) z =
      liftDiv (fun q => D.chart.action q + D.chart.cost q V)
        (fun q => pinSource D.uncut q V S) (D.chart.read V z) := by
  classical
  let _ : DecidableEq (Fine D) := Classical.decEq _
  let q := D.chart.read V z
  obtain ⟨U,f,hU,hf⟩ := uncut_joint_germ D hn hr hc hcC hl hupper hspec e q V hp
  choose B hB hb using fun a => source_trace_smooth U V S a
  obtain ⟨G,hG,hg⟩ := jointTrace_ambient_smooth f
  let G' : (Fine D → Amb n) → ℝ := fun u => G (u,ambientConfig V)
  have hG' : Differentiable ℝ G' :=
    (hG.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  have hg' (q : Config (Fine D) n) : G' (ambientConfig q) =
      D.chart.action q + D.chart.cost q V := (hg q V).trans (hf q V)
  have hH : (D.chart.precision V)ᵀ = D.chart.precision V := by
    exact (hspec V).1
  have hW := ((raw_polynomial_jets D hn hr hl V).1.1.differentiable (by simp)) z
  let score := fun y i => (D.chart.precision V *ᵥ y) i + D.chart.drift V i +
    coordDeriv i (D.chart.perturbation V) y
  have hs : ∀ i, coordDeriv i (D.pinChartAction V) z = score z i := by
    intro i
    unfold LiftStepData.pinChartAction
    dsimp only
    let Q := fun y : D.InputCoord → ℝ =>
      (∑ a, y a * (D.chart.precision V *ᵥ y) a) / 2 + ∑ a, D.chart.drift V a * y a
    have hQ : DifferentiableAt ℝ Q z := by
      unfold Q Matrix.mulVec dotProduct
      fun_prop
    change coordDeriv i (fun y => Q y + D.chart.perturbation V y) z = _
    unfold coordDeriv
    rw [fderiv_fun_add hQ hW, add_apply]
    exact congrArg (fun t : ℝ => t + coordDeriv i (D.chart.perturbation V) z)
      (quadratic_coordDeriv (D.chart.precision V) hH (D.chart.drift V) z i)
  have he := chart_weighted_div D.chart V scaleReady z hz hH hW G' hG' hg' B
    (fun a => (hB a).differentiable (by simp))
  have hS := pinSource_germ hU.symm S
  have ht : Tendsto (fun y => (D.chart.read V y,V)) (𝓝 z) (𝓝 (q,V)) :=
    (read_continuousAt D V scaleReady z hz).prodMk continuousAt_const
  have hfield : D.pinChartSource V S =ᶠ[𝓝 z] fun y i =>
      ∑ a, B a (ambientConfig (D.chart.read V y)) * chartRotation D.chart V a y i := by
    filter_upwards [ht.eventually hS] with y hy
    funext i
    simp_rw [hb]
    rw [chartRotation_sum]
    change _ = ((spinNoise D.strength)⁻¹ • spinProj (V (D.chart.parent i.1))
      (liftGenerator (pinSource (kernelTrace U) (D.chart.read V y) V S) i.1
        (D.chart.read V y i.1)) : Amb n) i.2
    unfold LiftStepData.pinChartSource
    rw [show pinSource D.uncut (D.chart.read V y) V S =
      pinSource (kernelTrace U) (D.chart.read V y) V S from hy]
  have hscore : coordDiv (fun y i => coordDeriv i (D.pinChartAction V) y)
      (D.pinChartSource V S) z = coordDiv score (D.pinChartSource V S) z := by
    unfold coordDiv
    simp only [hs]
  have hfinal := hscore.trans ((coordDiv_germ score hfield).trans he)
  have hB' : (fun q a => B a (ambientConfig q)) =
      fun q => pinSource (kernelTrace U) q V S := by
    funext q a
    exact hb a q
  rw [hB'] at hfinal
  have hd := (inputDiv_germ (Filter.EventuallyEq.rfl (f := Function.uncurry
    (fun q V => D.chart.action q + D.chart.cost q V))) hS).eq_of_nhds
  have hfin := hfinal.trans hd.symm
  convert hfin using 1
  congr 1
  funext y i
  congr 1

end

end SigmaModel.PinSourceDivergenceProof

