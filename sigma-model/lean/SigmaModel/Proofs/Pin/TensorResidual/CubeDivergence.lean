module

public import SigmaModel.Proofs.Pin.TensorResidual.CubeGerm
public import SigmaModel.Proofs.Pin.TensorResidual.Score

/-! Exact source divergence identities on the full output cube, L4436–L4453.
The rotation algebra works on the smooth germs obtained above. -/

public section

open scoped Matrix Topology
namespace SigmaModel.PinTensorResidual

open Bg Filter LiftUncutSmoothProof LiftFlatScore LiftPushforward PinSourceDivergenceProof
noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L) (e : Sph n)

section

variable (hn : 3 ≤ n) (hr : ChartReady D)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ}
    {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (hl : D.IsLocal φ A F σpoly Bpoly d Cjet)
    (hupper : D.upper = C) (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (q : Config (Fine D) n) (V : Config (Coarse D) n) (hp : GermPair D e (Sum.elim q V))

include e hn hr hc hcC hl hupper hspec hp

/-- The physical divergence of the bracket is the commutator of the two joint
divergences together with the output generator commutator. -/
theorem cube_bracket_divergence (A' B' : LiftLabel (Coarse D) n → ℝ) :
    let S := fun q V => D.chart.action q + D.chart.cost q V
    liftDiv (fun r => S r V) (fun r => pinBracket D.uncut A' B' r V) q =
      liftAlong D.uncut A' (liftJointDiv S D.uncut B') q V -
      liftAlong D.uncut B' (liftJointDiv S D.uncut A') q V +
      liftJointDiv S D.uncut (pinComm A' B') q V := by
  classical
  intro S
  obtain ⟨U,f,hU,hf⟩ := cube_joint_germ D e hn hr hc hcC hl hupper hspec q V hp
  have hS : Function.uncurry S =ᶠ[𝓝 (q,V)] Function.uncurry (jointTrace f) :=
    Filter.Eventually.of_forall fun v => (hf v.1 v.2).symm
  exact (bracket_divergence_congr hS hU.symm A' B').2 (bracket_divergence U A' B' f q V)

/-- A smooth ambient germ for the joint divergence of any fixed generator. -/
theorem cube_div_germ (A' : LiftLabel (Coarse D) n → ℝ) :
    ∃ g : ((Fine D → Amb n) × (Coarse D → Amb n)) → ℝ, ContDiff ℝ (⊤ : ENat) g ∧
      (fun v : Config (Fine D) n × Config (Coarse D) n =>
        g (ambientConfig v.1, ambientConfig v.2)) =ᶠ[𝓝 (q,V)]
      Function.uncurry (liftJointDiv (fun q V => D.chart.action q + D.chart.cost q V)
        D.uncut A') := by
  classical
  obtain ⟨U,f,hU,hf⟩ := cube_joint_germ D e hn hr hc hcC hl hupper hspec q V hp
  obtain ⟨g,hg,he⟩ := LiftTwisted.jointDiv_smooth (kernelTrace_smooth U) A'
    (jointTrace_ambient_smooth f : LiftTwisted.Smooth (jointTrace f))
  refine ⟨g,hg, ?_⟩
  have hS : Function.uncurry (jointTrace f) =ᶠ[𝓝 (q,V)]
      Function.uncurry (fun q V => D.chart.action q + D.chart.cost q V) :=
    Filter.Eventually.of_forall fun v => hf v.1 v.2
  have hgerm : (fun v : Config (Fine D) n × Config (Coarse D) n =>
      g (ambientConfig v.1, ambientConfig v.2)) =ᶠ[𝓝 (q,V)]
      Function.uncurry (liftJointDiv (jointTrace f) (kernelTrace U) A') :=
    Filter.Eventually.of_forall fun v => he v.1 v.2
  exact hgerm.trans (jointDiv_germ hS hU A')

/-- Joint divergence is linear in the fixed output array. -/
theorem cube_div_linear (A' : LiftLabel (Coarse D) n → ℝ) :
    let S := fun q V => D.chart.action q + D.chart.cost q V
    liftJointDiv S D.uncut A' q V =
      ∑ a, A' a * liftJointDiv S D.uncut (pinBasis a) q V := by
  classical
  intro S
  obtain ⟨U,f,hU,hf⟩ := cube_joint_germ D e hn hr hc hcC hl hupper hspec q V hp
  have hS : Function.uncurry (jointTrace f) =ᶠ[𝓝 (q,V)] Function.uncurry S :=
    Filter.Eventually.of_forall fun v => hf v.1 v.2
  have h (B : LiftLabel (Coarse D) n → ℝ) :
      liftJointDiv (jointTrace f) (kernelTrace U) B q V = liftJointDiv S D.uncut B q V :=
    (jointDiv_germ hS hU B).eq_of_nhds
  rw [← h A', LiftTwisted.jointDiv_eq_sum (kernelTrace_smooth U)]
  apply Finset.sum_congr rfl
  intro a _
  convert congrArg (fun t => A' a * t) (h (pinBasis a)) using 2
  congr 1
  funext b
  by_cases hab : b = a <;> simp [pinBasis, hab]

end

/-- The coordinate divergence including the graph area correction agrees
with the physical source divergence on the full output cube. -/
theorem cube_chart_divergence (hn : 3 ≤ n) (hr : ChartReady D)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ}
    {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (hl : D.IsLocal φ A F σpoly Bpoly d Cjet)
    (hupper : D.upper = C) (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (V : Config (Coarse D) n) (z : D.InputCoord → ℝ)
    (hz : ∀ x, ‖spinChartProject (pole D.chart V x) z x‖ < LiftPushforward.scale D.chart ^ 60)
    (hp : GermPair D e (Sum.elim (D.chart.read V z) V))
    (S : PinSource (Coarse D) n) :
    coordDiv (fun y i => coordDeriv i (D.pinChartAction V) y) (D.pinChartSource V S) z =
      liftDiv (fun q => D.chart.action q + D.chart.cost q V)
        (fun q => pinSource D.uncut q V S) (D.chart.read V z) := by
  classical
  let _ : DecidableEq (Fine D) := Classical.decEq _
  let q := D.chart.read V z
  obtain ⟨U,f,hU,hf⟩ := cube_joint_germ D e hn hr hc hcC hl hupper hspec q V hp
  choose B hB hb using fun a => source_trace_smooth U V S a
  obtain ⟨G,hG,hg⟩ := jointTrace_ambient_smooth f
  let G' : (Fine D → Amb n) → ℝ := fun u => G (u,ambientConfig V)
  have hG' : Differentiable ℝ G' :=
    (hG.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  have hg' (q : Config (Fine D) n) : G' (ambientConfig q) =
      D.chart.action q + D.chart.cost q V := (hg q V).trans (hf q V)
  have hH : (D.chart.precision V)ᵀ = D.chart.precision V := (hspec V).1
  have hW := ((raw_polynomial_jets D hn hr hl V).1.1.differentiable (by simp)) z
  let score := fun y i => (D.chart.precision V *ᵥ y) i + D.chart.drift V i +
    coordDeriv i (D.chart.perturbation V) y
  have hs : ∀ i, coordDeriv i (D.pinChartAction V) z = score z i :=
    by
      intro i
      unfold score
      convert pinChartAction_score D V z hH hW i using 1 <;> congr 2
  have he := chart_weighted_div D.chart V (chart_scale D hr) z hz hH hW G' hG' hg' B
    (fun a => (hB a).differentiable (by simp))
  have hS := pinSource_germ hU.symm S
  have hcont : ContinuousAt (D.chart.read V) z := by
    have h := (read_smooth D.chart V (chart_scale D hr)).continuous.continuousAt (x := z)
    apply continuousAt_pi.mpr
    intro x
    exact tendsto_subtype_rng.mpr ((continuous_apply x).continuousAt.comp h).tendsto
  have ht : Tendsto (fun y => (D.chart.read V y,V)) (𝓝 z) (𝓝 (q,V)) :=
    hcont.prodMk continuousAt_const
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
  have hcg : coordDiv score (D.pinChartSource V S) z =
      coordDiv score (fun y i =>
        ∑ a, B a (ambientConfig (D.chart.read V y)) * chartRotation D.chart V a y i) z := by
    unfold coordDiv
    rw [hfield.eq_of_nhds]
    apply Finset.sum_congr rfl
    intro i _
    have hi : (fun y => D.pinChartSource V S y i) =ᶠ[𝓝 z] (fun y =>
        ∑ a, B a (ambientConfig (D.chart.read V y)) * chartRotation D.chart V a y i) :=
      hfield.mono fun y hy => congrFun hy i
    unfold coordDeriv
    rw [hi.fderiv_eq]
  have he' : coordDiv score (fun y i => ∑ a,
      B a (ambientConfig (D.chart.read V y)) * chartRotation D.chart V a y i) z =
      liftDiv (fun q => D.chart.action q + D.chart.cost q V)
        (fun q a => B a (ambientConfig q)) (D.chart.read V z) := by
    convert he using 1
  have hfinal := hscore.trans (hcg.trans he')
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
end SigmaModel.PinTensorResidual
