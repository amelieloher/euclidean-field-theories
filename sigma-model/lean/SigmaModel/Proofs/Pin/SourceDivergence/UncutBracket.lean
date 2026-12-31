module

public import SigmaModel.Proofs.Pin.SourceDivergence.JointFrame
public import SigmaModel.Proofs.Pin.SourceDivergence.UncutGerm
public import SigmaModel.Proofs.Pin.SourceDivergence.GermAlgebra
public import SigmaModel.Proofs.Lift.Twisted.Linearity

/-! PinSourceDivergence, L4436–L4453. Apply the bracket identity to local traces
of the uncut coefficients. -/

public section

namespace SigmaModel.PinSourceDivergenceProof

open Bg Filter LiftUncutSmoothProof LiftFlatScore
open scoped Topology Matrix

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

private theorem sum_elim_continuous {X Y : Type} {n : ℕ} :
    Continuous (fun p : Config X n × Config Y n => Sum.elim p.1 p.2) := by
  apply continuous_pi
  intro i
  cases i with
  | inl i => exact (continuous_apply i).comp continuous_fst
  | inr i => exact (continuous_apply i).comp continuous_snd

theorem uncut_joint_germ (hn : 3 ≤ n) (hr : ChartReady D)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ}
    {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (hl : D.IsLocal φ A F σpoly Bpoly d Cjet)
    (hupper : D.upper = C) (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (e : Sph n) (q : Config (Fine D) n) (V : Config (Coarse D) n)
    (hp : LiftCoherentPair D e q V) :
    ∃ (U : LiftLabel (Fine D) n → LiftLabel (Coarse D) n →
        JointAlgebra (Fine D) (Coarse D) n)
      (f : JointAlgebra (Fine D) (Coarse D) n),
      Function.uncurry (kernelTrace U) =ᶠ[𝓝 (q,V)] Function.uncurry D.uncut ∧
      ∀ q V, jointTrace f q V = D.chart.action q + D.chart.cost q V := by
  let p : Config (JointSite D) n := Sum.elim q V
  have hp' : LiftCoherentPair D e (p ∘ Sum.inl) (p ∘ Sum.inr) := hp
  choose G hG htrace using fun x α =>
    uncut_smooth_germ D e hn hr hc hcC hl hupper hspec x α p hp'
  let U (a : LiftLabel (Fine D) n) (b : LiftLabel (Coarse D) n) :
      JointAlgebra (Fine D) (Coarse D) n := ⟨G a b, hG a b⟩
  obtain ⟨S,hS,hs⟩ := LiftUncut.joint_extension D hn hl.2.1 hl.2.2.1
    hl.2.2.2.2.1 hl.2.2.2.2.2.2.1 (by linarith [hr.log_ge]) hr.hb
  let l : AmbientPair D →L[ℝ] (Fine D → Amb n) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inl i)
  let r : AmbientPair D →L[ℝ] (Coarse D → Amb n) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inr i)
  let f : JointAlgebra (Fine D) (Coarse D) n :=
    ⟨fun v => S (l v,r v), hS.comp (l.contDiff.prodMk r.contDiff)⟩
  refine ⟨U,f, ?_, ?_⟩
  · have he : ∀ᶠ v in 𝓝 p, ∀ a b,
        G a b (ambientConfig v) = D.uncut (v ∘ Sum.inl) (v ∘ Sum.inr) a b :=
      Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr (htrace a)
    have ht : Tendsto (fun v : Config (Fine D) n × Config (Coarse D) n =>
        Sum.elim v.1 v.2) (𝓝 (q,V)) (𝓝 p) := sum_elim_continuous.continuousAt
    filter_upwards [ht.eventually he] with v hv
    ext a b
    exact hv a b
  · intro q' V'
    exact hs q' V'

/-- The exact bracket identity on the coherent domain of the uncut lift. -/
theorem uncut_bracket_divergence (hn : 3 ≤ n) (hr : ChartReady D)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ}
    {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (hl : D.IsLocal φ A F σpoly Bpoly d Cjet)
    (hupper : D.upper = C) (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (e : Sph n) (q : Config (Fine D) n) (V : Config (Coarse D) n)
    (hp : LiftCoherentPair D e q V) (A' B' : LiftLabel (Coarse D) n → ℝ) :
    let S := fun q V => D.chart.action q + D.chart.cost q V
    liftDiv (fun r => S r V) (fun r => pinBracket D.uncut A' B' r V) q =
      liftAlong D.uncut A' (liftJointDiv S D.uncut B') q V -
      liftAlong D.uncut B' (liftJointDiv S D.uncut A') q V +
      liftJointDiv S D.uncut (pinComm A' B') q V := by
  classical
  intro S
  obtain ⟨U,f,hU,hf⟩ := uncut_joint_germ D hn hr hc hcC hl hupper hspec e q V hp
  have hS : Function.uncurry S =ᶠ[𝓝 (q,V)] Function.uncurry (jointTrace f) :=
    Filter.Eventually.of_forall fun v => (hf v.1 v.2).symm
  exact (bracket_divergence_congr hS hU.symm A' B').2
    (bracket_divergence U A' B' f q V)

/-- The joint divergence has a smooth ambient germ on the coherent domain. -/
theorem uncut_div_germ (hn : 3 ≤ n) (hr : ChartReady D)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ}
    {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (hl : D.IsLocal φ A F σpoly Bpoly d Cjet)
    (hupper : D.upper = C) (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (e : Sph n) (q : Config (Fine D) n) (V : Config (Coarse D) n)
    (hp : LiftCoherentPair D e q V) (A' : LiftLabel (Coarse D) n → ℝ) :
    ∃ g : ((Fine D → Amb n) × (Coarse D → Amb n)) → ℝ, ContDiff ℝ (⊤ : ENat) g ∧
      (fun v : Config (Fine D) n × Config (Coarse D) n =>
        g (ambientConfig v.1, ambientConfig v.2)) =ᶠ[𝓝 (q,V)]
      Function.uncurry (liftJointDiv (fun q V => D.chart.action q + D.chart.cost q V)
        D.uncut A') := by
  classical
  obtain ⟨U,f,hU,hf⟩ := uncut_joint_germ D hn hr hc hcC hl hupper hspec e q V hp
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

theorem uncut_div_linear (hn : 3 ≤ n) (hr : ChartReady D)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ}
    {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (hl : D.IsLocal φ A F σpoly Bpoly d Cjet)
    (hupper : D.upper = C) (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (e : Sph n) (q : Config (Fine D) n) (V : Config (Coarse D) n)
    (hp : LiftCoherentPair D e q V) (A' : LiftLabel (Coarse D) n → ℝ) :
    let S := fun q V => D.chart.action q + D.chart.cost q V
    liftJointDiv S D.uncut A' q V =
      ∑ a, A' a * liftJointDiv S D.uncut (pinBasis a) q V := by
  classical
  intro S
  obtain ⟨U,f,hU,hf⟩ := uncut_joint_germ D hn hr hc hcC hl hupper hspec e q V hp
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

end SigmaModel.PinSourceDivergenceProof
