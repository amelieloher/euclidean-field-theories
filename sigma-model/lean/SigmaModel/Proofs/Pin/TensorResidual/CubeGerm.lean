module

public import SigmaModel.Proofs.Pin.TensorResidual.CubeKernel
public import SigmaModel.Proofs.Pin.SourceDivergence.UncutChartDivergence

/-! Smooth germs of the uncut lift for the full output cube (L4436–L4453).
The extension argument adapts SourceDivergence/UncutGerm.lean in this repository
to the larger domain using the normal translation of OutputShift.lean. -/

public section

open scoped Matrix RealInnerProductSpace Topology
namespace SigmaModel.PinTensorResidual

open Bg Filter LiftUncutSmoothProof LiftFlatScore PinSourceDivergenceProof
noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L) (e : Sph n)

private theorem spinTriple_smooth (x : Fine D) :
    ContDiff ℝ (⊤ : ENat) (spinTriple D e x) :=
  contDiff_const.prodMk ((ContinuousLinearMap.proj (Sum.inr (D.chart.parent x)) :
    AmbientPair D →L[ℝ] Amb n).contDiff.prodMk
    (ContinuousLinearMap.proj (Sum.inl x) : AmbientPair D →L[ℝ] Amb n).contDiff)

private theorem physical_smooth (u : AmbientPair D) (x : Fine D)
    (h : -1 < inner ℝ (u (Sum.inr (D.chart.parent x))) (e : Amb n)) :
    ContDiffAt ℝ (⊤ : ENat) (fun v => physicalInput (spinTriple D e x v)) u :=
  (physicalInput_smooth _ h).comp u (spinTriple_smooth D e x).contDiffAt

private theorem output_smooth :
    ContDiff ℝ (⊤ : ENat) (ambientOutput D e) := by
  apply contDiff_iff_contDiffAt.mpr
  intro u
  refine contDiffAt_pi.mpr fun i => ?_
  let P : AmbientPair D →L[ℝ] Amb n := ContinuousLinearMap.proj (Sum.inr i.1)
  have h : ContDiffAt ℝ (⊤ : ENat) (fun v => spinProj (e : Amb n) (P v)) u :=
    spinProj_smooth contDiffAt_const P.contDiff.contDiffAt
  exact (EuclideanSpace.proj i.2).contDiff.contDiffAt.comp _
    (h.const_smul (spinNoise D.strength)⁻¹)

private theorem coordinates_smooth (u : AmbientPair D)
    (h : ∀ x : Fine D, -1 < inner ℝ (u (Sum.inr (D.chart.parent x))) (e : Amb n)) :
    ContDiffAt ℝ (⊤ : ENat) (ambientCoords D e) u := by
  refine (output_smooth D e).contDiffAt.prodMk (contDiffAt_pi.mpr fun i => ?_)
  exact (EuclideanSpace.proj i.2).contDiff.contDiffAt.comp _
    ((physical_smooth D e u i.1 (h i.1)).const_smul (spinNoise D.strength)⁻¹)

private theorem column_smooth_at (u : AmbientPair D) (x : LiftLabel (Fine D) n) (j : Fin n)
    (h : -1 < inner ℝ (u (Sum.inr (D.chart.parent x.1))) (e : Amb n))
    (hu : ‖spinProj (e : Amb n) (u (Sum.inr (D.chart.parent x.1)))‖ < 1)
    (hv : ‖physicalInput (spinTriple D e x.1 u)‖ < 1) :
    ContDiffAt ℝ (⊤ : ENat) (ambientColumn D e x j) u := by
  have hpt := (physicalTriple_smooth (spinTriple D e x.1 u) h).comp _
    (spinTriple_smooth D e x.1).contDiffAt
  exact (column_smooth _ (LiftFlatProof.commonPoint_contDiffAt e hu hv) x.2 j).comp u hpt

/-- Data needed for smooth germs at positive spin pairs. -/
structure GermPair (p : Config (JointSite D) n) : Prop where
  outputPos : ∀ j : Coarse D, 0 < inner ℝ (e : Amb n) (p (Sum.inr j) : Amb n)
  inputPos : ∀ x : Fine D, 0 < inner ℝ (p (Sum.inr (D.chart.parent x)) : Amb n)
    (p (Sum.inl x) : Amb n)
  outputSmall : ∀ j : Coarse D, ‖spinProj e (p (Sum.inr j) : Amb n)‖ < 1
  inputSmall : ∀ x : Fine D, ‖physicalInput (spinTriple D e x (ambientConfig p))‖ < 1
  outputCoord : ‖ambientOutput D e (ambientConfig p)‖ < radius D

theorem cube_smooth_germ (hn : 3 ≤ n) (hr : ChartReady D)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ}
    {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (hl : D.IsLocal φ A F σpoly Bpoly d Cjet)
    (hupper : D.upper = C) (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (x : LiftLabel (Fine D) n) (α : LiftLabel (Coarse D) n) (p : Config (JointSite D) n)
    (hp : GermPair D e p) :
    ∃ G : AmbientPair D → ℝ, ContDiff ℝ (⊤ : ENat) G ∧
      ∀ᶠ v in 𝓝 p, G (ambientConfig v) = D.uncut (v ∘ Sum.inl) (v ∘ Sum.inr) x α := by
  let u := ambientConfig p
  have hanti (x : Fine D) : -1 < inner ℝ (u (Sum.inr (D.chart.parent x))) (e : Amb n) := by
    rw [real_inner_comm]
    exact lt_trans (by norm_num) (hp.outputPos _)
  have h₁ : ∀ᶠ v in 𝓝 u, ∀ x : Fine D,
      -1 < inner ℝ (v (Sum.inr (D.chart.parent x))) (e : Amb n) := by
    apply Filter.eventually_all.mpr
    intro x
    exact continuousAt_const.eventually_lt
      ((continuous_apply _).inner continuous_const).continuousAt (hanti x)
  have h₂ : ∀ᶠ v in 𝓝 u,
      ‖spinProj (e : Amb n) (v (Sum.inr (D.chart.parent x.1)))‖ < 1 := by
    have hs := spinProj_smooth (contDiffAt_const : ContDiffAt ℝ (⊤ : ENat)
      (fun _ : AmbientPair D => (e : Amb n)) u)
      (ContinuousLinearMap.proj (Sum.inr (D.chart.parent x.1))).contDiff.contDiffAt
    exact hs.continuousAt.norm.eventually_lt continuousAt_const (hp.outputSmall _)
  have h₃ : ∀ᶠ v in 𝓝 u, ‖physicalInput (spinTriple D e x.1 v)‖ < 1 :=
    (physical_smooth D e u x.1 (hanti x.1)).continuousAt.norm.eventually_lt
      continuousAt_const (hp.inputSmall x.1)
  have h₄ : ∀ᶠ v in 𝓝 u, ‖ambientOutput D e v‖ < radius D :=
    (output_smooth D e).continuous.continuousAt.norm.eventually_lt continuousAt_const hp.outputCoord
  have hnear : ∀ᶠ v in 𝓝 u, ContDiffAt ℝ (⊤ : ENat) (ambientUncut D e x α) v := by
    filter_upwards [h₁,h₂,h₃,h₄] with v ha hb hd hw
    have hvel := velocity_smooth hn φ A F σpoly Bpoly d c C hc hcC Cjet D hr hl hupper
      hspec e α (ambientCoords D e v) hw
    have hcomp := hvel.comp v (coordinates_smooth D e v ha)
    unfold ambientUncut
    exact contDiffAt_const.add (contDiffAt_const.mul
      (ContDiffAt.sum fun j _ => (column_smooth_at D e v x j (ha x.1) hb hd).mul
        (contDiffAt_pi.mp hcomp (x.1,j))))
  obtain ⟨G,hG,hEq⟩ := extend_smooth_germ (f := ambientUncut D e x α) hnear
    (fun v hv => (show ContDiffAt ℝ (⊤ : ENat) (ambientUncut D e x α) v
      from hv).contDiffWithinAt)
  have hready : RawReady D :=
    ⟨hr, raw_cov_posDef D c C hc hcC hupper hspec, raw_polynomial_jets D hn hr hl⟩
  have hsite (i : JointSite D) :
      Continuous (fun v : Config (JointSite D) n => (v i : Amb n)) :=
    continuous_subtype_val.comp (continuous_apply i)
  have hV (j : Coarse D) : ∀ᶠ v in 𝓝 p, 0 < inner ℝ (e : Amb n) (v (Sum.inr j) : Amb n) :=
    (continuous_const.inner (hsite _)).continuousAt.eventually (lt_mem_nhds (hp.outputPos j))
  have hq (i : Fine D) : ∀ᶠ v in 𝓝 p,
      0 < inner ℝ (v (Sum.inr (D.chart.parent i)) : Amb n) (v (Sum.inl i) : Amb n) :=
    ((hsite _).inner (hsite _)).continuousAt.eventually (lt_mem_nhds (hp.inputPos i))
  have ht : Tendsto (ambientConfig (n := n) (ι := JointSite D)) (𝓝 p) (𝓝 u) :=
    LocDerivative.ambientConfig_continuous.continuousAt
  refine ⟨G,hG,?_⟩
  filter_upwards [hEq.comp_tendsto ht, Filter.eventually_all.mpr hV,
    Filter.eventually_all.mpr hq] with v hv hV' hq'
  exact hv.trans (ambientUncut_trace D hready e x α v hV' hq')

/-- Readouts on the full output cube have smooth-germ data for every clipped
input coordinate. -/
theorem cube_read_germ_pair (hr : ChartReady D) (hns : (n:ℝ) ≤ Real.log D.strength)
    (w : D.OutputCoord → ℝ) (hw : ‖w‖ ≤ Real.log D.strength ^ 45)
    (z : D.InputCoord → ℝ) :
    let V := D.chart.outputAt e w
    GermPair D e (Sum.elim (D.chart.read V z) V) := by
  intro V
  let q := D.chart.read V z
  have hV := cube_output D hr e w hw
  refine ⟨hV.positive, fun x => (read_small D hr V z x).1,
    fun j => (hV.small j).trans_lt (by norm_num), fun x => ?_, ?_⟩
  · let v := V (D.chart.parent x)
    have ha : -1 < inner ℝ (v : Amb n) (e : Amb n) := by
      rw [real_inner_comm]
      exact (by norm_num : (-1:ℝ) < 0).trans (hV.positive _)
    change ‖shortestRotation v e (spinProj v (q x : Amb n))‖ < _
    rw [(ShortestRotation.proof n v e ha).1]
    exact (read_small D hr V z x).2.trans_lt (by norm_num)
  · change ‖(fun i : D.OutputCoord => ((spinNoise D.strength)⁻¹ •
      spinProj e (V i.1 : Amb n) : Amb n) i.2)‖ < radius D
    rw [hV.canonical]
    have hnorm : ‖canon D e w‖ ≤ Real.log D.strength ^ 46 := by
      apply (pi_norm_le_iff_of_nonneg (by positivity [hr.hs])).mpr
      intro i
      calc
        _ ≤ ‖LiftPushforward.ambientProj e (siteVector i.1 w)‖ := PiLp.norm_apply_le _ _
        _ ≤ ‖siteVector i.1 w‖ := SpinOutput.project_norm_le _ _
        _ ≤ n * ‖w‖ := ((siteVector i.1).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (siteVector_norm _) (norm_nonneg _))
        _ ≤ Real.log D.strength * Real.log D.strength ^ 45 :=
          mul_le_mul hns hw (norm_nonneg _) (by linarith [hr.hs])
        _ = _ := by ring
    exact hnorm.trans_lt (pow_lt_pow_right₀ (by linarith [hr.log_ge]) (by decide : 46 < 60))

/-- Joint smooth algebra representatives on the wider common chart. -/
theorem cube_joint_germ (hn : 3 ≤ n) (hr : ChartReady D)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ}
    {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (hl : D.IsLocal φ A F σpoly Bpoly d Cjet)
    (hupper : D.upper = C) (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (q : Config (Fine D) n) (V : Config (Coarse D) n)
    (hp : GermPair D e (Sum.elim q V)) :
    ∃ (U : LiftLabel (Fine D) n → LiftLabel (Coarse D) n →
        JointAlgebra (Fine D) (Coarse D) n)
      (f : JointAlgebra (Fine D) (Coarse D) n),
      Function.uncurry (kernelTrace U) =ᶠ[𝓝 (q,V)] Function.uncurry D.uncut ∧
      ∀ q V, jointTrace f q V = D.chart.action q + D.chart.cost q V := by
  let p : Config (JointSite D) n := Sum.elim q V
  choose G hG htrace using fun x α =>
    cube_smooth_germ D e hn hr hc hcC hl hupper hspec x α p hp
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
        Sum.elim v.1 v.2) (𝓝 (q,V)) (𝓝 p) := by
      have h : Continuous (fun v : Config (Fine D) n × Config (Coarse D) n =>
          Sum.elim v.1 v.2) := by
        apply continuous_pi
        intro i
        cases i with
        | inl i => exact (continuous_apply i).comp continuous_fst
        | inr i => exact (continuous_apply i).comp continuous_snd
      exact h.continuousAt
    filter_upwards [ht.eventually he] with v hv
    ext a b
    exact hv a b
  · intro q' V'
    exact hs q' V'

end
end SigmaModel.PinTensorResidual
