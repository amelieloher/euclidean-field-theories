module

public import SigmaModel.Proofs.Lift.Uncut.Proof
public import SigmaModel.Proofs.Pin.Patch.CompactExtension

/-! PinPatchTensor, L4411 and L4526: extension of the uncut coefficient on a
compact parent-chart neighbourhood. -/

public section

namespace SigmaModel.PinPatch

open Bg LiftFlatScore LiftFlat LiftFlatProof LiftVelocity LiftPushforward
open LiftUncutSmoothProof Filter Set
open scoped Matrix RealInnerProductSpace Topology

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

structure AnalyticData (D : LiftStepData n L) where
  dimension : 3 ≤ n
  ready : ChartReady D
  φ : ℝ → ℝ
  A : ℕ → ℝ
  F : FormClass
  σpoly : ℕ → ℕ → ℝ
  Bpoly : ℝ
  d : ℕ → ℕ
  Cjet : ℕ → ℝ
  c : ℝ
  C : ℝ
  c_pos : 0 < c
  c_le : c ≤ C
  localData : D.IsLocal φ A F σpoly Bpoly d Cjet
  upper : D.upper = C
  spectrum : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V)

variable {D} (H : AnalyticData D) (e : Sph n)

theorem ambientCoords_smooth_of_inner (u : AmbientPair D)
    (hanti : ∀ j : Coarse D, -1 < inner ℝ (u (Sum.inr j)) (e : Amb n)) :
    ContDiffAt ℝ (⊤ : ENat) (ambientCoords D e) u := by
  have hout : ContDiffAt ℝ (⊤ : ENat) (ambientOutput D e) u := by
    refine contDiffAt_pi.mpr fun i => ?_
    let P : AmbientPair D →L[ℝ] Amb n := ContinuousLinearMap.proj (Sum.inr i.1)
    have h : ContDiffAt ℝ (⊤ : ENat) (fun u => spinProj (e : Amb n) (P u)) u :=
      spinProj_smooth contDiffAt_const P.contDiff.contDiffAt
    change ContDiffAt ℝ (⊤ : ENat) (fun u =>
      ((spinNoise D.strength)⁻¹ • spinProj (e : Amb n) (P u) : Amb n) i.2) u
    exact (EuclideanSpace.proj i.2).contDiff.contDiffAt.comp _
      (h.const_smul (spinNoise D.strength)⁻¹)
  have hin : ContDiffAt ℝ (⊤ : ENat) (ambientInput D e) u := by
    refine contDiffAt_pi.mpr fun i => ?_
    let P : AmbientPair D →L[ℝ] Amb n := ContinuousLinearMap.proj (Sum.inr (D.chart.parent i.1))
    let Q : AmbientPair D →L[ℝ] Amb n := ContinuousLinearMap.proj (Sum.inl i.1)
    have ht : ContDiffAt ℝ (⊤ : ENat) (spinTriple D e i.1) u :=
      contDiffAt_const.prodMk (P.contDiff.contDiffAt.prodMk Q.contDiff.contDiffAt)
    have hpos : -1 < inner ℝ (spinTriple D e i.1 u).2.1
        (spinTriple D e i.1 u).1 := hanti _
    unfold ambientInput
    exact (EuclideanSpace.proj i.2).contDiff.contDiffAt.comp _
      (((physicalInput_smooth _ hpos).comp _ ht).const_smul (spinNoise D.strength)⁻¹)
  exact hout.prodMk hin

theorem ambientColumn_smooth_general (x : LiftLabel (Fine D) n) (j : Fin n)
    (u : AmbientPair D)
    (hanti : -1 < inner ℝ (u (Sum.inr (D.chart.parent x.1))) (e : Amb n))
    (hu : ‖spinProj (e : Amb n) (u (Sum.inr (D.chart.parent x.1)))‖ < 1)
    (hv : ‖physicalInput (spinTriple D e x.1 u)‖ < 1) :
    ContDiffAt ℝ (⊤ : ENat) (ambientColumn D e x j) u := by
  have ht : ContDiffAt ℝ (⊤ : ENat) (spinTriple D e x.1) u :=
    contDiffAt_const.prodMk ((contDiff_apply ℝ _ _).contDiffAt.prodMk
      (contDiff_apply ℝ _ _).contDiffAt)
  have hpt := (physicalTriple_smooth (spinTriple D e x.1 u) hanti).comp _ ht
  exact (column_smooth _ (commonPoint_contDiffAt e hu hv) x.2 j).comp u hpt

include H in
theorem ambientUncut_smooth_general (x : LiftLabel (Fine D) n)
    (α : LiftLabel (Coarse D) n) (u : AmbientPair D)
    (hanti : ∀ j : Coarse D, -1 < inner ℝ (u (Sum.inr j)) (e : Amb n))
    (hV : ∀ j, ‖spinProj (e : Amb n) (u (Sum.inr j))‖ < 1)
    (hq : ∀ x, ‖physicalInput (spinTriple D e x u)‖ < 1)
    (hw : ‖ambientOutput D e u‖ < radius D) :
    ContDiffAt ℝ (⊤ : ENat) (ambientUncut D e x α) u := by
  have hcoord := ambientCoords_smooth_of_inner e u hanti
  have hvel := velocity_smooth H.dimension H.φ H.A H.F H.σpoly H.Bpoly H.d H.c H.C
    H.c_pos H.c_le H.Cjet D H.ready H.localData H.upper H.spectrum e α
    (ambientCoords D e u) hw
  have hcomp := hvel.comp u hcoord
  have hcol j := ambientColumn_smooth_general e x j u (hanti _) (hV _) (hq _)
  unfold ambientUncut
  exact contDiffAt_const.add (contDiffAt_const.mul
    (ContDiffAt.sum fun j _ => (hcol j).mul (contDiffAt_pi.mp hcomp (x.1,j))))

def chartOpen : Set (AmbientPair D) :=
  {u | (∀ j : Coarse D, -1 < inner ℝ (u (Sum.inr j)) (e : Amb n)) ∧
    (∀ j, ‖spinProj (e : Amb n) (u (Sum.inr j))‖ < 1) ∧
    (∀ x, ‖physicalInput (spinTriple D e x u)‖ < 1) ∧
    ‖ambientOutput D e u‖ < radius D}

theorem chartOpen_isOpen : IsOpen (chartOpen (D := D) e) := by
  rw [isOpen_iff_mem_nhds]
  intro u hu
  obtain ⟨ha,hv,hq,hw⟩ := hu
  have ha' : ∀ j : Coarse D, ∀ᶠ v in 𝓝 u,
      -1 < inner ℝ (v (Sum.inr j)) (e : Amb n) := fun j =>
    ((continuous_apply (Sum.inr j)).inner continuous_const).continuousAt.eventually
      (lt_mem_nhds (ha j))
  have hv' : ∀ j : Coarse D, ∀ᶠ v in 𝓝 u,
      ‖spinProj (e : Amb n) (v (Sum.inr j))‖ < 1 := by
    intro j
    have h := spinProj_smooth (contDiffAt_const : ContDiffAt ℝ (⊤ : ENat)
      (fun _ : AmbientPair D => (e : Amb n)) u) (contDiff_apply ℝ _ (Sum.inr j)).contDiffAt
    exact h.continuousAt.norm.eventually (gt_mem_nhds (hv j))
  have hq' : ∀ x : Fine D, ∀ᶠ v in 𝓝 u,
      ‖physicalInput (spinTriple D e x v)‖ < 1 := by
    intro x
    have ht : ContDiffAt ℝ (⊤ : ENat) (spinTriple D e x) u :=
      contDiffAt_const.prodMk ((contDiff_apply ℝ _ _).contDiffAt.prodMk
        (contDiff_apply ℝ _ _).contDiffAt)
    have h := (physicalInput_smooth (spinTriple D e x u) (ha (D.chart.parent x))).comp u ht
    exact h.continuousAt.norm.eventually (gt_mem_nhds (hq x))
  have hw' : ∀ᶠ v in 𝓝 u, ‖ambientOutput D e v‖ < radius D :=
    (ambientCoords_smooth_of_inner e u ha).continuousAt.fst.norm.eventually (gt_mem_nhds hw)
  filter_upwards [eventually_all.mpr ha', eventually_all.mpr hv',
    eventually_all.mpr hq', hw'] with v ha hv hq hw
  exact ⟨ha,hv,hq,hw⟩

@[expose] def chartCompact : Set (AmbientPair D) :=
  {u | (∀ j, ‖u j‖ = 1) ∧
    (∀ j : Coarse D, 1/2 ≤ inner ℝ (e : Amb n) (u (Sum.inr j))) ∧
    (∀ x : Fine D, 1/2 ≤ inner ℝ (u (Sum.inr (D.chart.parent x))) (u (Sum.inl x))) ∧
    ‖ambientOutput D e u‖ ≤ 2 * Real.log D.strength ^ 45}

theorem ambientOutput_continuous : Continuous (ambientOutput D e) := by
  apply continuous_pi
  intro j
  have hp : ContDiff ℝ (⊤ : ENat) (fun u : AmbientPair D =>
      spinProj (e : Amb n) (u (Sum.inr j.1))) := by
    apply contDiff_iff_contDiffAt.mpr
    intro u
    exact spinProj_smooth contDiffAt_const (contDiff_apply ℝ _ _).contDiffAt
  exact (EuclideanSpace.proj j.2).continuous.comp
    (hp.continuous.const_smul (spinNoise D.strength)⁻¹)

theorem chartCompact_isCompact : IsCompact (chartCompact (D := D) e) := by
  let K : Set (AmbientPair D) := {u | ∀ j, u j ∈ Metric.sphere (0 : Amb n) 1}
  have hk : IsCompact K := isCompact_pi_infinite fun _ => isCompact_sphere _ _
  let T : Set (AmbientPair D) :=
    (⋂ j : Coarse D, {u | 1/2 ≤ inner ℝ (e : Amb n) (u (Sum.inr j))}) ∩
    (⋂ x : Fine D, {u | 1/2 ≤ inner ℝ (u (Sum.inr (D.chart.parent x))) (u (Sum.inl x))}) ∩
    {u | ‖ambientOutput D e u‖ ≤ 2 * Real.log D.strength ^ 45}
  have ht : IsClosed T :=
    ((isClosed_iInter fun _ => isClosed_le continuous_const
      (continuous_const.inner (continuous_apply _))).inter
      (isClosed_iInter fun _ => isClosed_le continuous_const
        ((continuous_apply _).inner (continuous_apply _)))).inter
      (isClosed_le (ambientOutput_continuous e).norm continuous_const)
  have he : chartCompact (D := D) e = K ∩ T := by
    ext u
    simp [chartCompact, K, T, and_assoc]
  rw [he]
  exact hk.inter_right ht

include H in
theorem chartCompact_subset : chartCompact (D := D) e ⊆ chartOpen (D := D) e := by
  intro u hu
  obtain ⟨hn,ha,hq,hw⟩ := hu
  let p : Config (JointSite D) n := fun j =>
    ⟨u j, by rw [Metric.mem_sphere, dist_zero_right]; exact hn j⟩
  have hp : ambientConfig p = u := rfl
  have ha' : ∀ j : Coarse D, 0 < inner ℝ (e : Amb n) (p (Sum.inr j) : Amb n) :=
    fun j => lt_of_lt_of_le (by norm_num) (ha j)
  have hq' : ∀ x : Fine D, 0 < inner ℝ (p (Sum.inr (D.chart.parent x)) : Amb n)
      (p (Sum.inl x) : Amb n) := fun x => lt_of_lt_of_le (by norm_num) (hq x)
  obtain ⟨hv,hx⟩ := positive_physical D e p ha' hq'
  refine ⟨fun j => ?_, fun j => hv j, fun x => hx x, ?_⟩
  · rw [real_inner_comm]
    exact lt_trans (by norm_num) (ha' j)
  · have hs : 3 ≤ Real.log D.strength := H.ready.log_ge
    have hs' : 1 ≤ Real.log D.strength := by linarith
    have h : 2 * Real.log D.strength ^ 45 < radius D := by
      have hpow : 2 * Real.log D.strength ^ 45 < Real.log D.strength ^ 46 := by
        rw [show (Real.log D.strength)^46 = Real.log D.strength *
          Real.log D.strength ^ 45 by ring]
        exact mul_lt_mul_of_pos_right (by linarith) (pow_pos (by linarith) _)
      exact hpow.trans_le (pow_le_pow_right₀ hs' (by decide : 46 ≤ 60))
    exact hw.trans_lt h

include H in
theorem uncut_extension (x : LiftLabel (Fine D) n) (α : LiftLabel (Coarse D) n) :
    ∃ G : AmbientPair D → ℝ, ContDiff ℝ (⊤ : ENat) G ∧
      ∀ p : Config (JointSite D) n, ambientConfig p ∈ chartCompact (D := D) e →
        ∀ᶠ v in 𝓝 p, G (ambientConfig v) = D.uncut (v ∘ Sum.inl) (v ∘ Sum.inr) x α := by
  have hsm : ContDiffOn ℝ (⊤ : ENat) (ambientUncut D e x α) (chartOpen (D := D) e) := by
    intro u hu
    exact (ambientUncut_smooth_general H e x α u hu.1 hu.2.1 hu.2.2.1 hu.2.2.2).contDiffWithinAt
  obtain ⟨G,hG,htrace⟩ := smooth_extension_on_compact (chartCompact (D := D) e)
    (chartOpen (D := D) e) (chartCompact_isCompact e) (chartOpen_isOpen e)
    (chartCompact_subset H e) _ hsm
  refine ⟨G,hG,fun p hp => ?_⟩
  have hready : RawReady D :=
    ⟨H.ready, raw_cov_posDef D H.c H.C H.c_pos H.c_le H.upper H.spectrum,
      raw_polynomial_jets D H.dimension H.ready H.localData⟩
  have ⟨_, hV, hq, _⟩ := hp
  have hsite (i : JointSite D) : Continuous (fun v : Config (JointSite D) n => (v i : Amb n)) :=
    continuous_subtype_val.comp (continuous_apply i)
  have hV' (j : Coarse D) : ∀ᶠ v in 𝓝 p, 0 < inner ℝ (e : Amb n) (v (Sum.inr j) : Amb n) :=
    (continuous_const.inner (hsite _)).continuousAt.eventually
      (lt_mem_nhds (lt_of_lt_of_le (by norm_num) (hV j)))
  have hq' (i : Fine D) : ∀ᶠ v in 𝓝 p, 0 <
      inner ℝ (v (Sum.inr (D.chart.parent i)) : Amb n) (v (Sum.inl i) : Amb n) :=
    ((hsite _).inner (hsite _)).continuousAt.eventually
      (lt_mem_nhds (lt_of_lt_of_le (by norm_num) (hq i)))
  have hc : Continuous (ambientConfig : Config (JointSite D) n → AmbientPair D) :=
    continuous_pi hsite
  filter_upwards [(htrace _ hp).comp_tendsto hc.continuousAt,
    eventually_all.mpr hV', eventually_all.mpr hq'] with v hv hV hq
  exact hv.trans (ambientUncut_trace D hready e x α v hV hq)

end

end SigmaModel.PinPatch
