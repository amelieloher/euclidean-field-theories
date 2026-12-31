module

public import SigmaModel.Proofs.Stiff.Inverse.GaugeVariation
public import SigmaModel.Proofs.Stiff.Inverse.JointHistory
public import SigmaModel.Proofs.Stiff.Interpolation.Core
public import SigmaModel.Proofs.Stiff.Interpolation.Site

/-!
# ConditionalInverse: smoothness with independent frame variables
P2:L2465–2489 and P2:L2577–2579.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff Filter ConditionalInterpolation
open scoped Topology RealInnerProductSpace

noncomputable section

variable {g : Grid} {d : ℕ}

abbrev FrameParameters (g : Grid) (d : ℕ) := FieldAndFrame g d × EuclidCoords g.X d

@[expose] def frameBase (V : Config g.Y (d+1)) (e : LinearFrame g d)
    (z : EuclidCoords g.X d) : FrameParameters g d := (((fun Y => (V Y : Amb (d+1))), e), z)

private def hats (P : FrameParameters g d) (Y : g.Y) : Amb (d+1) := hat (P.1.1 Y)

private def predHat (D : ConditionalData g d) (P : FrameParameters g d)
    (x : g.X) : Amb (d+1) := hat (∑ Y, g.P D.φ D.incoming.K x Y • hats P Y)

private def cut (D : ConditionalData g d) (P : FrameParameters g d) (x : g.X) : Amb d :=
  cutCoord D.trunc D.tests.τ (euclidSite P.2 x)

private def spins (D : ConditionalData g d) (P : FrameParameters g d) (x : g.X) : Amb (d+1) :=
  Real.sqrt (1 - ‖cut D P x‖^2) • predHat D P x + P.1.2 x (cut D P x)

private theorem predHat_base (D : ConditionalData g d) (V : Config g.Y (d+1))
    (e : LinearFrame g d) (z : EuclidCoords g.X d) (x : g.X) :
    predHat D (frameBase V e z) x = D.pred V x := by
  unfold predHat hats frameBase
  simp only [CompactMinimumTools.hat_coe]
  rfl

private theorem spins_base {D : ConditionalData g d} {V : Config g.Y (d+1)}
    {E : Frame d g.X} {e : LinearFrame g d} (he : ∀ x, E x = e x)
    (z : EuclidCoords g.X d) (x : g.X) :
    spins D (frameBase V e z) x = D.q V E z x := by
  rw [spins, predHat_base]
  unfold ConditionalData.q spinAt
  rw [he]
  rfl

structure FrameDomain (D : ConditionalData g d) (V : Config g.Y (d+1))
    (e : LinearFrame g d) : Prop where
  field : FieldData D V (fun x u => e x u)
  pred_ne : ∀ x, g.predict D.φ D.incoming.K V x ≠ 0

variable {D : ConditionalData g d} {V : Config g.Y (d+1)} {e : LinearFrame g d}

private theorem hats_smooth (z : EuclidCoords g.X d) (Y : g.Y) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun P : FrameParameters g d => hats P Y) (frameBase V e z) := by
  have h₀ : (V Y : Amb (d+1)) ≠ 0 := CompactQuartic.spin_ne_zero (V Y)
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun P : FrameParameters g d => P.1.1 Y)
      (frameBase V e z) := by fun_prop
  exact (CompactQuartic.hat_smooth h₀).comp (frameBase V e z) hs

private theorem predHat_smooth (h : FrameDomain D V e) (z : EuclidCoords g.X d) (x : g.X) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun P : FrameParameters g d => predHat D P x) (frameBase V e z) := by
  have he : ∑ Y, g.P D.φ D.incoming.K x Y • hats (frameBase V e z) Y =
      g.predict D.φ D.incoming.K V x := by
    simp only [hats, frameBase, CompactMinimumTools.hat_coe]
    rfl
  exact (CompactQuartic.hat_smooth (he.symm ▸ h.pred_ne x)).comp _
    (ContDiffAt.sum fun Y _ => (hats_smooth z Y).const_smul _)

private theorem cut_smoothAt (h : FrameDomain D V e) (z : EuclidCoords g.X d) (x : g.X) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun P : FrameParameters g d => cut D P x) (frameBase V e z) :=
  ((cut_smooth D.trunc h.field.tau_pos).comp ((siteL x).contDiff.comp contDiff_snd)).contDiffAt

private theorem spins_smooth (h : FrameDomain D V e) (z : EuclidCoords g.X d) :
    ContDiffAt ℝ (⊤ : ℕ∞) (spins D) (frameBase V e z) := by
  apply contDiffAt_pi.mpr
  intro x
  have hs : 0 < 1 - ‖cut D (frameBase V e z) x‖^2 := by
    have hh := cut_norm_le D.trunc h.field.tau_pos (euclidSite z x)
    change ‖cut D (frameBase V e z) x‖ ≤ D.tests.τ / 16 at hh
    nlinarith [h.field.tau_lt, norm_nonneg (cut D (frameBase V e z) x)]
  have ht := cut_smoothAt h z x
  have he : ContDiffAt ℝ (⊤ : ℕ∞) (fun P : FrameParameters g d => P.1.2 x)
      (frameBase V e z) := by fun_prop
  exact (((contDiffAt_const.sub (ht.norm_sq ℝ)).sqrt hs.ne').smul
    (predHat_smooth h z x)).add (he.clm_apply ht)

private theorem meanHat_smooth (h : FrameDomain D V e) (z : EuclidCoords g.X d) (Y : g.Y) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun P : FrameParameters g d =>
      hat (∑ x, g.Q D.φ Y x • hat (spins D P x))) (frameBase V e z) := by
  let W : Config g.X (d+1) := fun x => ⟨D.q V (fun x => e x) z x,
    mem_sphere_zero_iff_norm.mpr (h.field.unit z x)⟩
  have hbase : ∀ x, spins D (frameBase V e z) x = (W x : Amb (d+1)) :=
    spins_base (fun _ => rfl) z
  have hmean := (h.field.inside z W (fun _ => rfl)).2 Y
  have he : ∑ x, g.Q D.φ Y x • hat (spins D (frameBase V e z) x) = g.mean D.φ W Y := by
    simp only [hbase, CompactMinimumTools.hat_coe]
    rfl
  have hne : g.mean D.φ W Y ≠ 0 := norm_pos_iff.mp (by linarith)
  refine (CompactQuartic.hat_smooth (he.symm ▸ hne)).comp _ (ContDiffAt.sum fun x _ => ?_)
  have hne' : spins D (frameBase V e z) x ≠ 0 :=
    (hbase x).symm ▸ CompactQuartic.spin_ne_zero (W x)
  have hs := (contDiffAt_pi.mp (spins_smooth h z)) x
  exact ((CompactQuartic.hat_smooth hne').comp (frameBase V e z) hs).const_smul (g.Q D.φ Y x)

private theorem energy_smooth (h : FrameDomain D V e) (z : EuclidCoords g.X d) :
    ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension D.incoming.U ∘ spins D) (frameBase V e z) := by
  let q : Config g.X (d+1) := fun x => ⟨D.q V (fun x => e x) z x,
    mem_sphere_zero_iff_norm.mpr (h.field.unit z x)⟩
  have hs : spins D (frameBase V e z) = fun x => (q x : Amb (d+1)) :=
    funext (spins_base (fun _ => rfl) z)
  have hmem : spins D (frameBase V e z) ∈ ambientChart (chart D.tests.τ) := by
    rw [hs]
    refine ⟨fun x => CompactQuartic.spin_ne_zero (q x), ?_⟩
    simp only [CompactLocalCentres.unitSpin_coe]
    exact fun b => ((h.field.inside z q (fun _ => rfl)).1 b).trans (by linarith [h.field.tau_pos])
  have ho := CompactLocalCentres.isOpen_ambientChart (chart D.tests.τ : Set (Config g.X (d+1)))
    (CompactLocalCentres.isOpen_chart _)
  exact (h.field.energy.contDiffAt (ho.mem_nhds hmem)).comp (frameBase V e z) (spins_smooth h z)

private theorem quad_smoothAt (D : ConditionalData g d) (p : FrameParameters g d)
    (w : g.X → FrameParameters g d → Amb d)
    (hw : ∀ x, ContDiffAt ℝ (⊤ : ℕ∞) (w x) p) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun P : FrameParameters g d =>
      D.quad (fun x => P.1.2 x) (fun x => w x P)) p := by
  have hl (x : g.X) : ContDiffAt ℝ (⊤ : ℕ∞) (fun P : FrameParameters g d => P.1.2 x) p := by
    fun_prop
  have he (x : g.X) := (hl x).clm_apply (hw x)
  unfold ConditionalData.quad
  exact (ContDiffAt.sum fun x _ => ContDiffAt.sum fun y _ =>
    ((he x).inner ℝ (he y)).const_smul (g.A D.φ D.incoming.K x y)).div_const 2

private def regularAmbient (D : ConditionalData g d) (P : FrameParameters g d) :=
  normalizedExtension D.incoming.U (spins D P) +
    (∑ Y, ‖hats P Y - hat (∑ x, g.Q D.φ Y x • hat (spins D P x))‖^2 / 2) +
    D.quad (fun x => P.1.2 x) (euclidSite P.2) -
      D.quad (fun x => P.1.2 x) (cut D P) +
    (∑ x, Real.log (1-‖cut D P x‖^2)) / (2*D.b)

private theorem regularAmbient_smooth (h : FrameDomain D V e) (z : EuclidCoords g.X d) :
    ContDiffAt ℝ (⊤ : ℕ∞) (regularAmbient D) (frameBase V e z) := by
  have hw (x : g.X) : ContDiffAt ℝ (⊤ : ℕ∞) (fun P : FrameParameters g d => euclidSite P.2 x)
      (frameBase V e z) := ((siteL x).contDiff.comp contDiff_snd).contDiffAt
  have hlog (x : g.X) : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun P : FrameParameters g d => Real.log (1-‖cut D P x‖^2)) (frameBase V e z) := by
    refine (contDiffAt_const.sub ((cut_smoothAt h z x).norm_sq ℝ)).log ?_
    have hu := cut_norm_le D.trunc h.field.tau_pos (euclidSite z x)
    change ‖cut D (frameBase V e z) x‖ ≤ _ at hu
    exact ne_of_gt (by nlinarith [h.field.tau_lt, norm_nonneg (cut D (frameBase V e z) x)])
  have hmean := ContDiffAt.sum fun Y (_ : Y ∈ Finset.univ) =>
    (((hats_smooth (V := V) (e := e) z Y).sub (meanHat_smooth h z Y)).norm_sq ℝ).div_const 2
  unfold regularAmbient
  exact ((((energy_smooth h z).add hmean).add (quad_smoothAt D _ _ hw)).sub
    (quad_smoothAt D _ _ (cut_smoothAt h z))).add
      ((ContDiffAt.sum fun x _ => hlog x).div_const _)

private theorem frame_nondegenerate (h : FrameDomain D V e) (z : EuclidCoords g.X d) :
    ∀ᶠ P in 𝓝 (frameBase V e z), (∀ Y, P.1.1 Y ≠ 0) ∧ (∀ x, spins D P x ≠ 0) := by
  refine (eventually_all.mpr fun Y => ?_).and (eventually_all.mpr fun x => ?_)
  · exact ((continuous_apply Y).comp (continuous_fst.comp continuous_fst)).continuousAt
      |>.eventually_ne (CompactQuartic.spin_ne_zero (V Y))
  · have hne : spins D (frameBase V e z) x ≠ 0 := by
      rw [spins_base (fun _ => rfl)]
      exact norm_pos_iff.mp (by rw [h.field.unit]; norm_num)
    exact ((contDiffAt_pi.mp (spins_smooth h z)) x).continuousAt.eventually_ne hne

private theorem regularAmbient_eq (P : FrameParameters g d) (hp : ∀ Y, P.1.1 Y ≠ 0)
    (hq : ∀ x, spins D P x ≠ 0) :
    ambientFramePotential D none P.2 P.1 = regularAmbient D P := by
  let V' : Config g.Y (d+1) := fun Y => unitSpin (P.1.1 Y) (hp Y)
  let q : Config g.X (d+1) := fun x => unitSpin (spins D P x) (hq x)
  have hS : D.q V' (fun x => P.1.2 x) P.2 = spins D P := rfl
  have ha : g.Wzero D.φ q V' =
      ∑ Y, ‖hats P Y - hat (∑ x, g.Q D.φ Y x • hat (spins D P x))‖^2 / 2 := rfl
  unfold ambientFramePotential
  rw [nExt_of_ne _ hp]
  change D.W V' (fun x => P.1.2 x) P.2 = _
  unfold ConditionalData.W regularAmbient
  rw [hS, nExt_of_ne _ hq, nExt_of_ne _ hq, ha]
  rfl

/-- Smoothness holds in independent coarse, frame and fine variables at every regular point. -/
theorem ambientRegular_smooth (h : FrameDomain D V e) (z : EuclidCoords g.X d) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun P : FrameParameters g d =>
      ambientFramePotential D none P.2 P.1) (frameBase V e z) := by
  apply (regularAmbient_smooth h z).congr_of_eventuallyEq
  filter_upwards [frame_nondegenerate h z] with P hP
  exact regularAmbient_eq P hP.1 hP.2

/-- With fine variables fixed, the actual affine frame derivative is well defined. -/
theorem ambientRegular_differentiable (h : FrameDomain D V e) (z : EuclidCoords g.X d) :
    DifferentiableAt ℝ (ambientFramePotential D none z) (frameBase V e z).1 := by
  have hs : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun P : FieldAndFrame g d => (P,z)) (frameBase V e z).1 := by fun_prop
  exact ((ambientRegular_smooth h z).comp (frameBase V e z).1 hs).differentiableAt (by simp)

private def centreSpin (D : ConditionalData g d) (P : FrameParameters g d) (x : g.X) :=
  normalizedExtension (fun V' => (D.centres V' x : Amb (d+1))) P.1.1

private def centreAt (D : ConditionalData g d) (P : FrameParameters g d) (x : g.X) : Amb d :=
  (P.1.2 x).adjoint (centreSpin D P x)

private theorem centreAt_eq (P : FrameParameters g d) (hP : ∀ Y, P.1.1 Y ≠ 0) (x : g.X) :
    centreAt D P x = D.centreCoord (fun Y => unitSpin (P.1.1 Y) (hP Y)) (fun x => P.1.2 x) x := by
  apply ext_inner_left ℝ
  intro u
  rw [centreAt, inner_centreCoord, ContinuousLinearMap.adjoint_inner_right, centreSpin,
    nExt_of_ne _ hP]

private theorem centreAt_base (z : EuclidCoords g.X d) (x : g.X) :
    centreAt D (frameBase V e z) x = D.centreCoord V (fun x => e x) x := by
  apply ext_inner_left ℝ
  intro u
  rw [centreAt, inner_centreCoord, ContinuousLinearMap.adjoint_inner_right, centreSpin, frameBase,
    CompactMinimumTools.normalizedExtension_coe]

private theorem centreAt_smooth {j : ℕ} (hC : g.LocalCentres D.tests.τ j D.centres)
    (hV : V ∈ chart (4*D.tests.τ)) (z : EuclidCoords g.X d) (x : g.X) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun P : FrameParameters g d => centreAt D P x) (frameBase V e z) := by
  have hmap : ContDiffAt ℝ (⊤ : ℕ∞) (fun P : FrameParameters g d => P.1.1)
      (frameBase V e z) := by fun_prop
  have hread : ContDiffAt ℝ (⊤ : ℕ∞) (fun P : FrameParameters g d => P.1.2 x)
      (frameBase V e z) := by fun_prop
  have hs := ((hC.2.2 x).contDiffAt ((CompactLocalCentres.isOpen_ambientChart _
    (CompactLocalCentres.isOpen_chart _)).mem_nhds
      (CompactLocalCentres.ambientChart_coe _ V hV))).comp _ hmap
  let L : (Amb d →L[ℝ] Amb (d+1)) →L[ℝ] (Amb (d+1) →L[ℝ] Amb d) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have hL := L.contDiff.contDiffAt.comp _ hread
  exact hL.clm_apply hs

private def jointSpins (D : ConditionalData g d) (P : FrameParameters g d) :
    g.X ⊕ g.Y → Amb (d+1) := Sum.elim (spins D P) (hats P)

private theorem historyAmbient_smooth (h : FrameDomain D V e)
    {Ch ch vh : ℝ} (hH : D.HistoryControl Ch ch vh) (hV : V ∈ chart (4*D.tests.τ))
    (z : EuclidCoords g.X d) :
    ContDiffAt ℝ (⊤ : ℕ∞) (jointHistoryLog D ∘ jointSpins D) (frameBase V e z) := by
  let q : Config g.X (d+1) := fun x => ⟨D.q V (fun x => e x) z x,
    mem_sphere_zero_iff_norm.mpr (h.field.unit z x)⟩
  have hq : q ∈ chart D.tests.τ := fun b =>
    ((h.field.inside z q (fun _ => rfl)).1 b).trans (by linarith [h.field.tau_pos])
  have hbase : jointSpins D (frameBase V e z) = fun i => (joinState (q,V) i : Amb (d+1)) := by
    funext i
    rcases i with x | Y
    · exact spins_base (fun _ => rfl) z x
    · exact CompactMinimumTools.hat_coe (V Y)
  apply ContDiffAt.comp (frameBase V e z)
  · rw [hbase]
    exact jointHistoryLog_smooth hH (q,V) ⟨hq,hV⟩
  · apply contDiffAt_pi.mpr
    intro i
    rcases i with x | Y
    · exact (contDiffAt_pi.mp (spins_smooth h z)) x
    · exact hats_smooth z Y

private def profile (D : ConditionalData g d) (m : ℕ) (s : ℝ) :=
  penExtension D.tests D.penCut s + wallApprox D.tests D.wallCut m s / D.b

private theorem siteAmbient_smooth {j m : ℕ} (hC : g.LocalCentres D.tests.τ j D.centres)
    (hV : V ∈ chart (4*D.tests.τ)) (hcentre : ∀ x, ‖D.centreCoord V (fun x => e x) x‖ < 1)
    (hm : ContDiff ℝ (⊤ : ℕ∞) (profile D m)) (z : EuclidCoords g.X d) (x : g.X) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun P : FrameParameters g d =>
      profile D m (chordFn D.radial (centreAt D P x) (euclidSite P.2 x))) (frameBase V e z) := by
  have hu : ContDiffAt ℝ (⊤ : ℕ∞) (fun P : FrameParameters g d => euclidSite P.2 x)
      (frameBase V e z) := ((siteL x).contDiff.comp contDiff_snd).contDiffAt
  have hv := centreAt_smooth hC hV (e := e) z x
  have hs : 1-‖centreAt D (frameBase V e z) x‖^2 ≠ 0 := by
    rw [centreAt_base]
    nlinarith [hcentre x, norm_nonneg (D.centreCoord V (fun x => e x) x)]
  have hheight := (contDiffAt_const.sub (hv.norm_sq ℝ)).sqrt hs
  have hr := (radial_smooth (χ := D.radial)).contDiffAt.comp _ hu
  have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun P : FrameParameters g d =>
      chordFn D.radial (centreAt D P x) (euclidSite P.2 x)) (frameBase V e z) := by
    unfold chordFn
    exact ((contDiffAt_const.sub hheight).add (hheight.mul hr)).sub (hv.inner ℝ hu)
  exact hm.contDiffAt.comp (frameBase V e z) hc

private def wallAmbient (D : ConditionalData g d) (m : ℕ) (P : FrameParameters g d) :=
  -(jointHistoryLog D (jointSpins D P)) / D.b +
    ∑ x, profile D m (chordFn D.radial (centreAt D P x) (euclidSite P.2 x))

private theorem wallAmbient_eq (m : ℕ) (P : FrameParameters g d) (hp : ∀ Y, P.1.1 Y ≠ 0)
    (hq : ∀ x, spins D P x ≠ 0) :
    ambientFramePotential D (some m) P.2 P.1 = regularAmbient D P + wallAmbient D m P := by
  rw [← regularAmbient_eq P hp hq]
  unfold ambientFramePotential
  rw [nExt_of_ne _ hp, nExt_of_ne _ hp]
  let V' : Config g.Y (d+1) := fun Y => unitSpin (P.1.1 Y) (hp Y)
  have hS : D.q V' (fun x => P.1.2 x) P.2 = spins D P := rfl
  have hcoarse : ∀ Y, hats P Y ≠ 0 := fun Y =>
    show (V' Y : Amb (d+1)) ≠ 0 from CompactQuartic.spin_ne_zero (V' Y)
  have hZ := historyLog_split D (spins D P) (hats P) hq hcoarse
  have hV' : (fun Y => unitSpin (hats P Y) (hcoarse Y)) = V' :=
    funext fun Y => CompactLocalCentres.unitSpin_coe (V' Y) (hcoarse Y)
  rw [nExt_of_ne _ hcoarse, hV'] at hZ
  change D.WM V' (fun x => P.1.2 x) m P.2 = D.W V' (fun x => P.1.2 x) P.2 + _
  simp only [ConditionalData.WM, ConditionalData.J, wallAmbient, Pi.add_apply]
  rw [hS, hZ]
  congr 2
  apply Finset.sum_congr rfl
  intro x _
  rw [centreAt_eq P hp, radialChord_eq]
  rfl

/-- Smoothness of the wall potential in independent coarse, frame and fine coordinates. -/
theorem ambientModified_smooth {j m : ℕ} (h : FrameDomain D V e)
    {Ch ch vh : ℝ} (hH : D.HistoryControl Ch ch vh)
    (hC : g.LocalCentres D.tests.τ j D.centres) (hV : V ∈ chart (4*D.tests.τ))
    (hcentre : ∀ x, ‖D.centreCoord V (fun x => e x) x‖ < 1)
    (hm : ContDiff ℝ (⊤ : ℕ∞) (fun s => penExtension D.tests D.penCut s +
      wallApprox D.tests D.wallCut m s / D.b)) (z : EuclidCoords g.X d) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun P : FrameParameters g d =>
      ambientFramePotential D (some m) P.2 P.1) (frameBase V e z) := by
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (wallAmbient D m) (frameBase V e z) :=
    ((historyAmbient_smooth h hH hV z).neg.div_const _).add
      (ContDiffAt.sum fun x _ => siteAmbient_smooth hC hV hcentre hm z x)
  apply ((regularAmbient_smooth h z).add hs).congr_of_eventuallyEq
  filter_upwards [frame_nondegenerate h z] with P hP
  exact wallAmbient_eq m P hP.1 hP.2

private theorem transport_smoothAt {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {U : P → Amb (d+1)} (hU : ContDiffAt ℝ (⊤ : ℕ∞) U p)
    (T : Amb (d+1)) (L : Amb d →L[ℝ] Amb (d+1)) (hne : 1 + ⟪T,U p⟫ ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun a => transportFrame T (U a) L) p := by
  let B : Amb (d+1) →L[ℝ] Amb d →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ (Amb d) (Amb (d+1)) ℝ).flip L).comp (innerSL ℝ)
  let M := ContinuousLinearMap.smulRightL ℝ (Amb d) (Amb (d+1))
  have hB := B.contDiff.contDiffAt.comp p hU
  have hcoef := ((contDiffAt_const.add (contDiffAt_const.inner ℝ hU)).inv hne).smul hB
  have hC := (M.contDiff.contDiffAt.comp p hcoef).clm_apply
    ((contDiffAt_const (c := T)).add hU)
  have h := (contDiffAt_const (c := L)).sub hC
  convert h using 1
  funext a
  rfl

private def canonicalLift (D : ConditionalData g d) (V : Config g.Y (d+1))
    (e : LinearFrame g d) (p : VariationDomain g d) : FrameParameters g d :=
  ((p.1, fun x => transportFrame (D.pred V x) (predHat D ((p.1,e),p.2) x) (e x)), p.2)

private theorem canonicalLift_base (h : FrameDomain D V e) (z : EuclidCoords g.X d) :
    canonicalLift D V e ((fun Y => (V Y : Amb (d+1))),z) = frameBase V e z := by
  change (((fun Y => (V Y : Amb (d+1))), _),z) = (((fun Y => (V Y : Amb (d+1))), e),z)
  congr 2
  funext x
  apply ContinuousLinearMap.ext
  intro u
  change transportFrame (D.pred V x) (predHat D (frameBase V e z) x) (e x) u = e x u
  rw [predHat_base, transportFrame_apply]
  simp [transport, (h.field.frame x).2.2 u]

private theorem canonicalLift_smooth (h : FrameDomain D V e) (z : EuclidCoords g.X d) :
    ContDiffAt ℝ (⊤ : ℕ∞) (canonicalLift D V e) ((fun Y => (V Y : Amb (d+1))),z) := by
  let p₀ : VariationDomain g d := ((fun Y => (V Y : Amb (d+1))),z)
  have hpad : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : VariationDomain g d => ((p.1,e),p.2)) p₀ := by fun_prop
  have hs (x : g.X) : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : VariationDomain g d => predHat D ((p.1,e),p.2) x) p₀ :=
    (predHat_smooth h z x).comp p₀ (g := fun P : FrameParameters g d => predHat D P x) hpad
  have hne (x : g.X) : (1 : ℝ) +
      ⟪D.pred V x,predHat D ((p₀.1,e),p₀.2) x⟫ ≠ 0 := by
    change (1 : ℝ) + ⟪D.pred V x,predHat D (frameBase V e z) x⟫ ≠ 0
    rw [predHat_base, real_inner_self_eq_norm_sq, (h.field.frame x).1]
    norm_num
  have ht := contDiffAt_pi.mpr fun x => transport_smoothAt (hs x) (D.pred V x) (e x) (hne x)
  exact (contDiffAt_fst.prodMk ht).prodMk contDiffAt_snd

/-- Restricting smoothness in independent frame variables to shortest transport gives
the joint smoothness used by the conditional jets. -/
theorem canonical_family_smoothAt (h : FrameDomain D V e) (N : Option ℕ)
    (z : EuclidCoords g.X d) (hS : ContDiffAt ℝ (⊤ : ℕ∞) (fun P : FrameParameters g d =>
      ambientFramePotential D N P.2 P.1) (frameBase V e z)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : VariationDomain g d => normalizedExtension
      (fun V' => D.family V (fun x => e x) N V' p.2) p.1)
      ((fun Y => (V Y : Amb (d+1))),z) := by
  let p₀ : VariationDomain g d := ((fun Y => (V Y : Amb (d+1))),z)
  let G := fun P : FrameParameters g d => ambientFramePotential D N P.2 P.1
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) G (canonicalLift D V e p₀) := by
    rw [canonicalLift_base h z]
    exact hS
  refine (hs.comp p₀ (canonicalLift_smooth h z)).congr_of_eventuallyEq ?_
  have he (p : VariationDomain g d) :
      (G ∘ canonicalLift D V e) p =
        normalizedExtension (fun V' => D.family V (fun x => e x) N V' p.2) p.1 := by
    let E' : Frame d g.X := fun x a =>
      transportFrame (D.pred V x) (predHat D ((p.1,e),p.2) x) (e x) a
    change normalizedExtension (fun V' => framePotential D N E' V' p.2) p.1 = _
    by_cases hV' : ∀ Y, p.1 Y ≠ 0
    · rw [nExt_of_ne _ hV', nExt_of_ne _ hV']
      let V' : Config g.Y (d+1) := fun Y => unitSpin (p.1 Y) (hV' Y)
      have hE : E' = D.localFrame V (fun x => e x) V' := by
        funext x a
        dsimp only [E']
        rw [transportFrame_apply]
        rfl
      rw [hE]
      cases N <;> rfl
    · have hz (U : Config g.Y (d+1) → ℝ) : normalizedExtension U p.1 = 0 := by
        unfold normalizedExtension
        exact dite_eq_right hV'
      rw [hz, hz]
  exact Eventually.of_forall fun p => (he p).symm

/-- Joint smoothness of the shortest-transport wall supplies the hypothesis in
the pure and mixed coordinate-jet transfer lemmas. -/
theorem transportedWall_smoothAt {j m : ℕ} (h : FrameDomain D V e)
    {Ch ch vh : ℝ} (hH : D.HistoryControl Ch ch vh)
    (hC : g.LocalCentres D.tests.τ j D.centres) (hV : V ∈ chart (4*D.tests.τ))
    (hcentre : ∀ x, ‖D.centreCoord V (fun x => e x) x‖ < 1)
    (hm : ContDiff ℝ (⊤ : ℕ∞) (fun s => penExtension D.tests D.penCut s +
      wallApprox D.tests D.wallCut m s / D.b)) (z : EuclidCoords g.X d) :
    let E : Frame d g.X := fun x => e x
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : VariationDomain g d => normalizedExtension
        (fun V' => D.J V' (D.localFrame V E V') m p.2) p.1)
      ((fun Y => (V Y : Amb (d+1))),z) := by
  let E : Frame d g.X := fun x => e x
  let F (N : Option ℕ) := fun p : VariationDomain g d =>
    normalizedExtension (fun V' => D.family V E N V' p.2) p.1
  have hM := canonical_family_smoothAt h (some m) z (ambientModified_smooth h hH hC hV hcentre hm z)
  have hW := canonical_family_smoothAt h none z (ambientRegular_smooth h z)
  have he : (fun p : VariationDomain g d => normalizedExtension
      (fun V' => D.J V' (D.localFrame V E V') m p.2) p.1) = F (some m) - F none := by
    funext p
    simp only [F, Pi.sub_apply, normalizedExtension]
    split_ifs
    · simp only [ConditionalData.family, ConditionalData.WM, Pi.add_apply, add_sub_cancel_left]
    · rw [sub_zero]
  change ContDiffAt ℝ (⊤ : ℕ∞) _ _
  rw [he]
  exact hM.sub hW

/-- The actual affine moving-frame source equals the canonical source and the skew correction.
All derivatives are taken at smooth points of the regular and modified potentials. -/
theorem actual_gauge_variation {j : ℕ} (h : FrameDomain D V e) (v : Variation g d)
    {CE r a B Ch ch vh : ℝ} (hv : v.Valid D V (fun x => e x) CE r)
    (hra : r ≤ a) (hP : g.PredictionBound D.φ D.incoming.K a B)
    (hpred : ∀ x, 3/4 < ‖g.predict D.φ D.incoming.K V x‖)
    (hH : D.HistoryControl Ch ch vh) (hC : g.LocalCentres D.tests.τ j D.centres)
    (hV : V ∈ chart (4*D.tests.τ)) (hcentre : ∀ x, ‖D.centreCoord V (fun x => e x) x‖ < 1)
    (hm : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (fun s => penExtension D.tests D.penCut s +
      wallApprox D.tests D.wallCut m s / D.b)) :
    let E : Frame d g.X := fun x => e x
    ∃ A : g.X → Amb d →L[ℝ] Amb d, (∀ x, Bg.SpinSkew (A x)) ∧
      (∀ x, ‖A x‖ ≤ ‖v.frameDot x‖) ∧
      ∀ N z, D.variationW V E N v z = coarseVariation (D.family V E N) V v.w z +
        fderiv ℝ (framePotential D N E V) z (gaugeField A z) := by
  have hfull (N : Option ℕ) (z : EuclidCoords g.X d) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun P : FrameParameters g d =>
        ambientFramePotential D N P.2 P.1) (frameBase V e z) := by
    cases N with
    | none => exact ambientRegular_smooth h z
    | some m => exact ambientModified_smooth h hH hC hV hcentre (hm m) z
  obtain ⟨A, hA, hAn, heq⟩ := moving_gauge_variation D V (fun x => e x) v hv h.field.frame
    hra hP hpred e (fun _ => rfl)
  refine ⟨A, hA, hAn, fun N z => heq N z ?_ ?_⟩
  · have hmove : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun P : FieldAndFrame g d => (P,z)) (frameBase V e z).1 := by fun_prop
    exact ((hfull N z).comp (frameBase V e z).1 hmove).differentiableAt (by simp)
  · have hmove : ContDiffAt ℝ (⊤ : ℕ∞) (frameBase V e) z := by unfold frameBase; fun_prop
    have hfixed : (fun P : FrameParameters g d => ambientFramePotential D N P.2 P.1) ∘
        frameBase V e = framePotential D N (fun x => e x) V := by
      funext u
      exact CompactMinimumTools.normalizedExtension_coe
        (fun V' => framePotential D N (fun x => e x) V' u) V
    have hg := (hfull N z).comp z hmove
    rw [hfixed] at hg
    exact hg.differentiableAt (by simp)

end

end SigmaModel.ConditionalInverse
